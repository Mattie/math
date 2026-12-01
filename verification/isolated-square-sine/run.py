"""Verify the square-sine endpoint from two independently compiled export inputs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
LEAN_COMMIT = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
MATHLIB_COMMIT = '0df444a360eaa60ab8c11dca51a86af692955474'
EXPORTER_COMMIT = '15f6055e299ad5b89345e533cc2192f4cc00f659'
COMPARATOR_COMMIT = 'ca04cfc72b550331658ec314bf47685281bfd4bf'
NANODA_COMMIT = '0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929'
AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def identity(path, commit):
    revision = subprocess.check_output(['git', '-C', path, 'rev-parse', 'HEAD'], text=True).strip()
    require(revision == commit, f'Expected revision {commit}, got {revision}')
    subprocess.run(['git', '-C', path, 'diff', '--quiet', 'HEAD', '--'], check=True)
    return revision


def inspect_export(path):
    digest = hashlib.sha256()
    names, axioms, endpoint = {0: ()}, set(), None
    with path.open('rb') as stream:
        for line in stream:
            digest.update(line)
            record = json.loads(line)
            if 'in' in record:
                index = record['in']
                require(index not in names, 'Duplicate structured name index')
                node = record.get('str', record.get('num'))
                names[index] = names[node['pre']] + (node.get('str', node.get('i')),)
            if 'axiom' in record:
                axioms.add(names[record['axiom']['name']])
            if 'thm' in record and names[record['thm']['name']] == ('SquareSine', 'limit'):
                require(endpoint is None, 'Duplicate SquareSine.limit theorem')
                endpoint = {key: record['thm'][key] for key in ('type', 'value')}
    require(endpoint is not None, 'SquareSine.limit theorem body is missing')
    require(axioms == {tuple(name.split('.')) for name in AXIOMS}, 'Unexpected export axioms')
    return {'sha256': digest.hexdigest(), 'bytes': path.stat().st_size,
            'theorem': 'SquareSine.limit', 'expression_indices': endpoint,
            'axioms': sorted('.'.join(name) for name in axioms)}


def mutate_control(positive, negative):
    # This fixture exports one theorem. Keep its header and replace only its proof index.
    lines = positive.read_bytes().splitlines(keepends=True)
    theorems = [(index, record) for index, line in enumerate(lines)
                if 'thm' in (record := json.loads(line))]
    require(len(theorems) == 1, 'Expected one theorem in the body control')
    index, record = theorems[0]
    theorem = record['thm']
    require(theorem['value'] != theorem['type'], 'Mutation would have no effect')
    theorem['value'] = theorem['type']
    lines[index] = json.dumps(record, separators=(',', ':')).encode() + b'\n'
    negative.write_bytes(b''.join(lines))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--mathlib', required=True, type=Path)
    parser.add_argument('--nanoda', required=True, type=Path, help='Nanoda source checkout with a release build')
    parser.add_argument('--proof-only', action='store_true', help='Export the native theorem and its dependencies')
    args = parser.parse_args()
    work = args.output.resolve()
    work.mkdir()
    logs = work / 'logs'
    logs.mkdir()
    receipt = {'status': 'running', 'proof_only': args.proof_only, 'checks': {}}

    def save():
        (work / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n', encoding='utf-8')

    def run(label, argv, *, directory=work, search=None, output=None, marker='', reject=False):
        log = logs / f'{label}.log'
        env = dict(os.environ)
        env.pop('LEAN_PATH', None)
        if search is not None:
            env['LEAN_PATH'] = os.pathsep.join((str(directory), search))
        print(label, flush=True)
        with log.open('wb') as err:
            if output is None:
                result = subprocess.run(argv, cwd=directory, env=env, stdout=err, stderr=subprocess.STDOUT)
            else:
                with output.open('wb') as stream:
                    result = subprocess.run(argv, cwd=directory, env=env, stdout=stream, stderr=err)
        check = {'exit': result.returncode, 'log_sha256': sha256(log)}
        receipt['checks'][label] = check
        save()
        contents = log.read_text(encoding='utf-8', errors='replace')
        require((result.returncode > 0 if reject else result.returncode == 0) and marker in contents,
                f'Unexpected result for {label}. See {log.name}.')
        return contents

    def compile_file(directory, name, search):
        run(f'{directory.name}-{name}-build',
            ['lean', '-j1', '-DautoImplicit=false', '-o', f'{name}.olean', f'{name}.lean'],
            search=search, directory=directory)

    def export(directory, name, targets, search):
        output = directory / f'{name}.ndjson'
        run(f'{directory.name}-{name}-export', [exporter, name, '--', *targets],
            directory=directory, search=search, output=output)
        return output

    def nanoda_check(label, path, marker, reject=False):
        config = work / f'{label}.json'
        config.write_text(json.dumps({'export_file_path': path.relative_to(work).as_posix(),
            'permitted_axioms': AXIOMS, 'unpermitted_axiom_hard_error': True,
            'nat_extension': True, 'string_extension': True, 'num_threads': 4,
            'print_success_message': True, 'print_axioms': False}), encoding='utf-8')
        result = run(label, [nanoda, config.name], marker=marker, reject=reject)
        if not reject:
            receipt['checks'][label]['result'] = result.strip()

    try:
        proof_path = os.environ['LEAN_PROOF_PATH']
        mathlib_path = os.environ['LEAN_MATHLIB_PATH']
        lean = Path(shutil.which('lean')).resolve()
        exporter = HERE / 'lean4export/.lake/build/bin/lean4export'
        compare = HERE / '.lake/build/bin/compare'
        replay = HERE / '.lake/build/bin/replay'
        nanoda = args.nanoda.resolve() / 'target/release/nanoda_bin'
        receipt['pins'] = {'lean': LEAN_COMMIT, 'mathlib': identity(args.mathlib, MATHLIB_COMMIT),
                           'lean4export': identity(HERE / 'lean4export', EXPORTER_COMMIT),
                           'comparator': identity(HERE / 'comparator', COMPARATOR_COMMIT),
                           'nanoda': identity(args.nanoda, NANODA_COMMIT)}
        binaries = {'lean': lean, 'exporter': exporter, 'compare': compare, 'replay': replay, 'nanoda': nanoda}
        receipt['binaries_sha256'] = {name: sha256(path) for name, path in binaries.items()}
        inputs = {'SquareSine.lean': args.source, **{name: HERE / name for name in
                  ('Challenge.lean', 'Audit.lean', 'Control.lean', 'Compare.lean', 'Replay.lean',
                   'lakefile.toml', 'lean-toolchain', 'run.py')}}
        receipt['inputs_sha256'] = {name: sha256(path) for name, path in inputs.items()}
        version = run('lean-version', [lean, '--version'], marker=LEAN_COMMIT).strip()
        require('version 4.33.1,' in version, 'Lean version must be 4.33.1')
        receipt['lean_version'] = version
        targets = run('comparison-targets', [compare, '--targets'], marker='SquareSine.limit').splitlines()

        solution, challenge, control, mismatch = (work / name for name in
                                                   ('solution', 'challenge', 'control', 'mismatch'))
        for directory in (solution, challenge, control, mismatch):
            directory.mkdir()
        shutil.copyfile(args.source, solution / 'SquareSine.lean')
        shutil.copyfile(HERE / 'Audit.lean', solution / 'Audit.lean')
        shutil.copyfile(HERE / 'Challenge.lean', challenge / 'Challenge.lean')
        shutil.copyfile(HERE / 'Control.lean', control / 'Control.lean')
        specification = (HERE / 'Challenge.lean').read_text(encoding='utf-8')
        require(specification.count('Filter.atTop Filter.atTop') == 1, 'Expected one pair of endpoint filters')
        (mismatch / 'Challenge.lean').write_text(specification.replace(
            'Filter.atTop Filter.atTop', 'Filter.atTop Filter.atBot'), encoding='utf-8')

        compile_file(control, 'Control', '')
        positive = export(control, 'Control', ['square_sine_verifier_control'], '')
        negative = control / 'ill-typed.ndjson'
        mutate_control(positive, negative)
        receipt['body_controls'] = {'positive_sha256': sha256(positive), 'negative_sha256': sha256(negative),
                                    'mutation': 'Single theorem value index replaced by its type index'}
        run('lean-body-positive', [replay, positive], marker='Accepted ')
        run('lean-body-negative-parses', [replay, '--parse-only', negative], marker='Parse successful.')
        run('lean-body-negative', [replay, negative], marker='(kernel) declaration type mismatch', reject=True)
        nanoda_check('nanoda-body-positive', positive, 'with no errors')
        nanoda_check('nanoda-body-negative', negative, 'assertion failed: self.def_eq(u, v)', reject=True)

        compile_file(solution, 'SquareSine', proof_path)
        run('leanchecker', ['leanchecker', 'SquareSine'], directory=solution, search=proof_path)
        audit = run('source-axioms', ['lean', '-j1', 'Audit.lean'], directory=solution, search=proof_path,
                    marker="'SquareSine.limit' depends on axioms:")
        match = re.search(r"'SquareSine\.limit' depends on axioms: \[([^]]*)\]", audit)
        require(match is not None and set(match[1].split(', ')) == set(AXIOMS), 'Unexpected source axiom report')
        receipt['source_axioms'] = sorted(AXIOMS)
        solution_targets = ['SquareSine.limit'] if args.proof_only else targets
        solution_export = export(solution, 'SquareSine', solution_targets, proof_path)
        receipt['solution_export'] = inspect_export(solution_export)
        save()

        kernel = run('standalone-lean', [replay, solution_export], marker='Accepted ')
        receipt['checks']['standalone-lean']['result'] = kernel.strip()
        nanoda_check('nanoda', solution_export, 'with no errors')
        compile_file(challenge, 'Challenge', mathlib_path)
        trusted_export = export(challenge, 'Challenge', targets, mathlib_path)
        receipt['challenge_export'] = {'sha256': sha256(trusted_export), 'bytes': trusted_export.stat().st_size}
        comparison_options = ['--proof-only'] if args.proof_only else []
        run('comparator', [compare, *comparison_options, trusted_export, solution_export],
            marker='Comparator matched SquareSine.limit')

        compile_file(mismatch, 'Challenge', mathlib_path)
        mismatch_export = export(mismatch, 'Challenge', targets, mathlib_path)
        run('comparator-mismatch', [compare, trusted_export, mismatch_export], reject=True,
            marker="theorem statement do not match: 'SquareSine.limit'")
        run('comparator-admission', [compare, trusted_export, trusted_export], reject=True,
            marker="Illegal axiom detected: 'sorryAx'")
        for name in ('inputs', 'binaries'):
            frozen = receipt[f'{name}_sha256']
            candidates = inputs if name == 'inputs' else binaries
            require(all(sha256(path) == frozen[key] for key, path in candidates.items()), f'{name} changed during replay')
        for source, key in ((solution_export, 'solution_export'), (trusted_export, 'challenge_export')):
            require(sha256(source) == receipt[key]['sha256'], f'{key} changed during replay')
        require(sha256(solution / 'SquareSine.lean') == receipt['inputs_sha256']['SquareSine.lean'], 'Staged source changed')
        receipt['status'] = 'passed'
    except Exception as error:
        receipt.update(status='failed', error=f'{type(error).__name__}: {error}')
        raise
    finally:
        save()


if __name__ == '__main__':
    main()
