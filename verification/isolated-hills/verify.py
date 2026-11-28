"""Freeze the Hills endpoints and stage them with identified inherited sources.

The unchanged affine verifier supplies the reviewed isolation and cache route.
Unused affine sources are retained to reuse its existing cache identity exactly.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OVERLAY = REPO / 'formalizations/FlintCooksonHills'
MANIFEST = HERE / 'source-manifest.json'
LEGACY = REPO / 'verification/isolated-affine/verify.py'
LEGACY_SHA = '6f423aa99edb7d57ff9f0a8c42a7dbc3a55b5a1c0dae7922ffe046f83633d392'


def digest(path):
    """Hash exact bytes, including line endings."""
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


if digest(LEGACY) != LEGACY_SHA:
    raise RuntimeError('Reviewed affine runner changed')
spec = importlib.util.spec_from_file_location('hills_legacy', LEGACY)
legacy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(legacy)
require = legacy.require


def inventory():
    """Check original Hills/OAI identities before freezing the new wrappers."""
    pins, files, _ = legacy.check_inputs()
    require(json.loads((HERE / 'pins.json').read_text()) == pins, 'Pin mismatch')
    inherited = {n: h for n, h in files.items()
                 if n.endswith('.lean') and n not in ('Challenge.lean', 'Solution.lean')}
    oai = json.loads((OVERLAY / 'inherited-sources.json').read_text())
    require(all(inherited[n] == h for n, h in oai.items()), 'Hills inherited source mismatch')
    require(digest(OVERLAY / 'SmallDivisors/Main.lean') ==
            '9a6604aebf7eb7ed284f89b2841cffcac8dc45493b7b6958b6578877987467ad',
            'Original Hills proof changed')
    return {'inherited': inherited,
            'overlay': {p.relative_to(OVERLAY).as_posix(): digest(p)
                        for p in (OVERLAY / 'SmallDivisors').rglob('*.lean')},
            'specification': {n: digest(HERE / n) for n in
                              ('Challenge.lean', 'Solution.lean', 'config.json', 'pins.json')},
            'legacy_runner_sha256': LEGACY_SHA}


def check_inputs():
    """Require an explicit reviewed freeze and the four exact theorem targets."""
    frozen = json.loads(MANIFEST.read_text())
    require(inventory() == frozen, 'Frozen Hills inputs changed')
    config = json.loads((HERE / 'config.json').read_text())
    targets = [ns + '.' + endpoint for ns in ('SmallDivisors', 'FlintCooksonHills')
               for endpoint in ('flint_hills_series_converges', 'cookson_hills_series_converges')]
    require(config == {'challenge_module': 'Challenge', 'solution_module': 'Solution',
                       'theorem_names': targets, 'permitted_axioms': legacy.preflight.AXIOMS,
                       'enable_nanoda': True}, 'Unexpected comparison policy')
    return frozen, config


def stage_sources(destination, frozen, *, package=False):
    """Copy only source bytes and reviewed package configuration into fresh state."""
    require(package, 'This adapter stages a local package only')
    pins = json.loads((HERE / 'pins.json').read_text())
    legacy.project(destination, legacy.SOURCE, pins['mathlib'],
                   ['OAI', 'Logarithm', 'AlgebraicLog', 'PairedAffine', 'StandardBridge',
                    'SmallDivisors', 'Challenge', 'Solution'])
    files = {}
    for section, origin in [('inherited', legacy.SOURCE), ('overlay', OVERLAY)]:
        for name, expected in frozen[section].items():
            target = destination / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(legacy.regular(origin, name), target)
            require(digest(target) == expected, 'Copy changed: ' + name)
            files[name] = expected
    for name in ('Challenge.lean', 'Solution.lean', 'config.json'):
        shutil.copyfile(HERE / name, destination / name)
        files[name] = frozen['specification'][name]
        require(digest(destination / name) == files[name], 'Specification copy changed')
    (destination / 'evidence').mkdir()
    legacy.save_json(destination / 'evidence/source-sha256.json', files)
    return files


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--freeze', action='store_true')
    args = parser.parse_args()
    if args.freeze:
        with MANIFEST.open('x', encoding='utf-8') as stream:
            json.dump(inventory(), stream, indent=2)
            stream.write('\n')
        print('Source identity frozen; no proof acceptance claimed.')
    else:
        check_inputs()
        print('Frozen inputs match; no proof execution performed.')
