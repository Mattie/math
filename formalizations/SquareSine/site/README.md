# Left to Solve proof tree for mo-83550

The archive contains the catalogue statement, 136 reductions, 221 terminal proofs and one reading note for every proof or reduction. Start at file 001 to follow the limit or at file 030 for the independent numerical ampleness criterion. The file numbers are for navigation. The site identifies each submission by the path in `check-order.txt`. [File guide](FILE-GUIDE.md) · [Source archive](mo-83550.tar.gz)

The archive includes the Apache 2.0 license and the Left to Solve notice. Individual Lean sources retain their attribution and any inherited notices. [License](../LICENSE) · [Included notice](NOTICE) · [Upstream notice](https://github.com/lefttosolve2/open-math-agents/blob/ab7858525dba22a1c81336f1b1cba53bfee5144b/NOTICE)

`python3 -I check.py` checks the catalogue digest, every Lean file digest, the recorded axiom reports, parent-first order, closure of every hypothesis, and coverage of the companion notes. This takes only the archive and Python's standard library. These are checks on the recorded results. Running Lean again requires the pinned Formal Conjectures checkout.

## Run the stock checker

Use a disposable checkout of Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, its Lake dependencies and cache installed, and Lean 4.33.1 on PATH. The stock script stages prerequisite modules and updates the Lake configuration in that checkout. Obtain `tools/` and `data/` from Left to Solve revision `81de2c3d4b0b43776b6ac66094dc47cbacc93248`. From this directory, with `OMA_FC` and `SITE_CHECKOUT` set to the absolute paths of those checkouts, run:

```sh
set -eu
export OMA_FC
work=$(mktemp -d)
tar -xzf mo-83550.tar.gz -C "$work"
cp -R "$SITE_CHECKOUT/tools" "$SITE_CHECKOUT/data" "$work/"
cd "$work"
sha256sum -c sources.sha256
mkdir verdicts
while IFS= read -r file; do
  bash tools/check.sh "$file" "verdicts/${file##*/}.json"
done < check-order.txt
```

The original stock run used `tools/check.sh` with SHA-256 `538c43d67e9af68d9afac301b4dac37856b7d285c42577dd7a5119590cfe7d96`. The later revision above passed lint on the frozen tree and checked the root reduction and the sine chord proof. The terminal proofs in [file 180](FILE-GUIDE.md#step-180) and [file 215](FILE-GUIDE.md#step-215), whose attribution comments changed during preparation, were checked again with that later script (SHA-256 `03997bded097075142ab95571f088482a7136b2c1c642ec0d03b4ca8f43b2018`). Each archived verdict records its exact source hash, the original receipt hash and Lean’s axiom report. The archive omits machine-specific compiler logs. The local result concerns all 357 files and is independent of the public entry’s submission status. [Upstream checker](https://github.com/lefttosolve2/open-math-agents/tree/81de2c3d4b0b43776b6ac66094dc47cbacc93248) · [Catalogue statement](https://lefttosolve.com/p/mo-83550)
