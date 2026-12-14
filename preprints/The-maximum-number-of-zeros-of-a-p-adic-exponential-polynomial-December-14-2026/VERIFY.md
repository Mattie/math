# Checking the six Lean theorems

The [Lean companion](../../formalizations/Expo/README.md) links each statement and proof to its theorem in the [paper](paper.pdf).

## Local verification

All four projects built with Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. For each project, Lean exported the statements and solutions separately. Comparator matched the declarations, and the default Lean kernel and Nanoda accepted the solution export. A separate con-ron replay in verified mode accepted the following declaration counts.

| Comparator configuration | Theorems | Declarations checked by con-ron |
| --- | ---: | ---: |
| [expo](../../formalizations/Expo/expo/comparator.json) | 3 | 43,863 |
| [degree](../../formalizations/Expo/degree/comparator.json) | 1 | 44,553 |
| [envelope](../../formalizations/Expo/envelope/comparator.json) | 1 | 45,123 |
| [third](../../formalizations/Expo/third/comparator.json) | 1 | 45,187 |

Each count includes dependencies. The four projects share many of those declarations.

The statement files use `sorry` as a placeholder for each proof. The permitted axioms for solutions are `propext`, `Quot.sound` and `Classical.choice`. The [build instructions](../../formalizations/Expo/README.md) use Comparator’s source mode. The local verification above used separate exports. These results cover the six declarations only.

## File integrity

From the repository root, run

```sh
sha256sum -c preprints/The-maximum-number-of-zeros-of-a-p-adic-exponential-polynomial-December-14-2026/SHA256SUMS
```

The [checksum list](SHA256SUMS) covers the PDF, LaTeX source, citation, Lean sources, dependency locks, toolchain pins, configurations and metadata.
