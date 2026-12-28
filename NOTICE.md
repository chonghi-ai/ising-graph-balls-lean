# Distribution notes

## Project software

Copyright (c) 2026 Academia Sinica

The project’s own Lean proofs, verification tools and accompanying project documentation are distributed under the [MIT License](LICENSE). The author is Tsung-Hsi Tsai.

RC2 preserves all Lean files, verification scripts, dependency versions and archived evidence from RC1. Only the licensing materials, distribution notes, README and checksum list changed. The evidence records earlier checks. No new Lean build or kernel replay was performed for RC2.

## Third-party materials

Two files reproduce configuration data from [mathlib4 revision `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). The upstream [Apache License 2.0](third-party/mathlib/LICENSE.txt) applies to these files. Their contents are unchanged.

| File in this distribution | File in mathlib4 |
|---|---|
| [`lean-toolchain`](lean-toolchain) | `lean-toolchain` |
| [`mathlib-manifest.json`](mathlib-manifest.json) | `lake-manifest.json` |

The Lean toolchain, mathlib and its dependencies are obtained separately under their respective licenses. This distribution contains no copies of the libraries or their compiled objects.

## Paper and citation

The paper is distributed separately and has its own publication terms. When citing the formalization, identify the software release or commit, the corresponding paper and the formal statements examined.
