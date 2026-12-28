# Lean 4 proofs for Ising graph balls

**Author** — Tsung-Hsi Tsai

**RC2** · [MIT License](LICENSE) · [Third-party notices](NOTICE.md) · Copyright (c) 2026 Academia Sinica

This project accompanies *Classical and quantum rapid mixing on graph balls of the two-dimensional Ising torus*. Start with the [paper guide](PAPER.md) for links to all seven numbered results and fifteen equations, or open [the joint entry point](IsingGraphBalls_B31.lean).

**Scope.** The planar classification takes two explicit hypotheses. The fast region must imply the centred-square estimate (2), and the planar finite-set criterion must identify the critical point. The higher-dimensional lower bounds take the corresponding dimension-dependent criterion. The sharp comparison coefficient, weighted pinching and radius-one results are independent of those phase assumptions.

**Verification status.** The saved build and kernel replay records cover 25 research modules and 11 integration modules of the original Batch 31 project. This distribution preserves those 36 Lean files and the auxiliary inventory command byte for byte. Its offline checks use the recorded evidence. No new Lean run is claimed for the repackaged distribution.

## Inspect the saved evidence

Extract the entire project and run this from its root with Python 3.10 or later. Only the standard library is required.

```sh
python3 verify.py
```

The command checks file hashes, source identities and dependency pins. It audits the saved Lean inventory, checks the historical logs and regenerates seven tables in a temporary directory. A successful run reports 4,522 project constants across the research and integration modules, 222 integration examples counted in source, 285 dependency checkpoints and 68 links for the 22 paper labels. Use `python3 verify.py --hash-only` for a quick integrity check. The checksum lists detect changes to the covered files and carry no digital signature.

## Rebuild the proofs and run the kernel checker

Use Bash, a UTF-8 locale, Python 3.10 or later, Lean 4.37.1 and a populated mathlib4 checkout at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The reference system used x86-64 Linux and Lean commit `6be762c4573d467cf3159beda61a8e74cc269a36`. Both `lean` and `leanchecker` must be available on the command path. With an existing checkout, replace the argument below with its actual path.

```sh
bash replay.sh /absolute/path/to/mathlib4
```

To prepare a separate checkout, the following example assumes Git, elan, network access and an unused sibling directory. Start in this project's root.

```sh
(
  set -eu
  project="$PWD"
  git clone https://github.com/leanprover-community/mathlib4.git ../mathlib4-graph-balls
  cd ../mathlib4-graph-balls
  git checkout --detach 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
  elan toolchain install leanprover/lean4:v4.37.1
  lake exe cache get
  mathlib="$PWD"
  cd "$project"
  bash replay.sh "$mathlib"
)
```

The runner checks the toolchain, the upstream Lake manifest, the Git revision when available and 10,187 upstream source hashes. The external compiled libraries and Lean installation are trusted dependencies. The project ships no prebuilt objects. The replay itself uses local dependencies and writes to a fresh `replay.XXXXXXXX` directory. This project uses flat Lean imports and a Bash build driver. The Lake manifest in `mathlib-manifest.json` belongs to the upstream checkout.

Each of the 36 modules is built with warnings treated as errors, then replayed with `leanchecker --verbose`. [Inventory31.lean](Inventory31.lean) checks for project axioms and restricts axiom use to `propext`, `Classical.choice` and `Quot.sound`. The runner compares the new inventory and audit tables against the archived data. It exits with a nonzero status on failure. Inspect `logs/` inside the fresh output directory for diagnostics. The original evidence remains unchanged.

For downstream work, use the compiled output directory and the external search path assembled in [compile.sh](compile.sh). A minimal Lean entry point is

```lean
import IsingGraphBalls_B31
open IsingGraphBalls
#check Final.phase
#check V6.proposition_five
#print axioms IsingGraphBalls.Final.phase
```

Read the theorem type together with its axiom list. Hypotheses such as the square estimate appear as arguments in the theorem type.

## Evidence and provenance

- [paper.tsv](paper.tsv) maps the seven results and fifteen equations to declarations. The line numbers refer to the version 9 TeX source with SHA-256 `4fc41d664c43b11ffc12600b00533c48d9c84fffd249755f213f1170e768659f`. The paper and earlier manuscript are unnecessary for all commands here.
- [evidence/inventory.json](evidence/inventory.json) contains the saved Lean inventory. [evidence/theorems.tsv](evidence/theorems.tsv) lists 1,873 source theorems and lemmas. [evidence/checks.tsv](evidence/checks.tsv) lists dependency tests. The audit regenerates these two tables plus modules, integrations, inputs, intermediates and paper_roots. The last table projects the archived links onto the 22 numbered items.
- [evidence/logs](evidence/logs) preserves the historical module build and replay records, including empty build logs where compilation emitted no text. The source log is restricted to the 41 unchanged Lean and dependency inputs in [sources.sha256](sources.sha256). [SHA256SUMS](SHA256SUMS) covers this distribution.
- The original revision 6 archive identified in the paper has SHA-256 `f42d31f7ed5479b2f1571ccc5dcbab89a19c11e1e111e44abd7b8630b922cf69`. Its contents also included the earlier manuscript and editorial material. This distribution omits those files, uses a standalone audit and retains the original proof sources. The archived hash identifies that earlier package only.
- Under the author’s direction, ChatGPT and Claude carried out the mathematical derivations, wrote the manuscript and formalized the proofs in Lean. The paper describes AI involvement and the limits of human review. The correspondence between the paper and the formal statements requires separate mathematical assessment.
- See [distribution notes](NOTICE.md) for the scope of this package.
