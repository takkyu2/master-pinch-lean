# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module index](Modules.md) · [Build log](verification/build.log) ·
[Comparator log](verification/comparator.log) ·
[Checker timestamps](verification/checker.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the local verification executed on this standalone
repository on 2026-12-24 UTC (`19:00:54` to `19:20:46` UTC) on an arm64 macOS
host. Both runs verified the exact 136 Lean source files (`Lean SHA256:
41d155aa...`, unchanged in this commit): the dual-kernel export comparison
([`scripts/compare.sh`](../scripts/compare.sh)) ran first on the freshly built
`41d155aa...` artifacts, followed immediately by a complete clean two-worker
build and declaration audit ([`scripts/verify.sh`](../scripts/verify.sh)) with
each Lean worker restricted to a single thread (`weakLeanArgs = ["-j1"]`). The
recorded [`docs/verification/build.log`](verification/build.log) reports
identical file and byte counts (`155` files, `993,715` bytes) at both the start
and end of the clean build. Subsequent documentation and
[`formalization.yaml`](../formalization.yaml) metadata refinements left all 136
Lean source files (`Lean SHA256: 41d155aa...`), `comparator.json`, `LICENSE`,
toolchain pins, and verification scripts byte-for-byte unchanged while updating
the 147-file verification input digest (`Inputs SHA256`) to `93ccebde...`, as
confirmed by `python3 -B scripts/check.py --manifest` and the
`PalomarSubmission` (`063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`) static suite.

## Observed timings and resource usage

Elapsed wall times, CPU times, and maximum resident set sizes (RSS) were
recorded with macOS `/usr/bin/time -l` (excluding one-time Mathlib cache
retrieval). Peak RSS measures a single-process high-water mark rather than the
simultaneous sum across concurrent workers or a Linux cgroup limit.

| Stage | Elapsed time | Outcome |
| --- | ---: | --- |
| Cached Mathlib preflight | 22.58 s | All 9 pinned dependency trees clean; cached Mathlib up to date |
| Independent `Challenge` build | 19.16 s | 18,252 jobs; expected `sorry` warnings only at the 82 statement slots |
| `Solution` and all 131 imported `Pinch/` modules | 498.04 s | 18,514 jobs; 132 modules built, 0 warnings |
| Module, declaration, and interface audit | 167.28 s | All 110 model definitions and 82 targets match; 1,873 distinct names audited |
| [`VERIFY_JOBS=2 ./scripts/verify.sh`](verification/build.log) (total) | 771.30 s | Exit status 0 (`19:07:55–19:20:46` UTC); peak RSS 3,061,891,072 bytes (2.85 GiB) |
| [`./scripts/compare.sh`](verification/comparator.log) (total) | 403.30 s | Exit status 0 (`19:00:54–19:07:38` UTC); peak RSS 4,252,499,968 bytes (3.96 GiB) |
| Combined local verification | 1,174.60 s | 19.58 minutes total |

The first four rows are sub-stages inside `scripts/verify.sh`. Using the
monotonic line-receipt timestamps recorded in
[`docs/verification/checker.log`](verification/checker.log) (which may include
output buffering):

* `con-ron --jobs=2 --verified` accepted all **58,653 exported declarations**
  (alongside 30 in-process `Lean.Syntax` records folded by `con-ron`) in
  approximately **40.96 s** (`+306.79 s` to `+347.75 s`).
* Lean's default kernel accepted the same export in approximately **55.50 s**
  (`+347.75 s` to `+403.25 s`), finishing with `Your solution is okay!`.

## Dependency closures and axioms

Every one of the 82 comparison targets depends exclusively on Lean's three
standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). The local
audit ([`scripts/Interface.lean`](../scripts/Interface.lean)) traversed the
full dependency graph of all **60,628 declarations** (including Mathlib and
Lean core dependencies) reachable from the 1,873 distinct local declarations in
`Solution`. Selected flagship targets:

| Target | Total transitive declarations | Project-local declarations |
| --- | ---: | ---: |
| `Pinch.optical_bands` | 26,847 | 35 |
| `Pinch.band_limit` | 45,438 | 99 |
| `Pinch.pulse_response` | 50,442 | 49 |
| `Pinch.lower_upper` | 44,398 | 58 |
| `Pinch.unbounded_error` | 44,511 | 78 |
| `Pinch.master_pinch` | 51,714 | 465 |
| `Pinch.square_pinch` | 52,006 | 559 |
| `Pinch.density_pinch` | 48,150 | 101 |
| `Pinch.static_pinch` | 47,083 | 90 |
| `Pinch.probe_pinch` | 47,206 | 93 |
| `Pinch.dynamic_exponent` | 47,113 | 103 |
| `Pinch.square_concentration` | 35,648 | 163 |
| `Pinch.additive_plateau` | 34,604 | 23 |
| `Pinch.momentum_no_log` | 50,292 | 413 |
| `Pinch.density_ratio_bounds` | 50,414 | 483 |
| `Pinch.two_three_criterion` | 52,155 | 636 |
| `Pinch.adjacent_limit` | 51,948 | 618 |
| `Pinch.sampled_ratios` | 52,091 | 675 |
| `Pinch.dynamic_band` | 51,691 | 551 |
| `Pinch.hard_no_log` | 50,304 | 419 |
| `Pinch.commutator_no_log` | 50,308 | 424 |
| `Pinch.integrated_weight_limit` | 51,153 | 501 |
| `Pinch.square_paths` | 54,078 | 309 |
| `Pinch.worldline_pinch` | 51,950 | 157 |
| `Pinch.uniform_mixing` | 28,021 | 105 |
| `Pinch.full_circle` | 40,210 | 3 |
| `Pinch.realize_response` | 51,264 | 84 |

## Scope of local checks

1. **Static source and metadata audit.**
   [`scripts/check.py`](../scripts/check.py) validates the pinned Lean
   toolchain and Mathlib revision, clean Git checkouts of all nine packages in
   `lake-manifest.json`, verbatim official Apache-2.0 `LICENSE` text,
   consistency of [`formalization.yaml`](../formalization.yaml) and
   [`CITATION.cff`](../CITATION.cff), exactness of
   [`comparator.json`](../comparator.json), repository and file size limits,
   `module` headers, prohibited tokens (`sorry`, `admit`, `axiom`,
   `native_decide`, `unsafe`, `partial def`, `implemented_by`, etc.) outside
   the 82 intentional placeholders in `Challenge.lean`, verbatim agreement
   between the model sections of `Challenge.lean` and `Pinch/Defs.lean`, exact
   signature agreement of all 82 theorems between `Challenge.lean` and
   `Solution.lean`, acyclicity and full reachability of all 132 modules in the
   `Solution` import graph, and absence of `Challenge` from the transitive
   import closure of `Solution`.
2. **Single clean build.**
   `scripts/verify.sh` preserves any preexisting `.lake/build` directory
   outside the build path and builds `Challenge` and then `Solution` once from
   an empty project build directory (`VERIFY_JOBS=2`, with `weakLeanArgs =
   ["-j1"]` keeping each Lean worker single-threaded). Any build error or
   unexpected warning aborts the run.
3. **Axiom audit, independent restatement, and downstream client checks.**
   In parallel (`VERIFY_JOBS=2`), `scripts/verify.sh` checks:
   - [`Axioms.lean`](../Axioms.lean) on all 82 comparison targets;
   - a generated `Restated.lean` that re-elaborates all 110 model definitions
     in a fresh `Restated` namespace, proves body equality of all 110
     definitions by `rfl`, and proves all 82 independently restated theorems
     directly from `Solution`; and
   - [`scripts/Downstream.lean`](../scripts/Downstream.lean), exercising
     downstream consumption of `two_three_criterion`, `dynamic_band`, and
     `sampled_ratios` (specialized to equally spaced grid times
     $n\Delta, 2 n\Delta, 3 n\Delta$).
   Every Lean check reported exclusively `[propext, Classical.choice, Quot.sound]`.
4. **Full local declaration and interface audit.**
   [`scripts/Interface.lean`](../scripts/Interface.lean) loads `Challenge` and
   `Solution` into separate environments forked from the same immutable Mathlib
   import state and traverses every local kernel declaration. It audited all
   **1,881 module entries** covering **1,873 distinct local names** in
   `Solution`—comprising 1,570 distinct theorems (1,578 theorem entries across
   modules, where the 8 repeated entries arise from 7 compiler-generated
   `.eq_1` equational lemmas verified to share identical constant records),
   291 definitions, 4 inductive types, 4 constructors, and 4 recursors, with
   zero `._unsafe_rec`, opaque, or axiom declarations—and all **117
   non-placeholder declarations** in `Challenge` (7 theorems and 110
   definitions), confirming body-for-body equality of all 110 model
   declarations and exact type and dependency agreement for all 82 targets via
   `Lake.Check.compareAt` and `Lake.Check.checkAxioms`.
5. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) validates that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels`, writes a
   temporary configuration enabling `con-ron --jobs=2 --verified`, and invokes
   `lake comparator` inside macOS Seatbelt (`sandbox-exec`, or native Linux
   namespaces on Linux). Both `con-ron` (58,653 declarations) and Lean's
   default kernel independently accepted all 82 targets.

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Operating system | macOS 27.2.1 (`26B131`), arm64 |
| Host hardware | 10 logical CPUs, 24 GiB RAM |
| Python | 3.12.3 |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` binary SHA-256 | `7465bff67f9fdb1313bae4ad3cd32a876b8271bd09143e28c78ed452649fa6b3` |
| `Lean SHA256` (136 Lean files) | `41d155aad59cb60197e07c8c8fad5f5caf18825636dc9de7bdac2bb5689c7298` |
| `Inputs SHA256` (147 verification inputs) | `93ccebde192b1e6cabc906de41deb7d546b48c48b60e9c2f57019a9e25fe8902` |
| Lean source inventory | 136 files, 16,217 physical lines, 767,032 bytes; every file starts with `module`; longest file `Challenge.lean` at 996 physical lines |
| `Challenge.lean` | 996 physical lines, 76,815 bytes; sole import `public import Mathlib` |

The manifest [`docs/verification/sources.sha256`](verification/sources.sha256)
lists all 147 verification inputs in path order: all 136 Lean files plus the 11
support files (`.github/workflows/palomar-preflight.yml`, `CITATION.cff`,
`LICENSE`, `comparator.json`, `formalization.yaml`, `lake-manifest.json`,
`lakefile.toml`, `lean-toolchain`, `scripts/check.py`, `scripts/compare.sh`,
and `scripts/verify.sh`). Documentation, logs, and `.gitignore` are excluded
from `Inputs SHA256`.

## PalomarSubmission static checks

Using a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
at commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, we ran its metadata
validator (`submission_contract.py`), source inspector
(`source_requirements.py`), comparator and manifest checks
(`verify_submission.py`), and live ORCID record validation
(`orcid_validation.py`, verified `2026-12-24T19:37:15Z`) locally against this
standalone repository. As recorded in
[`docs/verification/registry.log`](verification/registry.log), all checks
passed: `v0.4` metadata (`original`, `substantive-development`), ORCID
`0009-0002-7439-7066`, arXiv (`math-ph`, `cond-mat.stat-mech`) and MSC2020
(`82B10`, `82B20`) classifications, 82 targets with 3 standard axioms and no
`external_kernels`, verbatim official Apache-2.0 `LICENSE` (`cfc7749b96...`)
matching `CITATION.cff` and `formalization.yaml`, 9 pinned packages matching
Mathlib's manifest, and 136 `module` Lean files with `Challenge.lean` (996
lines, 76,815 bytes, importing only `Mathlib`) within Palomar's 1,000-line /
100 KiB hard cap (exceeding only the preferred 300-line / 32 KiB advisory
review-surface bound).

## Reproducing from a fresh checkout

```sh
python3 -B scripts/check.py --manifest
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

On GitHub Actions (once the repository is public),
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`063828e4d5a13cb3a5f7a5f853b3c320e2d980dc` on `palomar-standard-v1`.

## Platform differences and limitations

On Linux, Lake Comparator isolates builds using `bubblewrap` and unprivileged
Linux user namespaces. On macOS, where Linux namespaces are unavailable,
[`scripts/compare.sh`](../scripts/compare.sh) wraps the process tree in macOS
Seatbelt (`sandbox-exec`) with a fresh temporary `HOME`, disabled network
access, and writes restricted to `.lake/`, the temporary directory, and
`/dev/null`, passing `--inadvisably-no-sandbox` to Lake (which prints the
`WARNING: Sandbox disabled` line near the top of
[`comparator.log`](verification/comparator.log)). Local scripts should only be
executed on trusted checkouts.

The pinned Palomar checker table pairs Lean 4.36.0 with a `con-ron` build
tagged `v4.37.0-rc2`, whereas this local run used the `con-ron` binary bundled
with Lean 4.36.0. Hosted Linux GitHub Actions execution, Verso HTML rendering,
advisory `nanoda` replay, Palomar Registry acceptance, and independent peer
review are outside the scope of this local verification record.
