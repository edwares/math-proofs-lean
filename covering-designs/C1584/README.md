# C(15,8,4) = 30 in Lean 4.36.0

Eric Dwares · Covering designs · [Preprint](https://hexagonmath.org/2612.05838v1)

[Exact theorem](formal/LeapsInBounds/Proofs/Geo/Result.lean) · [Statement](formal/LeapsInBounds/Statements/CoveringDesign.lean) · [Construction](formal/LeapsInBounds/Proofs/C1584/Upper.lean) · [License](LICENSE)

This package formalizes a geometric proof that the minimum number of eight-element blocks covering every four-subset of fifteen points is 30. Its proof differs from the earlier computational preprint. The lower bound, upper bound and minimum are bundled together.

Eric Dwares directed the research. OpenAI ChatGPT and Codex assisted with mathematical development, Lean implementation, checks and writing. The upper witness comes from the La Jolla Covering Repository. The covering statement and verification tooling build on Daniel Munro’s [Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds). The package preserves the MIT notices.

The archived clean build, grouped local kernel replay and final statement and axiom audit passed. The single-process run on this exact package was interrupted. The recorded endpoints depend only on `propext`, `Classical.choice` and `Quot.sound`. The December 27 audit reproduced the source and receipt checks offline. A new Lean run requires the steps below. [PR #712](https://github.com/daniel-munro/leaps-in-bounds/pull/712) covers the lower bound 29 only. No independent acceptance of the lower bound 30 is claimed.

## The statement

See `formal/LeapsInBounds/Statements/CoveringDesign.lean` and `formal/LeapsInBounds/Proofs/Geo/Result.lean`. The blocks are a finite set of eight-element subsets of `Fin 15`. Every four-element subset must be contained in a block. Repeated blocks do not affect the cardinality.

```lean
C1584.Geo.lower30 : LowerBound 15 8 4 30
C1584.Geo.upper30 : UpperBound 15 8 4 30
C1584.Geo.exact30 : LowerBound 15 8 4 30 ∧ UpperBound 15 8 4 30
C1584.Geo.minimum30 : IsLeast {n : Nat | ∃ B, IsCovering 15 8 4 B ∧ B.card = n} 30
```

A smaller covering would have 29 blocks. Two degree-15 points share seven blocks. Their links account for 23 blocks, leaving six eight-sets with 48 incidences. Class 5 is impossible. Each remaining class would require at least 49 incidences. The key assembly is `Geo/Checkpoint.lean`, via `Rotated`, `FiveSearch` and `Forced`. For Class 3, `Geo/Series.lean` closes `fitsThree_complete`. The proof uses a single relabelling for both links, permits repeated traces, proves the containing rows distinct, and checks dominance at each centre. `C1584/Upper.lean` checks the 30-block La Jolla witness.

## Quick evidence check

Run these commands from the unpacked packet root. Only Python 3.10 or later and standard Linux utilities are needed for the recorded evidence.

```sh
sha256sum --quiet -c SHA256SUMS.packet
python3 -B attestation/inspect_evidence.py
python3 -B check_size.py formal Geo.Result
```

The offline check binds the exact proof sources and imports to 567 build records including the trusted statement. It checks the 130 group receipts in dependency order against the global inventory, timings, hashes and final audit. This establishes internal consistency of the supplied evidence. A reviewer can independently run Lean using the following procedure.

## Fresh Lean run

Use Linux x86-64 with Git, elan, Python 3.10 or later, a stack limit of at least 128 MiB, and enough disk for Mathlib. The recorded machine had four CPU cores available and 16 GiB of RAM. Use an absolute output path that does not yet exist. A second invocation with the same extraction and output path resumes matching completed records. Run only one driver per output path.

```sh
bash attestation/reproduce.sh "$PWD/local-proof-build"
```

The script uses the pinned manifest and runs `lake exe cache get` if Mathlib is missing. Only dependency caches are used. No compiled project objects are distributed. The script clears inherited Lean search paths. It recompiles the proof in dependency order and isolates the project library from the development build. It schedules up to four kernel clients subject to memory reservations. A serial clean build can take longer than the parallel build below. The proof does not depend on the exact schedule, timestamps, local paths or object file layout of the recorded run.

For manual reproduction, after installing dependencies with the pinned manifest, use the following commands from `formal/`. Pick a fresh `out`. The successful preflight prints the audit directory. The single wildcard below assumes only one preflight in that new output directory.

```sh
set -eu
unset LEAN_PATH
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
ulimit -s 131072
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
out="$PWD/../manual-proof-build"
python3 -B ../benchmark/clean.py "$out" Geo.Checkpoint
python3 -B ../benchmark/verify_result.py "$out"
set -- "$out"/audit-*
test "$#" -eq 1
audit=$1
python3 -B ../benchmark/clean_records.py "$out" --table "$out/clean-build.tsv"
python3 -B ../benchmark/replay_all.py "$out" "$audit" --run --jobs 4 --budget 14500
python3 -B ../benchmark/replay_all.py "$out" "$audit" --check
python3 -B ../benchmark/final_audit.py "$out" "$audit"
python3 -B ../benchmark/replay_records.py "$out" "$audit" "$out/replay-records"
```

Require every command to exit successfully, zero pending groups and a fresh `final-*/completed.json` in the reported audit directory. Never use the supplied receipts as new-run inputs. Compare the exact types, allowed axioms, source hashes, group coverage, and inventory. The receipt hashes will vary between runs.

## Checkers and evidence

* `benchmark/clean.py` pins the statement, manifest, toolchain and Mathlib revision, rejects forbidden proof keywords, and records dependencies and object hashes. The original commands, logs and times of all 567 required modules are in `records/replay/build-records.jsonl`. Each row contains the module name, raw JSON build record and log. The wider `records/clean-build.tsv` also contains the unused alternative Geo.ReducedFive, excluded from proof totals and the packet source tree.
* `records/clean/check.json` gives the exact upstream lower and upper bound arguments. `benchmark/verify_result.py` performs the preflight using the upstream type comparator and direct axiom walk. It compares the actual imports with the clean records.
* `benchmark/KernelGroup.lean` and `benchmark/KernelReuse.lean` both call `Lean.Kernel.Environment.replay`. The former loads the selected imports and their base separately. The latter shares the base import data with the subsequent import of the targets. Neither initializes proof code. The first three groups have no proof modules in their bases. Every later base must have exactly the transitive proof dependencies outside its target group. Each is accepted only after the corresponding predecessor receipts and clean artifact hashes pass. No module may occur in its own base. The final group contains Checkpoint and Result and depends on 564 previously replayed modules. This method uses the hash-checked compiled objects of the replayed predecessors across processes.
* `records/replay/groups.tsv` lists every target. `receipts.jsonl` contains the exact per-group commands, input hashes, outputs, errors, timing and receipt bytes. `summary.json` identifies the 130 successful groups. The initial two scheduling logs and the subsequent queue log are included.
* `benchmark/final_audit.py` checks predecessor completion times, rejects incomplete partitions, and compares against the global declaration inventory. `C1584Expected.lean` imports the trusted statement alone. The conjunction and minimum are compared to its definitions. The pinned Leaps code compares both bounds. The direct walk covers those four roots plus `fitsThree_complete`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. No proof module declares an axiom.
* `records/replay/final/` contains the actual assembled Lean audit program, output and completion record. There were 4,269 declaration entries with 4,035 distinct names. The additional 234 occurrences are duplicate theorems with matching types, level parameters and declaration lists. Lean's standard replay omits 29 generated partial helpers and one unsafe constructor implementation. The audit checks that no safe proof-module declaration refers directly to an unsafe or partial constant.

An optional independent single-process test on a sufficiently long-lived machine is `python3 -B ../benchmark/verify_result.py "$out" --replay` from the configured formal shell after the clean build. This invokes `lean -j1 -s131072 --run ../upstream/check_lean.lean "$audit/check.json"` with a new audit directory and the isolated library. The unchanged checker must return JSON `{}`, empty stderr and exit zero, followed by successful input checks. The original attempt in `records/clean/interrupted/` has empty streams with no JSON result.

## Recorded measurements and pins

| Operation | Elapsed seconds | Maximum process RSS, KiB |
| --- | ---: | ---: |
| Clean build with concurrency and interruptions | 8,102.284 | 7,913,228 |
| Preflight | 14.474 | 2,725,740 |
| Complete grouped replay | 16,090.155 | 8,276,412 |
| Final Lean type and axiom audit | 15.951 | 2,732,988 |

The clean build summed to 22,862.881 module seconds and replay to 34,110.495 group seconds. Elapsed intervals span the first start to last finish. Peak RSS is for a single process. The proof has 566 modules and 735,089 bytes before metadata. The 465,015-byte and 498,199-byte private candidate trees were preserved separately. They were not used in this run.

| Input or record | Revision or SHA-256 |
| --- | --- |
| Lean 4.36.0 | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Trusted covering statement | `41c18332656a57747f3a5e467cdb118fe3e32323a68f21fc4689f939d192802e` |
| Unmodified Leaps checker | `671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd` |
| Clean dependency record | `4827c1e41c34d924751b915dc61fc6688bc80eba2943830f6fec7ffec2287239` |
| Group summary | `b121b725f9ebe5887e21f3e911671ac8b18e07e186a70bb7ca625c7161e31e7f` |
| Final completion record | `85614e57439ff30f8ae09239ded007faa46b18788bab2efc893aa1bfb2d3cdc6` |

All file digests, including those of the two group clients, are in `SHA256SUMS.packet`. The bundled MIT license preserves the original attribution. Absolute paths in the historical logs describe the recorded workstation. No external service, public repository, dashboard or submission is updated by the reproduction scripts.
