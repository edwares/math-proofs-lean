#!/usr/bin/env bash
# Run in an extracted private source packet. Requires Linux, Python 3.10+, Git and elan.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
if [[ $# != 1 || "$1" != /* ]]; then
    echo 'Usage: bash attestation/reproduce.sh /absolute/path/to/a/new-or-resumable-build' >&2
    exit 2
fi
out=$1
if [[ -f SHA256SUMS.packet ]]; then sha256sum --quiet -c SHA256SUMS.packet; fi
python3 -B attestation/inspect_evidence.py
cd formal
ulimit -s 131072
unset LEAN_PATH
export LEAN_NUM_THREADS=1 MIMALLOC_PURGE_DELAY=0
if [[ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]]; then
    lake exe cache get
fi
LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEAN_PATH
python3 -B ../check_size.py . Geo.Result
python3 -B ../benchmark/clean.py "$out" Geo.Checkpoint
if [[ ! -s "$out/packet-audit.txt" ]]; then
    python3 -B ../benchmark/verify_result.py "$out" | tee "$out/packet-preflight.log"
    awk '/^clean build, exact statements and axiom audit passed / {sub(/^clean build, exact statements and axiom audit passed /,""); print}' "$out/packet-preflight.log" > "$out/packet-audit.txt"
fi
audit=$(cat "$out/packet-audit.txt")
test -f "$audit/closure.json"
python3 -B ../benchmark/clean_records.py "$out" --table "$out/clean-build.tsv"
python3 -B ../benchmark/replay_all.py "$out" "$audit" --run --jobs 4 --budget 14500
python3 -B ../benchmark/replay_all.py "$out" "$audit" --check
python3 -B ../benchmark/final_audit.py "$out" "$audit"
python3 -B ../benchmark/replay_records.py "$out" "$audit" "$out/replay-records"
