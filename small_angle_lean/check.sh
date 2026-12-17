#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -x "$PWD/.elan/bin/lake" ]]; then
  export ELAN_HOME="$PWD/.elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
if grep -nE '(^|[[:space:]])(axiom|sorry|admit)([[:space:]]|$)' FourierLowerBound.lean FourierLowerBound/*.lean; then
  echo 'Unproved declaration or placeholder detected.' >&2
  exit 1
fi
lake build
if [[ "${1:-}" == "--replay" ]]; then
  modules=(FourierLowerBound)
  for path in FourierLowerBound/*.lean; do
    name="${path%.lean}"
    modules+=("${name//\//.}")
  done
  LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake env lean --run Replay.lean "${modules[@]}"
fi
