#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
bash "$DIR/verify_c99.sh"
OMP_NUM_THREADS=1 python3 -B "$DIR/check_exact.py"
OMP_NUM_THREADS=1 python3 -B "$DIR/check_asymptotics.py"
