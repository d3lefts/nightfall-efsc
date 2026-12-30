#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version | grep -F 'version 4.36.0'
python3 scripts/verify-provenance.py
lake exe cache get Mathlib
lake build
lake env leanchecker --verbose FrozenFlagship
lake env leanchecker --verbose PublicationBounds
lake env leanchecker --verbose Solution
./scripts/verify-comparator.sh
