#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Audit.lean
lake env lean --run TestPlanar.lean
lake env lean --run RunCert.lean
lake env lean --run RunNew.lean
lake env lean KernelCheck.lean
