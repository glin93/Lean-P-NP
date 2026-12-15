#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=.
lean --version
lean -DwarningAsError=true -o BeyondDean.olean BeyondDean.lean
lean -DwarningAsError=true Lab.lean
