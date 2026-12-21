#!/bin/sh
# Count theorem and lemma declarations in EmergentPhysics and ToEBenchmark.
cd "$(dirname "$0")/.." || exit 1
grep -rhE '^(theorem|lemma)' EmergentPhysics ToEBenchmark | wc -l | tr -d ' '
