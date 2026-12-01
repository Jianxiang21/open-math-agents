#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/erdos288-lean.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
lake env sh -eu -c '
    src=$1
    build=$2
    export LEAN_PATH="$build:$LEAN_PATH"
    for module in LengthSearch Length8 Dyadic EndpointCases HarmonicMean SylvesterPrior IntervalMatchingPrior Quartile ShortLower BandTools TrialProducts TrialFacts FastBands FastFacts BoundsCertified SmoothWitness Separation Growth UpperTwo UpperThree DenominatorGrowth DenominatorFactorials UniformDenominator LcmRecovery IntervalCancellation PeriodicCancellation ShortPeriods LeastPeriods
    do
        lean -R "$src" -o "$build/$module.olean" "$src/$module.lean"
    done
' sh "$src" "$build"
