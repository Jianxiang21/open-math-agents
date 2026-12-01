#!/bin/sh
set -eu
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
module_dir=$(mktemp -d "${TMPDIR:-/tmp}/a302987-lean.XXXXXXXX")
trap 'rm -rf "$module_dir"' EXIT
lake env sh -eu -c '
    source_dir=$1
    module_dir=$2
    export LEAN_PATH="$module_dir:$LEAN_PATH"
    for module in PrimePowers Periods PrimePowerPeriods Reciprocity PrimitiveDivisors InfiniteCandidates TwoLargeFactors
    do
        lean -R "$source_dir" -o "$module_dir/$module.olean" "$source_dir/$module.lean"
    done
    if test -f "$source_dir/Examples.lean"
    then
        lean "$source_dir/Examples.lean"
    else
        lean -R "$source_dir" -o "$module_dir/PrattCertificates.olean" "$source_dir/PrattCertificates.lean"
        lean "$source_dir/CertifiedExamples.lean"
    fi
' sh "$source_dir" "$module_dir"
