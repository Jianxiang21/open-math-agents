#!/bin/sh
set -eu
source_dir=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
module_dir=$(mktemp -d "${TMPDIR:-/tmp}/a302987-sample.XXXXXXXX")
trap 'rm -rf "$module_dir"' EXIT
lake env sh -eu -c '
    source_dir=$1
    module_dir=$2
    export LEAN_PATH="$module_dir:$LEAN_PATH"
    for source in "$source_dir/PrattCertificates.lean" "$source_dir"/PrimeBlock*.lean "$source_dir/Supplement.lean"
    do
        module=$(basename "$source" .lean)
        lean -R "$source_dir" -o "$module_dir/$module.olean" "$source"
    done
' sh "$source_dir" "$module_dir"
