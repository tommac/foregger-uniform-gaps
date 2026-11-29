#!/usr/bin/env bash
# Independent kernel check of the final theorems.
#
# Exports the dependency closure of the final theorems (including Mathlib, RealRooted and
# the formalization of Lavi's proof) with the toolchain's `leanexport`, then checks the
# export with `nanoda_bin`, an independent Lean type checker written in Rust, permitting
# only Lean's three standard axioms: any other axiom in the export is a hard error.  Unlike
# `#print axioms`, this does not rely on axiom lists recorded in the compiled files.
#
# Run from the package root after `lake build`.  The export is several hundred MB and is
# deleted afterwards.  Set RUN to replace `lake env` (for example RUN="env LEAN_PATH=...").
set -euo pipefail

RUN="${RUN:-lake env}"
PREFIX="$($RUN lean --print-prefix)"
for tool in leanexport nanoda_bin; do
  if [ ! -x "$PREFIX/bin/$tool" ]; then
    echo "missing $PREFIX/bin/$tool (expected in the Lean toolchain)" >&2
    exit 1
  fi
done

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

DECLS=(
  UniformGap.uniform_gap
  UniformGap.uniform_gap_face
  UniformGap.uniform_gap_of_not_isCycleSupport
  UniformGap.uniform_gap_of_hub
  UniformGap.uniform_gap_of_entries
  UniformGap.uniform_gap_sharp
  UniformGap.uniform_gap_eq_iff
  UniformGap.uniform_gap_eq_iff_of_entries
  UniformGap.uniform_gap_unique
  UniformGap.uniform_gap_unique_order
  UniformGap.uniform_gap_thetaT
  UniformGap.thetaT_eq
  UniformGap.gapAt_all
  UniformGap.isThetaT_of_eq
  UniformGap.three_charges
  UniformGap.contract_half
  UniformGap.second_gap
  UniformGap.second_gap_face
  UniformGap.second_gap_sharp
  UniformGap.gap2At_all
  UniformGap.gammaC_cubic
  UniformGap.gammaC_lt
  UniformGap.gammaC_gt
  UniformGap.five_charges
)

$RUN "$PREFIX/bin/leanexport" UniformGap -- "${DECLS[@]}" > "$WORK/export.ndjson"
echo "exported $(wc -c < "$WORK/export.ndjson") bytes"

# nanoda prints the checked statements of DECLS back, so the log shows what was checked.
PP_DECLS="$(printf '"%s", ' "${DECLS[@]}")"
PP_DECLS="[${PP_DECLS%, }]"

cat > "$WORK/nanoda.json" <<JSON
{
  "export_file_path": "$WORK/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_declars": $PP_DECLS,
  "pp_to_stdout": true,
  "pp_options": {"explicit": false, "proofs": false, "indent": 2, "width": 100},
  "print_success_message": true
}
JSON

"$PREFIX/bin/nanoda_bin" "$WORK/nanoda.json"
