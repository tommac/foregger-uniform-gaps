import UniformGap

/-! Run `lake env lean AxiomAudit.lean`.  Each theorem below should report only
`[propext, Classical.choice, Quot.sound]`; `scripts/check_axioms.py` checks the output
(`lake env lean AxiomAudit.lean > axioms.txt; python3 scripts/check_axioms.py AxiomAudit.lean
axioms.txt`).  `#print axioms` reads the axiom lists recorded in the compiled files;
`scripts/kernel_check.sh` re-checks the final theorems with an independent kernel. -/

open UniformGap

-- The three charges
#print axioms tangent_le_subdivCharge
#print axioms three_charges
-- Terminal cores of order one and two
#print axioms gap_ge_order_one
#print axioms normalizedGap_ge_order_two
#print axioms gap_ge_order_two
#print axioms gap_ge_of_face_bound
-- The remainder is not a cycle support
#print axioms three_le_rowDegreeOn_expSupport
#print axioms three_le_columnDegreeOn_expSupport
#print axioms not_isCycleSupport_expSupport
#print axioms canonical_gap_ge
-- The tight-cut case and the terminal branch
#print axioms gap_gt_of_leaf₁
#print axioms gap_gt_of_leaf₂
#print axioms gap_gt_tightCut
#print axioms terminal_gap_ge
#print axioms terminal_interior_gap
-- The contraction branch
#print axioms isCycleSupport_of_contractColumn
#print axioms isCycleSupport_of_transposeSupport
#print axioms not_isCycleSupport_contractMatrix
#print axioms contraction_gap_column
#print axioms contraction_gap_row
-- The theorem
#print axioms gapAt_all
#print axioms uniform_gap_of_not_isCycleSupport
#print axioms uniform_gap
#print axioms uniform_gap_face
#print axioms uniform_gap_of_hub
#print axioms uniform_gap_of_entries
#print axioms uniform_gap_sharp
-- Equality: the terminal branch
#print axioms tangent_lt_subdivCharge
#print axioms order_one_eq
#print axioms gap_gt_order_two
#print axioms terminal_gap_eq
-- Equality: the contraction branch
#print axioms contract_half
#print axioms contract_half_row
#print axioms sum_thirds
#print axioms no_equality_contraction_column
#print axioms no_equality_contraction_row
-- Equality: the theorem
#print axioms thetaT_eq
#print axioms terminal_interior_eq
#print axioms isThetaT_of_eq
#print axioms uniform_gap_unique
#print axioms uniform_gap_unique_order
#print axioms uniform_gap_thetaT
#print axioms uniform_gap_eq_iff
#print axioms uniform_gap_eq_iff_of_entries
#print axioms permanent_thetaT
-- The second gap: the constant
#print axioms exists_t0
#print axioms log_t0_rel
#print axioms gammaC_cubic
#print axioms gammaC_lt
#print axioms gammaC_gt
#print axioms five_charges
-- The second gap: cores
#print axioms gap_ge_of_disjoint_bundles
#print axioms gap_ge_order_two_gamma
#print axioms gap_ge_cutFree_strong
-- The second gap: counting positions
#print axioms positions_eq_sum_columnDegreeOn
#print axioms positions_support
#print axioms positions_ge_of_two_hub_rows
#print axioms positions_ge_of_two_hub_cols
#print axioms positions_le_positions_contractMatrix
#print axioms four_le_card_of_positions_order_one
-- The second gap: the induction and the theorem
#print axioms positions_expSupport_ge_of_hubs
#print axioms canonical_gap_ge₂
#print axioms gap₂_gt_tightCut
#print axioms terminal_gap_ge₂
#print axioms terminal_interior_gap₂
#print axioms contraction_gap₂_column
#print axioms contraction_gap₂_row
#print axioms gap2At_all
#print axioms second_gap_face
#print axioms second_gap
-- The second gap: sharpness
#print axioms normalizedGap_flow6
#print axioms second_gap_sharp
