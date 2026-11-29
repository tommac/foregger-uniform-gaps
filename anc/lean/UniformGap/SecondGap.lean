import UniformGap.Positions

/-!
# The second gap in Foregger's inequality

**Theorem.**  Let `n ≥ 2` and let `A` be a doubly stochastic `n × n` matrix whose support is
nearly decomposable.  If `A` has at least `2n + 2` nonzero entries, then

  `per A ≥ γ · 2^(1-n)`,   `γ = 1.29283…`

(`second_gap`; `γ` is `gammaC`, the real root of `16z³ - 317z² + 13056z - 16384`).

A nearly decomposable matrix of order `n` has at least `2n` nonzero entries.  With exactly
`2n` its support is a cycle, and the bound is Foregger's `2^(1-n)`; with at least `2n + 1` the
bound is `(32/27) · 2^(1-n)` (`uniform_gap_of_entries`); with at least `2n + 2` it is
`γ · 2^(1-n)`.

The proof is the induction of the first gap, for the class of nearly decomposable supports
with at least `2n + 2` positions:

* a contraction removes at most two positions (`positions_le_positions_contractMatrix`);
* a terminal core of order one has at least four occurrences
  (`four_le_card_of_positions_order_one`), so its gap is at least `log (27/16)`;
* a terminal core of order two has gap at least `log γ` (`gap_ge_order_two_gamma`);
* a terminal core of order at least three without a nontrivial tight cut has gap at least
  `log (8192/6561) + log (32/27)` (`gap_ge_cutFree_strong`);
* with a nontrivial tight cut, the gap exceeds the gap of the remainder, and the remainder
  has two rows or two columns of degree at least three, hence at least `2n + 2` positions
  (`positions_expSupport_ge_of_hubs`), so the induction hypothesis applies to it.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The second gap at order `n`: on the face of every nearly decomposable support of order
`n` with at least `2n + 2` positions, the permanent is at least `γ · 2^(1-n)`. -/
def Gap2At (n : ℕ) : Prop :=
  ∀ D : Fin n → Fin n → Prop, NearlyDecomposable D → 2 * n + 2 ≤ positions D →
    ∀ A : Square n, InFace D A → gammaC * foreggerTarget n ≤ permanent A

/-- The second gap below order `N`. -/
def Gap2Below (N : ℕ) : Prop := ∀ m, m < N → Gap2At m

theorem Gap2Below.mono {N N' : ℕ} (h : Gap2Below N) (hle : N' ≤ N) : Gap2Below N' :=
  fun m hm => h m (lt_of_lt_of_le hm hle)

section Cores

variable {U V E : Type*} [Fintype U] [Fintype V] [Fintype E]
  [DecidableEq U] [DecidableEq V] [DecidableEq E] {row : E → U} {col : E → V}

/-- The canonical expansion of an FI core of order at least two with two rows, or two
columns, carrying at least three occurrences each has at least `2n + 2` positions. -/
theorem positions_expSupport_ge_of_hubs (hbal : Fintype.card U = Fintype.card V)
    (hFI : CoreFI row col univ) (h2 : 2 ≤ Fintype.card U) {n : ℕ}
    (eR : Fin n ≃ U ⊕ ↥(removableSet row col univ))
    (eC : Fin n ≃ V ⊕ ↥(removableSet row col univ))
    (hhub : (∃ u u' : U, u ≠ u' ∧ 3 ≤ (rowSet row u).card ∧ 3 ≤ (rowSet row u').card) ∨
      ∃ v v' : V, v ≠ v' ∧ 3 ≤ ((univ : Finset E).filter fun e => col e = v).card ∧
        3 ≤ ((univ : Finset E).filter fun e => col e = v').card) :
    2 * n + 2 ≤ positions (expSupport row col (removableSet row col univ) eR eC) := by
  have hND := nearlyDecomposable_expSupport_canonical hbal hFI h2 eR eC
  have hn : 2 ≤ n := by
    have h := Fintype.card_congr eR
    rw [Fintype.card_fin, Fintype.card_sum] at h
    omega
  rcases hhub with ⟨u, u', hne, hu, hu'⟩ | ⟨v, v', hne, hv, hv'⟩
  · exact positions_ge_of_two_hub_rows hn hND.1
      (fun h => hne (Sum.inl.inj (eR.symm.injective h)))
      (three_le_rowDegreeOn_expSupport hFI eR eC hu)
      (three_le_rowDegreeOn_expSupport hFI eR eC hu')
  · exact positions_ge_of_two_hub_cols hn hND.1
      (fun h => hne (Sum.inl.inj (eC.symm.injective h)))
      (three_le_columnDegreeOn_expSupport hFI eR eC hv)
      (three_le_columnDegreeOn_expSupport hFI eR eC hv')

/-- **`G_R ≥ log γ` for a canonical remainder with two hubs on one side.** -/
theorem canonical_gap_ge₂ {N : ℕ} (hIH : Gap2Below N)
    (hbal : Fintype.card U = Fintype.card V) (hFI : CoreFI row col univ)
    (h2 : 2 ≤ Fintype.card U) (hlt : Fintype.card U + (removableSet row col univ).card < N)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ)
    (hhub : (∃ u u' : U, u ≠ u' ∧ 3 ≤ (rowSet row u).card ∧ 3 ≤ (rowSet row u').card) ∨
      ∃ v v' : V, v ≠ v' ∧ 3 ≤ ((univ : Finset E).filter fun e => col e = v).card ∧
        3 ≤ ((univ : Finset E).filter fun e => col e = v').card) :
    log gammaC ≤ normalizedGap row col (removableSet row col univ) x := by
  have hcR : Fintype.card (U ⊕ ↥(removableSet row col univ)) =
      Fintype.card U + (removableSet row col univ).card := by
    rw [Fintype.card_sum, Fintype.card_coe]
  have hcC : Fintype.card (V ⊕ ↥(removableSet row col univ)) =
      Fintype.card U + (removableSet row col univ).card := by
    rw [Fintype.card_sum, Fintype.card_coe, hbal]
  exact gap_ge_of_face_bound _ (Fintype.equivFinOfCardEq hcR).symm
    (Fintype.equivFinOfCardEq hcC).symm hμ (by omega) gammaC_pos
    (hIH _ hlt _ (nearlyDecomposable_expSupport_canonical hbal hFI h2 _ _)
      (positions_expSupport_ge_of_hubs hbal hFI h2 _ _ hhub))

/-- **Core with a nontrivial tight cut, second gap.**  Let `H` be a balanced FI core of
minimum occurrence degree at least three with a nontrivial tight cut, and `x` a positive
feasible flow.  Assume the second gap below order `h + |L(H)|`.  Then
`G_{H,L(H)}(x) > log γ`. -/
theorem gap₂_gt_tightCut (hbal : Fintype.card U = Fintype.card V)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ)
    (hex : ∃ R C, IsNontrivialShore row col R C)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    (hIH : Gap2Below (Fintype.card U + (removableSet row col univ).card)) :
    log gammaC < normalizedGap row col (removableSet row col univ) x := by
  obtain ⟨u⟩ : Nonempty U := by
    obtain ⟨R, C, hRC⟩ := hex
    have hk := three_le_card_of_nontrivialShore hbal hRC
    exact Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e, -, -⟩ := hFI.2 u
  have : Nonempty E := ⟨e⟩
  obtain ⟨K, hnt₁, hnt₂, hcut₁ | hcut₂⟩ :=
    lavi_lemma_6_2 hbal (covered_of_positive_flow hμ hpos) hex
  · -- the leaf is `H₁`, the remainder is `D_can(H₂)`; two columns of `S₂` are hubs
    have hV₂ : 1 < Fintype.card K.V₂ := by
      have := K.card_V₂ hbal
      omega
    obtain ⟨w, w', hww⟩ := Fintype.one_lt_card_iff.1 hV₂
    have hw : 3 ≤ ((univ : Finset K.E₂).filter fun e => K.col₂ e = w).card := by
      rw [K.card_colSet₂ w]
      exact hmin.2 w.1
    have hw' : 3 ≤ ((univ : Finset K.E₂).filter fun e => K.col₂ e = w').card := by
      rw [K.card_colSet₂ w']
      exact hmin.2 w'.1
    exact gap_gt_of_leaf₁ K hbal hFI hmin hnt₁ hnt₂ hcut₁ hμ hpos
      (canonical_gap_ge₂ hIH (K.card_factor₂ hbal) (K.coreFI_factors hbal hFI).2
        (K.two_le_card_factor₂ hbal hnt₂)
        (K.remainder_lt₁ hbal hFI hmin hnt₁ hnt₂ hcut₁ hμ hpos) (K.isCoreLaw_push₂ hμ)
        (Or.inr ⟨w, w', hww, hw, hw'⟩))
  · -- the leaf is `H₂`, the remainder is `D_can(H₁)`; two rows of `S₁` are hubs
    have hU₁ : 1 < Fintype.card K.U₁ := K.two_le_card_factor₁ hnt₁
    obtain ⟨w, w', hww⟩ := Fintype.one_lt_card_iff.1 hU₁
    have hw : 3 ≤ (rowSet K.row₁ w).card := by
      rw [K.card_rowSet₁ w]
      exact hmin.1 w.1
    have hw' : 3 ≤ (rowSet K.row₁ w').card := by
      rw [K.card_rowSet₁ w']
      exact hmin.1 w'.1
    exact gap_gt_of_leaf₂ K hbal hFI hmin hnt₁ hnt₂ hcut₂ hμ hpos
      (canonical_gap_ge₂ hIH K.card_factor₁ (K.coreFI_factors hbal hFI).1
        (K.two_le_card_factor₁ hnt₁)
        (K.remainder_lt₂ hbal hFI hmin hnt₁ hnt₂ hcut₂ hμ hpos) (K.isCoreLaw_push₁ hμ)
        (Or.inl ⟨w, w', hww, hw, hw'⟩))

/-- **The terminal branch at the core level, second gap.**  Let `H` be a balanced FI core of
order `h ≥ 1` and minimum occurrence degree at least three, with at least four occurrences
if `h = 1`, and let `x` be a positive feasible flow.  Assume the second gap below order
`h + |L(H)|`.  Then `G_{H,L(H)}(x) ≥ log γ`. -/
theorem terminal_gap_ge₂ (hbal : Fintype.card U = Fintype.card V) (hU : 1 ≤ Fintype.card U)
    (hFI : CoreFI row col univ) (hmin : MinOccDegreeThree row col univ)
    {x : E → ℝ} {μ : LMatch row col → ℝ} (hμ : IsCoreLaw row col x μ) (hpos : ∀ e, 0 < x e)
    (hIH : Gap2Below (Fintype.card U + (removableSet row col univ).card))
    (hq : Fintype.card U = 1 → 4 ≤ Fintype.card E) :
    log gammaC ≤ normalizedGap row col (removableSet row col univ) x := by
  rcases Nat.lt_or_ge (Fintype.card U) 3 with hlt | hk
  · rcases Nat.lt_or_ge (Fintype.card U) 2 with h1 | h2
    · have hU1 : Fintype.card U = 1 := by omega
      have hq4 := hq hU1
      obtain ⟨h1', h2', h3', -⟩ := lavi_eq_7_2 hbal hU1 (by omega) hμ
      have hrf : (27 / 16 : ℝ) ≤ rowFactor (Fintype.card E) :=
        calc (27 / 16 : ℝ) = 32 / 27 * (729 / 512) := by norm_num
          _ ≤ 32 / 27 * (729 / 512) ^ (Fintype.card E - 3) :=
              mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by norm_num)
          _ ≤ rowFactor (Fintype.card E) := rowFactor_secant (by omega)
      have hlog := Real.log_le_log (by norm_num) hrf
      have hγ := log_gammaC_le_log_27_16
      rw [h1']
      linarith
    · exact gap_ge_order_two_gamma hbal (by omega) hFI hmin hμ
  by_cases hcut : CutFree row col
  · exact log_gammaC_le_add.trans (gap_ge_cutFree_strong hbal hFI hmin hcut hk hμ)
  · refine (gap₂_gt_tightCut hbal hFI hmin ?_ hμ hpos hIH).le
    by_contra h
    exact hcut fun R C hRC => h ⟨R, C, hRC⟩

end Cores

/-- **The terminal branch at interior points, second gap.** -/
theorem terminal_interior_gap₂ {m : ℕ} (hn : 3 ≤ m + 1)
    (D : Fin (m + 1) → Fin (m + 1) → Prop) (hND : NearlyDecomposable D) (hterm : Terminal D)
    {A : Square (m + 1)} (hA : InFace D A) (hfull : ∀ i j, D i j → A i j ≠ 0)
    (hpos2 : 2 * (m + 1) + 2 ≤ positions D) (hIH : Gap2Below (m + 1)) :
    gammaC * foreggerTarget (m + 1) ≤ permanent A := by
  obtain ⟨U, V, E, iU, iV, iE, dU, dV, dE, row, col, hbal, hFI, hmin, eR, eC, hiso⟩ :=
    lavi_lemma_2_5_univ hn D hND hterm
  have hDeq : D = expSupport row col (removableSet row col univ) eR eC :=
    funext fun i => funext fun j => propext (hiso i j)
  have hAexp : InFace (expSupport row col (removableSet row col univ) eR eC) A :=
    ⟨hA.1, fun i j h => (hiso i j).1 (hA.2 i j h)⟩
  have hpos := liftFlow_pos _ eR eC hAexp fun i j h => hfull i j ((hiso i j).2 h)
  obtain ⟨μ, hμ⟩ := exists_isCoreLaw_liftFlow _ eR eC hAexp
  have hcard : m + 1 = Fintype.card U + (removableSet row col univ).card :=
    (lavi_eq_3_7 eR eC ⟨μ, hμ⟩).2
  have hU : 1 ≤ Fintype.card U := by
    rcases eR 0 with u | ℓ
    · exact Fintype.card_pos_iff.2 ⟨u⟩
    · exact Fintype.card_pos_iff.2 ⟨row ℓ.1⟩
  have hq : Fintype.card U = 1 → 4 ≤ Fintype.card E := by
    intro hU1
    obtain ⟨u⟩ : Nonempty U := Fintype.card_pos_iff.1 (by omega)
    have hE3 : 3 ≤ Fintype.card E := (hmin.1 u).trans (Finset.card_le_univ _)
    refine four_le_card_of_positions_order_one hU1 (by omega) eR eC ?_
    rw [← hDeq]
    exact hpos2
  have hgap := terminal_gap_ge₂ hbal hU hFI hmin hμ hpos (hIH.mono (by omega)) hq
  have hexp : gammaC ≤ Real.exp (normalizedGap row col (removableSet row col univ)
      (liftFlow row col (removableSet row col univ) eR eC A)) := by
    rw [← Real.exp_log gammaC_pos]
    exact Real.exp_le_exp.2 hgap
  calc gammaC * foreggerTarget (m + 1) = foreggerTarget (m + 1) * gammaC := mul_comm _ _
    _ ≤ foreggerTarget (m + 1) * Real.exp (normalizedGap row col (removableSet row col univ)
          (liftFlow row col (removableSet row col univ) eR eC A)) :=
        mul_le_mul_of_nonneg_left hexp (foreggerTarget_pos _).le
    _ ≤ permanent A := permanent_ge_exp_gap _ eR eC hAexp

/-- **The contraction branch, second gap, column form.** -/
theorem contraction_gap₂_column {m : ℕ} (hm : 2 ≤ m) (hIH : Gap2At m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hpos2 : 2 * (m + 1) + 2 ≤ positions D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    {r s c : Fin (m + 1)} (hrs : r ≠ s) (hrc : D r c) (hsc : D s c)
    (hdeg : columnDegreeOn D c = 2)
    (hND : NearlyDecomposableOn (contractColumn D r s c)) :
    gammaC * foreggerTarget (m + 1) ≤ permanent A := by
  obtain ⟨hDS, hNDc, hper⟩ := faceMinimizer_contraction_nd hD hA hrs hrc hsc hdeg hND
  have hp := positions_le_positions_contractMatrix hm hD hA hrs hrc hsc hdeg
  have hB := hIH _ hNDc (by omega) _ (inFace_support hDS)
  rw [hper, ← two_mul_foreggerTarget_succ (by omega : 1 ≤ m)] at hB
  linarith

/-- **The contraction branch, second gap, row form**, by transposition. -/
theorem contraction_gap₂_row {m : ℕ} (hm : 2 ≤ m) (hIH : Gap2At m)
    {D : Fin (m + 1) → Fin (m + 1) → Prop} (hD : NearlyDecomposable D)
    (hpos2 : 2 * (m + 1) + 2 ≤ positions D) {A : Square (m + 1)} (hA : FaceMinimizer D A)
    {r c d : Fin (m + 1)} (hcd : c ≠ d) (hrc : D r c) (hrd : D r d)
    (hdeg : rowDegreeOn D r = 2)
    (hND : NearlyDecomposableOn (contractRow D r c d)) :
    gammaC * foreggerTarget (m + 1) ≤ permanent A := by
  have h := contraction_gap₂_column hm hIH (nearlyDecomposable_transposeSupport hD)
    (by rw [positions_transposeSupport]; exact hpos2)
    (faceMinimizer_transpose hA) hcd (show transposeSupport D c r from hrc)
    (show transposeSupport D d r from hrd) hdeg
    ((nearlyDecomposableOn_contractRow_iff D r c d).1 hND)
  rwa [permanent_transpose] at h

/-- **The induction for the second gap.**  In every order `n`, on the face of every nearly
decomposable support with at least `2n + 2` positions, the permanent is at least
`γ · foreggerTarget n`. -/
theorem gap2At_all : ∀ n, Gap2At n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hD hpos2 A hA
    rcases Nat.lt_or_ge n 3 with hlt | hge
    · exfalso
      interval_cases n
      · simp [positions] at hpos2
      · exact not_inFace_of_nearlyDecomposable_one hD A hA
      · have hdeg : ∀ i, rowDegreeOn D i ≤ 2 := fun i => by
          unfold rowDegreeOn
          exact (Finset.card_le_univ _).trans (by simp)
        have h0 := hdeg 0
        have h1 := hdeg 1
        unfold positions at hpos2
        rw [Fin.sum_univ_two] at hpos2
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨Y, hY⟩ := exists_faceMinimizer ⟨A, hA⟩
      refine le_trans ?_ (hY.2 A hA)
      by_cases hT : Terminal D
      · exact terminal_interior_gap₂ hge D hD hT hY.1
          (fun i j h => (faceMinimizer_support_eq_of_nearlyDecomposable hD hY i j).2 h)
          hpos2 (fun k hk => ih k hk)
      · rcases (exists_nd_contraction_iff_not_terminal D).2 hT with
          ⟨r, s, c, hrs, hrc, hsc, hdeg, hND⟩ | ⟨r, c, d, hcd, hrc, hrd, hdeg, hND⟩
        · exact contraction_gap₂_column (by omega) (ih m (Nat.lt_succ_self m)) hD hpos2 hY
            hrs hrc hsc hdeg hND
        · exact contraction_gap₂_row (by omega) (ih m (Nat.lt_succ_self m)) hD hpos2 hY hcd
            hrc hrd hdeg hND

/-- **The second gap on a face.**  If a nearly decomposable support `D` of order `n ≥ 2` has
at least `2n + 2` positions, then every doubly stochastic matrix supported in `D` has
permanent at least `γ · 2^(1-n)`. -/
theorem second_gap_face {n : ℕ} (hn : 2 ≤ n) {D : Fin n → Fin n → Prop}
    (hD : NearlyDecomposable D) (hpos : 2 * n + 2 ≤ positions D) {A : Square n}
    (hA : InFace D A) : gammaC * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A := by
  rw [← foreggerTarget_eq_zpow (by omega)]
  exact gap2At_all n D hD hpos A hA

/-- **The second gap.**  Let `n ≥ 2` and let `A` be a doubly stochastic `n × n` matrix whose
support is nearly decomposable.  If `A` has at least `2n + 2` nonzero entries, then
`per A ≥ γ · 2^(1-n)`, where `γ = 1.29283…` is `gammaC`. -/
theorem second_gap {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hcard : 2 * n + 2 ≤ (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    gammaC * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ≤ permanent A :=
  second_gap_face hn hND (by rw [positions_support]; exact hcard) (inFace_support hA)

end UniformGap
