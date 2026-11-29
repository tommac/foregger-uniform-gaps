import UniformGap.EqualityContraction

/-!
# The equality case of the gap theorem

**Theorem.**  Let `n ≥ 2` and let `A` be a doubly stochastic `n × n` matrix whose support is
nearly decomposable and not a cycle support.  If `per A = (32/27) · 2^(1-n)`, then `n = 4`
and `A` is obtained by permuting the rows and columns of

```
        1/3  1/3  1/3   0
  T  =  2/3   0    0   1/3
         0   2/3   0   1/3
         0    0   2/3  1/3
```

(`uniform_gap_unique`; the matrix is `thetaT`, displayed by `thetaT_eq`).  Conversely `T`
attains the bound (`uniform_gap_thetaT`), and `uniform_gap_eq_iff` states the equivalence.

The proof is an induction on the order.  A matrix attaining the bound minimizes the
permanent on the face of its support.  If the support is terminal, `terminal_gap_eq` shows
that the core has order one and three occurrences with flows `1/3`, which is the matrix `T`
(`terminal_interior_eq`).  If it is not terminal, `no_equality_contraction_column` and
`no_equality_contraction_row` give a contradiction.
-/

namespace UniformGap

open LaviSection2 Finset Real

/-- The extremal matrix `T` of the gap theorem, of order four: entries `1/3`, `2/3` and `0`
on the theta graph `Θ(3,3,3)`.  See `thetaT_eq` for the explicit form. -/
noncomputable def thetaT : Square 4 := fun i j =>
  if (i : ℕ) = 0 then (if (j : ℕ) = 3 then 0 else 1 / 3)
  else if (j : ℕ) = 3 then 1 / 3
  else if (j : ℕ) + 1 = (i : ℕ) then 2 / 3 else 0

/-- The matrix `T` written out. -/
theorem thetaT_eq :
    thetaT = !![1 / 3, 1 / 3, 1 / 3, 0; 2 / 3, 0, 0, 1 / 3; 0, 2 / 3, 0, 1 / 3;
      0, 0, 2 / 3, 1 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thetaT]

/-- Every entry of `T` is `0`, `1/3` or `2/3`. -/
theorem thetaT_thirds (i j : Fin 4) :
    thetaT i j = 0 ∨ thetaT i j = 1 / 3 ∨ thetaT i j = 2 / 3 := by
  unfold thetaT
  split_ifs <;> simp

/-- `A` is the matrix `T` up to permutations of rows and columns.  The two bijections with
`Fin 4` force the order of `A` to be four. -/
def IsThetaT {n : ℕ} (A : Square n) : Prop :=
  ∃ σ τ : Fin n ≃ Fin 4, ∀ i j, A i j = thetaT (σ i) (τ j)

theorem IsThetaT.thirds {n : ℕ} {A : Square n} (h : IsThetaT A) (i j : Fin n) :
    A i j = 0 ∨ A i j = 1 / 3 ∨ A i j = 2 / 3 := by
  obtain ⟨σ, τ, hA⟩ := h
  rw [hA]
  exact thetaT_thirds _ _

theorem IsThetaT.order_eq {n : ℕ} {A : Square n} (h : IsThetaT A) : n = 4 := by
  obtain ⟨σ, -, -⟩ := h
  simpa using Fintype.card_congr σ

/-- **Equality in the terminal branch, for matrices.**  Let `D` be a terminal nearly
decomposable support of order `m + 1 ≥ 3`, and let `A ∈ Ω(D)` have support exactly `D`.
Assume the gap bound below order `m + 1`.  If `per A ≤ (32/27) · 2^(-m)`, then `A` is the
matrix `T` up to permutations of rows and columns. -/
theorem terminal_interior_eq {m : ℕ} (hn : 3 ≤ m + 1)
    (D : Fin (m + 1) → Fin (m + 1) → Prop) (hND : NearlyDecomposable D) (hterm : Terminal D)
    {A : Square (m + 1)} (hA : InFace D A) (hfull : ∀ i j, D i j → A i j ≠ 0)
    (hIH : GapBelow (m + 1)) (hle : permanent A ≤ 32 / 27 * foreggerTarget (m + 1)) :
    IsThetaT A := by
  obtain ⟨U, V, E, iU, iV, iE, dU, dV, dE, row, col, hbal, hFI, hmin, eR, eC, hiso⟩ :=
    lavi_lemma_2_5_univ hn D hND hterm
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
  -- the gap at the flow of `A` is at most `log (32/27)`
  have hexp := permanent_ge_exp_gap _ eR eC hAexp
  have hT : 0 < foreggerTarget (m + 1) := foreggerTarget_pos _
  have hGle : normalizedGap row col (removableSet row col univ)
      (liftFlow row col (removableSet row col univ) eR eC A) ≤ log (32 / 27) := by
    have h1 : foreggerTarget (m + 1) * Real.exp (normalizedGap row col
        (removableSet row col univ) (liftFlow row col (removableSet row col univ) eR eC A)) ≤
        foreggerTarget (m + 1) * (32 / 27) := by
      linarith
    have h2 := le_of_mul_le_mul_left h1 hT
    calc normalizedGap row col (removableSet row col univ)
          (liftFlow row col (removableSet row col univ) eR eC A)
        = log (Real.exp (normalizedGap row col (removableSet row col univ)
          (liftFlow row col (removableSet row col univ) eR eC A))) := (Real.log_exp _).symm
      _ ≤ log (32 / 27) := Real.log_le_log (Real.exp_pos _) h2
  obtain ⟨hU1, hE3, hx⟩ :=
    terminal_gap_eq hbal hU hFI hmin hμ hpos (hIH.mono (by omega)) hGle
  -- the core is one bundle of three occurrences, all long
  have hV1 : Fintype.card V = 1 := hbal ▸ hU1
  have hsubU : Subsingleton U := Fintype.card_le_one_iff_subsingleton.1 hU1.le
  have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hV1.le
  have hL : removableSet row col univ = univ :=
    removableSet_eq_univ_order_one hU1 (by omega)
  have hcardL : Fintype.card ↥(removableSet row col univ) = 3 := by
    rw [Fintype.card_coe, hL, Finset.card_univ, hE3]
  let eU : U ≃ Fin 1 := Fintype.equivFinOfCardEq hU1
  let eV : V ≃ Fin 1 := Fintype.equivFinOfCardEq hV1
  let ε : ↥(removableSet row col univ) ≃ Fin 3 := Fintype.equivFinOfCardEq hcardL
  let σ : Fin (m + 1) ≃ Fin 4 := (eR.trans (Equiv.sumCongr eU ε)).trans finSumFinEquiv
  let τ : Fin (m + 1) ≃ Fin 4 :=
    (eC.trans ((Equiv.sumCongr eV ε).trans (Equiv.sumComm _ _))).trans finSumFinEquiv
  have hσl : ∀ u, ((σ (eR.symm (Sum.inl u)) : Fin 4) : ℕ) = 0 := by
    intro u
    have hlt := (eU u).isLt
    have e : ((σ (eR.symm (Sum.inl u)) : Fin 4) : ℕ) = (eU u : ℕ) := by
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inl]
      rfl
    omega
  have hσr : ∀ ℓ, ((σ (eR.symm (Sum.inr ℓ)) : Fin 4) : ℕ) = (ε ℓ : ℕ) + 1 := by
    intro ℓ
    have e : ((σ (eR.symm (Sum.inr ℓ)) : Fin 4) : ℕ) = 1 + (ε ℓ : ℕ) := by
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inr]
      rfl
    omega
  have hτl : ∀ w, ((τ (eC.symm (Sum.inl w)) : Fin 4) : ℕ) = 3 := by
    intro w
    have hlt := (eV w).isLt
    have e : ((τ (eC.symm (Sum.inl w)) : Fin 4) : ℕ) = 3 + (eV w : ℕ) := by
      simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumComm_apply, Sum.swap_inl]
      rfl
    omega
  have hτr : ∀ ℓ, ((τ (eC.symm (Sum.inr ℓ)) : Fin 4) : ℕ) = (ε ℓ : ℕ) := by
    intro ℓ
    simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumComm_apply, Sum.swap_inr]
    rfl
  have hAeq := eq_expandedMatrix_liftFlow hAexp
  refine ⟨σ, τ, fun i j => ?_⟩
  have hval : A i j = expandedMatrix row col (removableSet row col univ) eR eC
      (liftFlow row col (removableSet row col univ) eR eC A) i j :=
    congrFun (congrFun hAeq i) j
  obtain ⟨a, rfl⟩ := eR.symm.surjective i
  obtain ⟨b, rfl⟩ := eC.symm.surjective j
  rw [hval, expandedMatrix_apply]
  rcases a with u | ℓ <;> rcases b with w | ℓ' <;> dsimp only
  · -- no direct occurrences
    have h0 : thetaT (σ (eR.symm (Sum.inl u))) (τ (eC.symm (Sum.inl w))) = 0 := by
      unfold thetaT
      rw [ite_eq_left (hσl u), ite_eq_left (hτl w)]
    rw [h0]
    exact Finset.sum_eq_zero fun d _ =>
      absurd ((Finset.ext_iff.1 hL d.1).2 (mem_univ d.1)) d.2
  · have h0 : thetaT (σ (eR.symm (Sum.inl u))) (τ (eC.symm (Sum.inr ℓ'))) = 1 / 3 := by
      have := (ε ℓ').isLt
      unfold thetaT
      rw [ite_eq_left (hσl u), ite_eq_right (by rw [hτr]; omega)]
    rw [h0, ite_eq_left (Subsingleton.elim _ _), hx]
  · have h0 : thetaT (σ (eR.symm (Sum.inr ℓ))) (τ (eC.symm (Sum.inl w))) = 1 / 3 := by
      unfold thetaT
      rw [ite_eq_right (by rw [hσr]; omega), ite_eq_left (hτl w)]
    rw [h0, ite_eq_left (Subsingleton.elim _ _), hx]
  · have hlt := (ε ℓ').isLt
    by_cases hℓ : ℓ = ℓ'
    · have h0 : thetaT (σ (eR.symm (Sum.inr ℓ))) (τ (eC.symm (Sum.inr ℓ'))) = 2 / 3 := by
        unfold thetaT
        rw [ite_eq_right (by rw [hσr]; omega), ite_eq_right (by rw [hτr]; omega),
          ite_eq_left (by rw [hσr, hτr, hℓ])]
      rw [h0, ite_eq_left hℓ, hx]
      norm_num
    · have h0 : thetaT (σ (eR.symm (Sum.inr ℓ))) (τ (eC.symm (Sum.inr ℓ'))) = 0 := by
        have hne : (ε ℓ' : ℕ) ≠ (ε ℓ : ℕ) := fun h =>
          hℓ (ε.injective (Fin.ext h)).symm
        unfold thetaT
        rw [ite_eq_right (by rw [hσr]; omega), ite_eq_right (by rw [hτr]; omega),
          ite_eq_right (by rw [hσr, hτr]; omega)]
      rw [h0, ite_eq_right hℓ]

/-- **The equality case, by induction on the order.**  A doubly stochastic matrix of order
`n` with nearly decomposable noncycle support and permanent `(32/27) · foreggerTarget n` is
the matrix `T` up to permutations of rows and columns. -/
theorem isThetaT_of_eq : ∀ n (A : Square n), DoublyStochastic A →
    NearlyDecomposable (support A) → ¬IsCycleSupport (support A) →
    permanent A = 32 / 27 * foreggerTarget n → IsThetaT A := by
  intro n
  induction n with
  | zero =>
    intro A _ _ hnc _
    exact absurd ⟨1, 1, 1, fun i => i.elim0, fun i => i.elim0⟩ hnc
  | succ m ih =>
    intro A hA hND hnc heq
    rcases Nat.lt_or_ge (m + 1) 3 with hlt | hge
    · have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · exact absurd hND (not_nearlyDecomposable_support_one hA)
      · exact absurd (isCycleSupport_of_nearlyDecomposable_two hND) hnc
    · have hAmin : FaceMinimizer (support A) A := by
        refine ⟨inFace_support hA, fun B hB => ?_⟩
        rw [heq]
        exact gapAt_all _ _ hND hnc B hB
      by_cases hT : Terminal (support A)
      · exact terminal_interior_eq hge _ hND hT hAmin.1 (fun i j h => h)
          (fun k _ => gapAt_all k) heq.le
      · exfalso
        have hIH : ∀ B : Square m, DoublyStochastic B → NearlyDecomposable (support B) →
            ¬IsCycleSupport (support B) → permanent B = 32 / 27 * foreggerTarget m →
            ∀ i j, B i j = 0 ∨ B i j = 1 / 3 ∨ B i j = 2 / 3 :=
          fun B hB hNDB hncB hBeq => (ih B hB hNDB hncB hBeq).thirds
        rcases (exists_nd_contraction_iff_not_terminal _).2 hT with
          ⟨r, s, c, hrs, hrc, hsc, hdeg, hNDc⟩ | ⟨r, c, d, hcd, hrc, hrd, hdeg, hNDc⟩
        · exact no_equality_contraction_column (by omega) hIH hND hnc hAmin heq hrs hrc hsc
            hdeg hNDc
        · exact no_equality_contraction_row (by omega) hIH hND hnc hAmin heq hcd hrc hrd
            hdeg hNDc

/-- **The equality case of the gap theorem.**  Let `n ≥ 2` and let `A` be a doubly
stochastic `n × n` matrix whose support is nearly decomposable and not a cycle support (not
both connected and 2-regular).  If `per A = (32/27) · 2^(1-n)`, then `A` is obtained by
permuting the rows and columns of the `4 × 4` matrix `T` (`thetaT`); in particular
`n = 4`. -/
theorem uniform_gap_unique {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hnc : ¬((supportGraph (support A)).Connected ∧
      (∀ i, rowDegreeOn (support A) i = 2) ∧ (∀ j, columnDegreeOn (support A) j = 2)))
    (heq : permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ))) :
    ∃ σ τ : Fin n ≃ Fin 4, ∀ i j, A i j = thetaT (σ i) (τ j) := by
  rw [← foreggerTarget_eq_zpow (by omega)] at heq
  exact isThetaT_of_eq n A hA hND
    (fun h => hnc ((isCycleSupport_iff_connected_two_regular hn).1 h)) heq

/-- The order in the equality case is four. -/
theorem uniform_gap_unique_order {n : ℕ} (hn : 2 ≤ n) {A : Square n}
    (hA : DoublyStochastic A) (hND : NearlyDecomposable (support A))
    (hnc : ¬((supportGraph (support A)).Connected ∧
      (∀ i, rowDegreeOn (support A) i = 2) ∧ (∀ j, columnDegreeOn (support A) j = 2)))
    (heq : permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ))) : n = 4 :=
  IsThetaT.order_eq (uniform_gap_unique hn hA hND hnc heq)

/-- A relabelling of a support that is not a cycle support is not a cycle support. -/
theorem not_isCycleSupport_relabelSupport {n : ℕ} (r c : Equiv.Perm (Fin n))
    {D : Fin n → Fin n → Prop} (h : ¬IsCycleSupport D) :
    ¬IsCycleSupport (relabelSupport r c D) := by
  rintro ⟨r', c', p, hp, hD⟩
  exact h ⟨r'.trans r, c'.trans c, p, hp, fun i j => hD i j⟩

/-- **The matrix `T` attains the bound.**  The matrix `T` is doubly stochastic, its support
is nearly decomposable and not a cycle support, and `per T = (32/27) · 2^(1-4) = 4/27`.
With `uniform_gap` and `uniform_gap_unique`: among the doubly stochastic matrices with
nearly decomposable noncycle support, of all orders `n ≥ 2`, the minimum of `2^(n-1) per`
is `32/27`, attained exactly at the row and column permutations of `T`. -/
theorem uniform_gap_thetaT :
    DoublyStochastic thetaT ∧ NearlyDecomposable (support thetaT) ∧
      ¬IsCycleSupport (support thetaT) ∧
      permanent thetaT = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - ((4 : ℕ) : ℤ)) := by
  obtain ⟨A, hA, hND, hnc, hper⟩ := uniform_gap_sharp
  have hper' : permanent A = 32 / 27 * foreggerTarget 4 := by
    rw [foreggerTarget_eq_zpow (by norm_num)]
    exact hper
  obtain ⟨σ, τ, hAT⟩ := isThetaT_of_eq 4 A hA hND hnc hper'
  have hT : thetaT = relabel σ.symm τ.symm A := by
    funext i j
    unfold relabel
    rw [hAT, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [hT]
  refine ⟨doublyStochastic_relabel _ _ hA, ?_, ?_, ?_⟩
  · rw [support_relabel]
    exact nearlyDecomposable_relabelSupport _ _ hND
  · rw [support_relabel]
    exact not_isCycleSupport_relabelSupport _ _ hnc
  · rw [permanent_relabel]
    exact hper

/-- The permanent of `T` is `4/27`. -/
theorem permanent_thetaT : permanent thetaT = 4 / 27 := by
  rw [uniform_gap_thetaT.2.2.2]
  norm_num

/-- **The equality case of the gap theorem, as an equivalence.**  Let `n ≥ 2` and let `A` be
a doubly stochastic `n × n` matrix whose support is nearly decomposable and not a cycle
support.  Then `per A = (32/27) · 2^(1-n)` if and only if `A` is obtained by permuting the
rows and columns of the `4 × 4` matrix `T`. -/
theorem uniform_gap_eq_iff {n : ℕ} (hn : 2 ≤ n) {A : Square n} (hA : DoublyStochastic A)
    (hND : NearlyDecomposable (support A))
    (hnc : ¬((supportGraph (support A)).Connected ∧
      (∀ i, rowDegreeOn (support A) i = 2) ∧ (∀ j, columnDegreeOn (support A) j = 2))) :
    permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ↔
      ∃ σ τ : Fin n ≃ Fin 4, ∀ i j, A i j = thetaT (σ i) (τ j) := by
  refine ⟨uniform_gap_unique hn hA hND hnc, ?_⟩
  rintro ⟨σ, τ, hAT⟩
  have h4 : n = 4 := by simpa using Fintype.card_congr σ
  subst h4
  have hrel : A = relabel σ τ thetaT := by
    funext i j
    exact hAT i j
  rw [hrel, permanent_relabel]
  exact uniform_gap_thetaT.2.2.2

/-- **The equality case, with the number of entries.**  Let `n ≥ 2` and let `A` be a doubly
stochastic `n × n` matrix with nearly decomposable support and more than `2n` nonzero
entries.  Then `per A = (32/27) · 2^(1-n)` if and only if `A` is obtained by permuting the
rows and columns of the `4 × 4` matrix `T`. -/
theorem uniform_gap_eq_iff_of_entries {n : ℕ} (hn : 2 ≤ n) {A : Square n}
    (hA : DoublyStochastic A) (hND : NearlyDecomposable (support A))
    (hcard : 2 * n < (Finset.univ.filter fun p : Fin n × Fin n => A p.1 p.2 ≠ 0).card) :
    permanent A = 32 / 27 * (2 : ℝ) ^ ((1 : ℤ) - (n : ℤ)) ↔
      ∃ σ τ : Fin n ≃ Fin 4, ∀ i j, A i j = thetaT (σ i) (τ j) := by
  refine uniform_gap_eq_iff hn hA hND fun h => ?_
  obtain ⟨i, hi⟩ := exists_three_le_rowDegreeOn_of_card hcard
  have h2 := h.2.1 i
  omega

end UniformGap
