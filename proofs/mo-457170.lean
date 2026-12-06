import OMAStatements.S_mo_457170

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_457170.main := by
  intro p _
  refine ⟨inferInstance, inferInstance, fun x y hxy => ?_⟩
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1' : (p : ℝ) ≠ 1 := ne_of_gt hp1
  have hpne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  set c : ℚ_[p] := (p : ℚ_[p]) * (y - x) ^ 2 with hc
  have hc0 : c ≠ 0 := mul_ne_zero hpne (pow_ne_zero 2 hyx)
  have hnc : ‖c‖ = (p : ℝ)⁻¹ * ‖y - x‖ ^ 2 := by
    rw [hc, norm_mul, norm_pow, Padic.norm_p]
  refine ⟨(X - C x) ^ 2, C c, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, C c⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc0, C_1]⟩
  · ext z
    simp only [OMA.S_mo_457170.rationalTrace, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ,
      iff_true]
    exact le_total _ _
  · rw [Set.disjoint_left]
    intro z h1 h2
    simp only [OMA.S_mo_457170.rationalTrace, Set.mem_setOf_eq, eval_pow, eval_sub, eval_X,
      eval_C] at h1 h2
    have heq : ‖(z - x) ^ 2‖ = ‖c‖ := le_antisymm h1 h2
    by_cases hz : z - x = 0
    · rw [hz, zero_pow two_ne_zero, norm_zero, hnc] at heq
      have : 0 < ‖y - x‖ := norm_pos_iff.mpr hyx
      have : (0:ℝ) < (p:ℝ)⁻¹ * ‖y - x‖ ^ 2 := by positivity
      linarith
    · rw [Padic.norm_eq_zpow_neg_valuation (pow_ne_zero 2 hz),
        Padic.norm_eq_zpow_neg_valuation hc0, zpow_right_inj₀ hp0 hp1'] at heq
      rw [Padic.valuation_pow, hc, Padic.valuation_mul hpne (pow_ne_zero 2 hyx),
        Padic.valuation_pow, Padic.valuation_p] at heq
      omega
  · simp only [OMA.S_mo_457170.rationalTrace, Set.mem_setOf_eq, eval_pow, eval_sub, eval_X,
      eval_C, sub_self]
    rw [zero_pow two_ne_zero, norm_zero]
    exact norm_nonneg _
  · simp only [OMA.S_mo_457170.rationalTrace, Set.mem_setOf_eq, eval_pow, eval_sub, eval_X,
      eval_C]
    rw [hnc, norm_pow]
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
    have : 0 ≤ ‖y - x‖ ^ 2 := by positivity
    nlinarith
