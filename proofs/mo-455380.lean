import OMAStatements.S_mo_455380

open Filter
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  refine ⟨fun x => ((expNegInvGlue x + expNegInvGlue (-x) : ℝ) : ℂ),
    fun x => ((expNegInvGlue x - expNegInvGlue (-x) : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp
      (expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp contDiff_neg))
  · exact Complex.ofRealCLM.contDiff.comp
      (expNegInvGlue.contDiff.sub (expNegInvGlue.contDiff.comp contDiff_neg))
  · simp [expNegInvGlue.zero]
  · simp [expNegInvGlue.zero]
  · funext x
    simp only [Function.comp]
    rcases le_total 0 x with hx | hx
    · have h0 : expNegInvGlue (-x) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
      refine Quotient.sound (Or.inl ?_)
      simp [h0]
    · have h0 : expNegInvGlue x = 0 := expNegInvGlue.zero_of_nonpos hx
      refine Quotient.sound (Or.inr ?_)
      simp [h0]
  · rintro (h | h)
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
      have hd : dist (-(ε / 2)) 0 < ε := by
        rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have hx := hball hd
      dsimp only at hx
      have h3 : expNegInvGlue (-(ε / 2)) + expNegInvGlue (-(-(ε / 2))) =
          expNegInvGlue (-(ε / 2)) - expNegInvGlue (-(-(ε / 2))) := by exact_mod_cast hx
      have h4 : 0 < expNegInvGlue (-(-(ε / 2))) := expNegInvGlue.pos_of_pos (by linarith)
      linarith
    · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
      have hd : dist (ε / 2) 0 < ε := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith
      have hx := hball hd
      dsimp only at hx
      have h3 : expNegInvGlue (ε / 2) + expNegInvGlue (-(ε / 2)) =
          -(expNegInvGlue (ε / 2) - expNegInvGlue (-(ε / 2))) := by exact_mod_cast hx
      have h4 : 0 < expNegInvGlue (ε / 2) := expNegInvGlue.pos_of_pos (by linarith)
      linarith
