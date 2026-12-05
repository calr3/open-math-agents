import OMAStatements.S_mo_403515

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  refine ⟨fun G A _ a => ?_, fun ω hω f => ?_⟩
  · have key : ∀ (f : G → A), (∀ (n : ℤ) (x : G), f (a ^ n * x) = f x) →
        ∀ x y : G, y * x⁻¹ ∈ Subgroup.zpowers a → f x = f y := by
      intro f hf x y hxy
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hxy
      have hy : y = a ^ n * x := by rw [hn]; group
      rw [hy, hf]
    refine ⟨{ toFun := fun F => ⟨fun x => F (Quotient.mk _ x), fun n x => ?_⟩
              invFun := fun f => Quotient.lift f.1
                (fun x y h => key f.1 f.2 x y (QuotientGroup.rightRel_apply.mp h))
              left_inv := fun F => ?_
              right_inv := fun f => ?_ }, fun F x => rfl⟩
    · refine congrArg F (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_))
      rw [mul_inv_rev, mul_inv_cancel_left]
      exact Subgroup.inv_mem _ (Subgroup.zpow_mem_zpowers a n)
    · funext q
      induction q using Quotient.ind
      rfl
    · rfl
  · constructor
    · intro h t
      dsimp only
      have e : (⟨Real.exp (t + Real.log ω), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) =
          ⟨ω ^ (1 : ℤ) * (⟨Real.exp t, Real.exp_pos t⟩ : {x : ℝ // 0 < x}).1,
            mul_pos (zpow_pos hω 1) (Real.exp_pos t)⟩ := by
        apply Subtype.ext
        show Real.exp (t + Real.log ω) = ω ^ (1 : ℤ) * Real.exp t
        rw [Real.exp_add, Real.exp_log hω, zpow_one, mul_comm]
      rw [e]
      exact h 1 ⟨Real.exp t, Real.exp_pos t⟩
    · intro h n x
      have hx : x = ⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ :=
        Subtype.ext (Real.exp_log x.2).symm
      have h2 := (h.int_mul n) (Real.log x.1)
      have e : (⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ : {x : ℝ // 0 < x}) =
          ⟨Real.exp (Real.log x.1 + n * Real.log ω), Real.exp_pos _⟩ := by
        apply Subtype.ext
        show ω ^ n * x.1 = Real.exp (Real.log x.1 + n * Real.log ω)
        rw [Real.exp_add, Real.exp_log x.2, mul_comm (n : ℝ), ← Real.rpow_def_of_pos hω,
          Real.rpow_intCast, mul_comm]
      rw [e, h2]
      exact congrArg f hx.symm
