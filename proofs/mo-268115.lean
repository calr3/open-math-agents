import OMAStatements.S_mo_268115

-- Problem: mo-268115 (radial solutions of the Schrödinger equation)
-- Upstream: formal-conjectures statements/mo-268115.lean:0 (declaration OMA.S_mo_268115.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- Counterexample: n = 2, J u = (x ↦ u₀ x + u₁ (1 - x)) is injective, S = diag(0, 1) is positive
-- semidefinite, u = (1, 1) gives the constant function 1. At t = π, exp(iπS) u = (1, -1), giving
-- x ↦ 2x - 1, which takes the values 1 at x = 1 and -3 at x = -1.

open scoped ComplexOrder in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268115.main) := by
  intro h
  let J : (Fin 2 → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
    { toFun := fun u x => u 0 * (x : ℂ) + u 1 * (1 - (x : ℂ))
      map_add' := by
        intro u v
        funext x
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c u
        funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hJ : Function.Injective J := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_add, sub_zero, mul_one, sub_self, add_zero] at h0 h1
    funext i
    fin_cases i
    · exact h1
    · exact h0
  have hS : (Matrix.diagonal ![(0 : ℂ), 1]).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · exact le_refl 0
    · exact zero_le_one
  have hu : OMA.S_mo_268115.Radial (J (fun _ => 1)) := by
    intro x y _
    show (1 : ℂ) * (x : ℂ) + 1 * (1 - (x : ℂ)) = 1 * (y : ℂ) + 1 * (1 - (y : ℂ))
    ring
  have hrad := h 2 J hJ _ hS (fun _ => 1) hu Real.pi
  have hw : (NormedSpace.exp (((Real.pi : ℂ) * Complex.I) • Matrix.diagonal ![(0 : ℂ), 1])).mulVec
      (fun _ => 1) = ![1, -1] := by
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
    funext i
    rw [Matrix.mulVec_diagonal, Pi.coe_exp]
    fin_cases i
    · simp
    · have he : NormedSpace.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
        rw [← congr_fun Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
      simp [he]
  rw [hw] at hrad
  have := hrad 1 (-1) (by norm_num)
  simp only [J, LinearMap.coe_mk, AddHom.coe_mk] at this
  norm_num at this
