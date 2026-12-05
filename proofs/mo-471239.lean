import OMAStatements.S_mo_471239

-- Problem: Compute the Euler class of tautological C-bundle over CP¹
-- Upstream: formal-conjectures statements/mo-471239.lean:0 (declaration OMA.S_mo_471239.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- Both partial derivatives come from the quotient rule; the curl is 2 / (1 + x^2 + y^2)^2. The second identity
-- uses 1 + (x/r)^2 + (y/r)^2 = (1 + r) / r for r = x^2 + y^2.

theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  have hD : ∀ a b : ℝ, 0 < 1 + a ^ 2 + b ^ 2 := fun a b => by positivity
  constructor
  · intro x y
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * x) x := by
      have := ((hasDerivAt_pow 2 x).const_add 1).add_const (y ^ 2)
      simpa using this
    have hd2 : HasDerivAt (fun t : ℝ => 1 + x ^ 2 + t ^ 2) (2 * y) y := by
      have := (hasDerivAt_pow 2 y).const_add (1 + x ^ 2)
      simpa using this
    have h1 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2 + y ^ 2))
        ((1 * (1 + x ^ 2 + y ^ 2) - x * (2 * x)) / (1 + x ^ 2 + y ^ 2) ^ 2) x :=
      (hasDerivAt_id' x).div hd1 (hD x y).ne'
    have h2 : HasDerivAt (fun t : ℝ => -t / (1 + x ^ 2 + t ^ 2))
        ((-1 * (1 + x ^ 2 + y ^ 2) - (-y) * (2 * y)) / (1 + x ^ 2 + y ^ 2) ^ 2) y :=
      (hasDerivAt_id' y).neg.div hd2 (hD x y).ne'
    rw [OMA.S_mo_471239.curl, h1.deriv, h2.deriv]
    have h0 := (hD x y).ne'
    have hpi := Real.pi_pos.ne'
    field_simp
    ring
  · intro x y h
    have h0 := h.ne'
    have h1 := (hD x y).ne'
    have hpi := Real.pi_pos.ne'
    have key : 1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2
        = (1 + x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by
      field_simp
      ring
    rw [key]
    field_simp
