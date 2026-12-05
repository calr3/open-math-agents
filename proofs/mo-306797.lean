import OMAStatements.S_mo_306797

-- Problem: Divisibility of Fourier coefficients of holomorphic modular forms
-- Upstream: formal-conjectures statements/mo-306797.lean:0 (declaration OMA.S_mo_306797.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- Disproof: the statement allows weight k = 0. For N = 1 the constant modular form 1 of weight 0
-- is nonzero, its q-expansion is the power series 1, so its coefficients are 1, 0, 0, ... which are
-- integers, and every coefficient at a prime is 0, hence divisible by that prime.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  apply h 1 0 one_pos
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ⟨2, fun p hp _ => ?_⟩⟩
  · intro h1
    have := congrArg (fun f : ModularForm _ 0 => f UpperHalfPlane.I) h1
    simp at this
  · intro n
    rw [ModularForm.qExpansion_one]
    rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  · have : p ≠ 0 := by omega
    simp [this]
