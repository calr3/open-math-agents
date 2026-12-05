import OMAStatements.S_mo_273665

-- Problem: mo-273665 (right derived functors when every object is injective)
-- Upstream: formal-conjectures statements/mo-273665.lean:0 (declaration OMA.S_mo_273665.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- R^0 F ≅ F for left exact F, so N = M works in degree 0; in positive degree R^i F M vanishes because M is
-- injective, and F 0 is a zero object, so N = 0 works.

open CategoryTheory CategoryTheory.Limits ZeroObject in
theorem OMA.solution : type_of% @OMA.S_mo_273665.main := by
  intro A B _ _ _ _ _ _ F _ _ M i
  cases i with
  | zero => exact ⟨M, ⟨F.rightDerivedZeroIsoSelf.app M⟩⟩
  | succ n =>
    exact ⟨0, ⟨(F.isZero_rightDerived_obj_injective_succ n M).iso
      (F.map_isZero (isZero_zero A))⟩⟩
