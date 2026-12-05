import OMAStatements.S_mo_487358

-- Problem: Judgmental equations over an empty type
-- Upstream: formal-conjectures statements/mo-487358.lean:0 (declaration OMA.S_mo_487358.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- T is inhabited by inl (); over Empty the equation holds by reflexivity; at inl () the two sides are
-- false and true.

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨_, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  rcases s with u | x
  · simp [OMA.S_mo_487358.l, OMA.S_mo_487358.r] at hs
  · exact x.elim
