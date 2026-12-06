import OMAStatements.S_mo_344794

-- Problem: mo-344794 (Lipschitz approximation by maps constant on small balls, ultrametric case)
-- Upstream: formal-conjectures statements/mo-344794.lean:0 (declaration OMA.S_mo_344794.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- In an ultrametric space, dist < r is an equivalence relation. Let g x = f (rep x) for a chosen representative
-- of the class of x. Points in different classes are at distance ≥ r, and then dist (rep x) (rep y) ≤ dist x y.

theorem OMA.solution : type_of% @OMA.S_mo_344794.main := by
  intro X Y _ _ hult L f hf r hr
  let s : Setoid X := ⟨fun x y => dist x y < r, ⟨fun x => by simp [hr],
    fun h => by rwa [dist_comm], fun h1 h2 => lt_of_le_of_lt (hult _ _ _) (max_lt h1 h2)⟩⟩
  let rep : X → X := fun x => (Quotient.mk s x).out
  have hrep : ∀ x, dist (rep x) x < r := fun x => Quotient.mk_out (s := s) x
  have hrep_eq : ∀ x y, dist x y < r → rep x = rep y := fun x y h => by
    simp only [rep]
    congr 1
    exact Quotient.sound h
  refine ⟨fun x => f (rep x), ?_, fun x y h => by simp only [hrep_eq x y h], fun x => ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    by_cases hxy : dist x y < r
    · simp only [hrep_eq x y hxy, dist_self]
      positivity
    · have hxy' := not_lt.mp hxy
      have h1 := hrep x
      have h2 := hrep y
      rw [dist_comm] at h2
      calc dist (f (rep x)) (f (rep y)) ≤ L * dist (rep x) (rep y) := hf.dist_le_mul _ _
        _ ≤ L * dist x y := by
          gcongr
          calc dist (rep x) (rep y) ≤ max (dist (rep x) x) (dist x (rep y)) := hult _ _ _
            _ ≤ max (dist (rep x) x) (max (dist x y) (dist y (rep y))) :=
              max_le_max le_rfl (hult _ _ _)
            _ ≤ dist x y := max_le (by linarith) (max_le le_rfl (by linarith))
  · calc dist (f (rep x)) (f x) ≤ L * dist (rep x) x := hf.dist_le_mul _ _
      _ ≤ L * r := by gcongr; exact (hrep x).le
