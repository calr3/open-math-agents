import OMAStatements.S_mo_342173

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  intro H
  have hac : Measure.dirac true ≪ (Measure.count : Measure Bool) := by
    intro s hs
    rw [Measure.count_eq_zero_iff] at hs
    subst hs
    simp
  obtain ⟨F, hF⟩ := H Bool Measure.count (Measure.dirac true) hac (fun _ _ => 1)
    (fun _ _ _ => 1) (fun _ => ⟨measurable_const, fun _ => zero_le_one⟩)
    (fun _ _ => ⟨measurable_const, fun _ => zero_le_one⟩)
  have hmem : ∀ (w : Bool → ℝ), MemLp w 2 (Measure.dirac true) := fun w =>
    ⟨Measurable.of_discrete.aestronglyMeasurable, eLpNorm_lt_top_of_finite⟩
  have hsum : ∀ w : Fin 2 → Bool → ℝ, w 0 true + w 1 true = 1 →
      ∀ᵐ x ∂(Measure.dirac true), w 0 x + w 1 x = 1 := by
    intro w hw
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr hw
  let w₁ : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 0
  let w₂ : Fin 2 → Bool → ℝ := fun i x => if i = 0 then (if x then 1 else 0) else 0
  have hw₁ : ∀ i, MemLp (w₁ i) 2 (Measure.dirac true) := fun i => hmem (w₁ i)
  have hw₂ : ∀ i, MemLp (w₂ i) 2 (Measure.dirac true) := fun i => hmem (w₂ i)
  have e1 := hF w₁ hw₁ (hsum w₁ (by simp [w₁]))
  have e2 := hF w₂ hw₂ (hsum w₂ (by simp [w₂]))
  have heq : (fun i => (hw₁ i).toLp (w₁ i)) = (fun i => (hw₂ i).toLp (w₂ i)) := by
    funext i
    rw [MemLp.toLp_eq_toLp_iff]
    show ∀ᶠ x in ae (Measure.dirac true), w₁ i x = w₂ i x
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (by simp [w₁, w₂])
  rw [heq] at e1
  have key := e1.symm.trans e2
  have hint : ∀ h : Bool × Bool → ℝ,
      ∫ z, h z ∂((Measure.count : Measure Bool).prod Measure.count) = ∑ a, ∑ b, h (a, b) := by
    intro h
    rw [integral_prod h Integrable.of_finite]
    simp only [integral_count]
  norm_num [OMA.S_mo_342173.value, hint, Fin.sum_univ_two, w₁, w₂] at key
