import OMAStatements.S_arxiv_2210_09284

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_09284.main := by
  intro ε hε
  set δ : ℝ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  refine ⟨Set.Ici 0 ∩ Int.fract ⁻¹' Set.Ici δ, ?_, ?_, ?_, ?_⟩
  · exact measurableSet_Ici.inter (measurable_fract measurableSet_Ici)
  · exact Set.inter_subset_left
  · intro b Δ hΔ h
    obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le Δ
      (show 0 < ⌈1 / δ⌉₊ + 1 by omega)
    set η : ℝ := (k : ℝ) * Δ - round ((k : ℝ) * Δ) with hηdef
    have hηlt : |η| < δ := by
      refine lt_of_le_of_lt hk ?_
      have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hδ] at h1
      rw [div_lt_iff₀ (by positivity)]
      push_cast
      nlinarith
    have hη0 : η ≠ 0 := by
      intro h0
      have h2 : (k : ℝ) * Δ = ((round ((k : ℝ) * Δ) : ℤ) : ℝ) := by linarith
      exact (hΔ.natCast_mul hk0.ne').ne_int _ h2
    have hwalk : ∃ m : ℕ, ∃ c : ℤ, (c : ℝ) ≤ b + m * η ∧ b + m * η < c + |η| := by
      rcases lt_or_gt_of_ne hη0 with hneg | hpos
      · have hq0 : 0 ≤ (b - ⌊b⌋) / (-η) :=
          div_nonneg (by linarith [Int.floor_le b]) (by linarith)
        have hq : (b - ⌊b⌋) / (-η) * (-η) = b - ⌊b⌋ := div_mul_cancel₀ _ (by linarith)
        refine ⟨⌊(b - ⌊b⌋) / (-η)⌋₊, ⌊b⌋, ?_, ?_⟩
        · have h1 := Nat.floor_le hq0
          nlinarith
        · have h1 := Nat.lt_floor_add_one ((b - ⌊b⌋) / (-η))
          rw [abs_of_neg hneg]
          nlinarith
      · have hq0 : 0 ≤ (⌈b⌉ - b) / η :=
          div_nonneg (by linarith [Int.le_ceil b]) hpos.le
        have hq : (⌈b⌉ - b) / η * η = ⌈b⌉ - b := div_mul_cancel₀ _ hpos.ne'
        refine ⟨⌈(⌈b⌉ - b) / η⌉₊, ⌈b⌉, ?_, ?_⟩
        · have h1 := Nat.le_ceil ((⌈b⌉ - b) / η)
          nlinarith
        · have h1 := Nat.ceil_lt_add_one hq0
          rw [abs_of_pos hpos]
          nlinarith
    obtain ⟨m, c, hc1, hc2⟩ := hwalk
    have hmem := h (m * k)
    have hfr : Int.fract (b + ((m * k : ℕ) : ℝ) * Δ) < δ := by
      have heq : b + ((m * k : ℕ) : ℝ) * Δ =
          (b + m * η) + ((m * round ((k : ℝ) * Δ) : ℤ) : ℝ) := by
        rw [hηdef]; push_cast; ring
      rw [heq, Int.fract_add_intCast]
      have hfl : c ≤ ⌊b + m * η⌋ := Int.le_floor.mpr hc1
      have hfl' : (c : ℝ) ≤ (⌊b + m * η⌋ : ℝ) := by exact_mod_cast hfl
      linarith [Int.floor_add_fract (b + m * η)]
    exact (not_le.mpr hfr) hmem.2
  · intro t ht
    have hsub : Set.Icc t (t + 1) \ (Set.Ici 0 ∩ Int.fract ⁻¹' Set.Ici δ) ⊆
        Set.Ico (⌊t⌋ : ℝ) (⌊t⌋ + δ) ∪ Set.Ico ((⌊t⌋ : ℝ) + 1) ((⌊t⌋ : ℝ) + 1 + δ) := by
      rintro x ⟨⟨hx1, hx2⟩, hxE⟩
      have hx0 : 0 ≤ x := le_trans ht hx1
      have hfr : Int.fract x < δ := by
        by_contra hcon
        exact hxE ⟨hx0, not_lt.mp hcon⟩
      have hfl1 : ⌊t⌋ ≤ ⌊x⌋ := Int.floor_mono hx1
      have hfl2 : ⌊x⌋ < ⌊t⌋ + 2 := by
        rw [Int.floor_lt]
        push_cast
        linarith [Int.lt_floor_add_one t]
      have hx := Int.floor_add_fract x
      have hfr0 := Int.fract_nonneg x
      rcases (show ⌊x⌋ = ⌊t⌋ ∨ ⌊x⌋ = ⌊t⌋ + 1 by omega) with h | h
      · left
        rw [h] at hx
        constructor <;> linarith
      · right
        rw [h] at hx
        push_cast at hx
        constructor <;> linarith
    have h1 := measure_le_inter_add_sdiff volume (Set.Icc t (t + 1))
      (Set.Ici 0 ∩ Int.fract ⁻¹' Set.Ici δ)
    have h2 : volume (Set.Icc t (t + 1) \ (Set.Ici 0 ∩ Int.fract ⁻¹' Set.Ici δ)) ≤
        ENNReal.ofReal ε := by
      calc _ ≤ volume (Set.Ico (⌊t⌋ : ℝ) (⌊t⌋ + δ) ∪
              Set.Ico ((⌊t⌋ : ℝ) + 1) ((⌊t⌋ : ℝ) + 1 + δ)) := measure_mono hsub
        _ ≤ volume (Set.Ico (⌊t⌋ : ℝ) (⌊t⌋ + δ)) +
              volume (Set.Ico ((⌊t⌋ : ℝ) + 1) ((⌊t⌋ : ℝ) + 1 + δ)) := measure_union_le _ _
        _ = ENNReal.ofReal ε := by
          rw [Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          rw [hδdef]; ring
    rw [Real.volume_Icc, show t + 1 - t = 1 by ring,
      Set.inter_comm (Set.Icc t (t + 1))] at h1
    rw [ENNReal.ofReal_sub _ hε.le, tsub_le_iff_right]
    exact h1.trans (by gcongr)
