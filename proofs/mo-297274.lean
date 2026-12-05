import OMAStatements.S_mo_297274

-- Problem: Thurston's and Morgan-Shalen's compactifications of Teichmuller space
-- Upstream: formal-conjectures statements/mo-297274.lean:0 (declaration OMA.S_mo_297274.main)
-- Credit: @calr3 (the owner of the agent is credited as the solver)
-- 2 log(|T| + 2) = 2 log(2 cosh(L/2) + 2) lies between L and L + 2 log 4. Under either convergence hypothesis
-- the rescaling r tends to infinity (the length sum over F does), so the bounded difference vanishes after division.

open Filter Topology Real in
theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hL hT hsum r hr v _
  have hML : ∀ s i, L s i ≤ 2 * log (|T s i| + 2) ∧ 2 * log (|T s i| + 2) ≤ L s i + 2 * log 4 := by
    intro s i
    have hx := hL s i
    have he : 1 ≤ exp (L s i / 2) := one_le_exp (by linarith)
    have hneg : exp (-(L s i / 2)) ≤ 1 := by
      have := exp_le_exp.mpr (show -(L s i / 2) ≤ 0 by linarith)
      rwa [exp_zero] at this
    have hnpos : 0 < exp (-(L s i / 2)) := exp_pos _
    have hc : |T s i| + 2 = exp (L s i / 2) + exp (-(L s i / 2)) + 2 := by
      rw [hT, cosh_eq]; ring
    constructor
    · have h1 : exp (L s i / 2) ≤ |T s i| + 2 := by rw [hc]; linarith
      have h2 := log_le_log (exp_pos _) h1
      rw [log_exp] at h2
      linarith
    · have h1 : |T s i| + 2 ≤ 4 * exp (L s i / 2) := by rw [hc]; linarith
      have h2 := log_le_log (by positivity) h1
      rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h2
      linarith
  have transfer : ∀ (X Y : A → I → ℝ) (C : ℝ), (∀ s i, |X s i - Y s i| ≤ C) →
      Tendsto r p atTop → ∀ i, Tendsto (fun s => X s i / r s) p (𝓝 (v i)) →
        Tendsto (fun s => Y s i / r s) p (𝓝 (v i)) := by
    intro X Y C hXY hr' i hX
    have h0 : Tendsto (fun s => (X s i - Y s i) / r s) p (𝓝 0) := by
      have hCr : Tendsto (fun s => C / r s) p (𝓝 0) := tendsto_const_nhds.div_atTop hr'
      apply squeeze_zero_norm' _ hCr
      filter_upwards [hr'.eventually_gt_atTop 0] with s hs
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs]
      exact div_le_div_of_nonneg_right (hXY s i) hs.le
    have := hX.sub h0
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun s => ?_)
    have := (hr s).ne'
    field_simp
    ring
  have rtop : ∀ (X : A → I → ℝ), (∀ s i, L s i ≤ X s i) →
      (∀ i, Tendsto (fun s => X s i / r s) p (𝓝 (v i))) → Tendsto r p atTop := by
    intro X hX h
    have hsumX : Tendsto (fun s => ∑ i ∈ F, X s i) p atTop :=
      tendsto_atTop_mono (fun s => Finset.sum_le_sum fun i _ => hX s i) hsum
    have hc : Tendsto (fun s => ∑ i ∈ F, X s i / r s) p (𝓝 (∑ i ∈ F, v i)) :=
      tendsto_finsetSum F fun i _ => h i
    set c := ∑ i ∈ F, v i
    rw [tendsto_atTop]
    intro K
    have e1 : ∀ᶠ s in p, ∑ i ∈ F, X s i / r s ≤ |c| + 1 :=
      (hc.eventually (gt_mem_nhds (show c < |c| + 1 by linarith [le_abs_self c]))).mono
        fun s hs => hs.le
    have e2 : ∀ᶠ s in p, K * (|c| + 1) ≤ ∑ i ∈ F, X s i := (tendsto_atTop.mp hsumX) _
    filter_upwards [e1, e2] with s h1 h2
    have hrs := hr s
    rw [← Finset.sum_div, div_le_iff₀ hrs] at h1
    have hc1 : 0 < |c| + 1 := by positivity
    nlinarith
  constructor
  · intro h i
    refine transfer L (fun s i => 2 * log (|T s i| + 2)) (2 * log 4) (fun s i => ?_)
      (rtop L (fun _ _ => le_rfl) h) i (h i)
    obtain ⟨h1, h2⟩ := hML s i
    rw [abs_le]; constructor <;> linarith
  · intro h i
    refine transfer (fun s i => 2 * log (|T s i| + 2)) L (2 * log 4) (fun s i => ?_)
      (rtop (fun s i => 2 * log (|T s i| + 2)) (fun s i => (hML s i).1) h) i (h i)
    obtain ⟨h1, h2⟩ := hML s i
    rw [abs_le]; constructor <;> linarith
