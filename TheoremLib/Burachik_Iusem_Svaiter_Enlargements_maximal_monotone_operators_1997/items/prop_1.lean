import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1

open Filter Topology

/-- Proposition 1: the seven elementary properties of the epsilon-enlargement. -/
theorem enlargement_properties {n : ℕ}
    (T T₁ T₂ : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :
    (∀ {ε₁ ε₂ : ℝ} (h12 : ε₁ ≥ ε₂) (hε₂ : 0 ≤ ε₂), ∀ x,
      enlargement T ε₂ hε₂ x ⊆ enlargement T ε₁ (le_trans hε₂ h12) x) ∧
    (∀ {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂), ∀ x,
      operatorAdd (enlargement T₁ ε₁ hε₁) (enlargement T₂ ε₂ hε₂) x ⊆
        enlargement (operatorAdd T₁ T₂) (ε₁ + ε₂) (add_nonneg hε₁ hε₂) x) ∧
    (∀ (ε : ℝ) (hε : 0 ≤ ε), ∀ x, IsClosed (enlargement T ε hε x) ∧ Convex ℝ (enlargement T ε hε x)) ∧
    (∀ (ε : ℕ → ℝ) (x u : ℕ → EuclideanSpace ℝ (Fin n)) (εbar : ℝ)
      (xbar ubar : EuclideanSpace ℝ (Fin n)) (hεk : ∀ k, 0 ≤ ε k) (hεbar : 0 ≤ εbar),
      Tendsto ε atTop (𝓝 εbar) →
      Tendsto x atTop (𝓝 xbar) → Tendsto u atTop (𝓝 ubar) →
      (∀ k, u k ∈ enlargement T (ε k) (hεk k) (x k)) → ubar ∈ enlargement T εbar hεbar xbar) ∧
    (∀ (ε α : ℝ) (hε : 0 ≤ ε) (hα : 0 < α),
      operatorScale α (enlargement T ε hε) =
        enlargement (operatorScale α T) (α * ε) (mul_nonneg (le_of_lt hα) hε)) ∧
    (∀ (ε α : ℝ) (hε : 0 ≤ ε) (hα : α ∈ Set.Icc (0 : ℝ) 1), ∀ x,
      operatorAdd (operatorScale α (enlargement T₁ ε hε)) (operatorScale (1 - α) (enlargement T₂ ε hε)) x ⊆
        enlargement (operatorAdd (operatorScale α T₁) (operatorScale (1 - α) T₂)) ε hε x) ∧
    (∀ (E : Set ℝ) (hE : E ⊆ Set.Ici 0) (hEn : E.Nonempty), ∀ x,
      (⋂ ε : ℝ, ⋂ (hεε : ε ∈ E), enlargement T ε (hE hεε) x) =
        enlargement T (sInf E) (le_csInf hEn (fun e he => hE he)) x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε₁ ε₂ h12 hε₂ x u hu
    rw [enlargement] at hu ⊢
    refine ⟨le_trans hε₂ h12, ?_⟩
    intro y v hv
    linarith [hu.2 y v hv]
  · intro ε₁ ε₂ hε₁ hε₂ x u hu
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [enlargement] at hu₁ hu₂ ⊢
    refine ⟨add_nonneg hε₁ hε₂, ?_⟩
    intro y w hw
    rcases hw with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have h₁ := hu₁.2 y v₁ hv₁
    have h₂ := hu₂.2 y v₂ hv₂
    rw [add_sub_add_comm, inner_add_left]
    linarith
  · intro ε hε x
    constructor
    · have hclosed : IsClosed {u : EuclideanSpace ℝ (Fin n) |
          ∀ y v, v ∈ T y → -ε ≤ inner ℝ (u - v) (x - y)} := by
        rw [show {u : EuclideanSpace ℝ (Fin n) |
            ∀ y v, v ∈ T y → -ε ≤ inner ℝ (u - v) (x - y)} =
            ⋂ y, ⋂ v, ⋂ (_ : v ∈ T y),
              {u : EuclideanSpace ℝ (Fin n) | -ε ≤ inner ℝ (u - v) (x - y)} by
          ext u
          simp]
        refine isClosed_iInter fun y => isClosed_iInter fun v => isClosed_iInter fun hv => ?_
        exact isClosed_le continuous_const
          ((continuous_id.sub continuous_const).inner continuous_const)
      simpa [enlargement, hε] using hclosed
    · rintro u hu w hw a b ha hb hab
      rw [enlargement] at hu hw ⊢
      refine ⟨hε, ?_⟩
      intro y v hv
      have hu' := hu.2 y v hv
      have hw' := hw.2 y v hv
      have hrewrite :
          inner ℝ ((a • u + b • w) - v) (x - y) =
            a * inner ℝ (u - v) (x - y) + b * inner ℝ (w - v) (x - y) := by
        have hvec : a • u + b • w - v = a • (u - v) + b • (w - v) := by
          calc
            a • u + b • w - v = a • u + b • w - (a + b) • v := by rw [hab, one_smul]
            _ = a • (u - v) + b • (w - v) := by module
        rw [hvec, inner_add_left, inner_smul_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
      rw [hrewrite]
      nlinarith
  · intro ε x u εbar xbar ubar hεk hεbar hε hx hu hm
    rw [enlargement]
    refine ⟨hεbar, ?_⟩
    intro y v hv
    have hleft : Tendsto (fun k => - ε k) atTop (𝓝 (-εbar)) := hε.neg
    have hright : Tendsto (fun k => inner ℝ (u k - v) (x k - y)) atTop
        (𝓝 (inner ℝ (ubar - v) (xbar - y))) :=
      ((hu.sub tendsto_const_nhds).inner (hx.sub tendsto_const_nhds))
    have hdiff : Tendsto (fun k => -ε k - inner ℝ (u k - v) (x k - y)) atTop
        (𝓝 (-εbar - inner ℝ (ubar - v) (xbar - y))) := hleft.sub hright
    have hnonpos : -εbar - inner ℝ (ubar - v) (xbar - y) ≤ 0 :=
      le_of_tendsto hdiff (Filter.Eventually.of_forall fun k =>
        sub_nonpos.mpr ((hm k).2 y v hv))
    linarith
  · intro ε α hε hα
    ext x u
    constructor
    · rintro ⟨hα0, a, ha, rfl⟩
      rw [enlargement]
      refine ⟨mul_nonneg (le_of_lt hα) hε, ?_⟩
      intro y w hw
      rcases hw with ⟨_, v, hv, rfl⟩
      have ha' := ha.2 y v hv
      have hinner : inner ℝ (α • a - α • v) (x - y) =
          α * inner ℝ (a - v) (x - y) := by
        rw [← smul_sub, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial]
      rw [hinner]
      nlinarith
    · intro hu
      refine ⟨le_of_lt hα, α⁻¹ • u, ?_, ?_⟩
      · rw [enlargement]
        refine ⟨hε, ?_⟩
        intro y v hv
        have huv := hu.2 y (α • v) ⟨le_of_lt hα, v, hv, rfl⟩
        have hne : α ≠ 0 := ne_of_gt hα
        have hrewrite : u - α • v = α • (α⁻¹ • u - v) := by
          rw [smul_sub]
          simp [hne]
        rw [hrewrite, inner_smul_left] at huv
        simp only [starRingEnd_apply, star_trivial] at huv
        nlinarith [huv]
      · simp [hα.ne']
  · intro ε α hε hα x u hu
    rcases hu with ⟨p, hp, q, hq, rfl⟩
    rcases hp with ⟨hα0, a, ha, rfl⟩
    rcases hq with ⟨h1α0, b, hb, rfl⟩
    rw [enlargement]
    refine ⟨hε, ?_⟩
    intro y w hw
    rcases hw with ⟨r, hr, s, hs, rfl⟩
    rcases hr with ⟨_, v, hv, rfl⟩
    rcases hs with ⟨_, z, hz, rfl⟩
    have ha' := ha.2 y v hv
    have hb' := hb.2 y z hz
    have hvec : (α • a + (1 - α) • b) - (α • v + (1 - α) • z) =
        α • (a - v) + (1 - α) • (b - z) := by
      module
    rw [hvec, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    nlinarith [hα.1, hα.2]
  · intro E hE hEn x
    ext u
    constructor
    · intro hu
      rw [enlargement]
      refine ⟨le_csInf hEn (fun e he => hE he), ?_⟩
      intro y v hv
      have hbound : - inner ℝ (u - v) (x - y) ≤ sInf E := by
        apply le_csInf hEn
        intro e he
        have hue : u ∈ enlargement T e (hE he) x := Set.mem_iInter.1 (Set.mem_iInter.1 hu e) he
        linarith [hue.2 y v hv]
      linarith
    · intro hu
      apply Set.mem_iInter.2
      intro e
      apply Set.mem_iInter.2
      intro he
      rw [enlargement]
      refine ⟨hE he, ?_⟩
      intro y v hv
      have hbelow : BddBelow E := ⟨0, fun e he => hE he⟩
      have hinf : sInf E ≤ e := csInf_le hbelow he
      linarith [hu.2 y v hv]
