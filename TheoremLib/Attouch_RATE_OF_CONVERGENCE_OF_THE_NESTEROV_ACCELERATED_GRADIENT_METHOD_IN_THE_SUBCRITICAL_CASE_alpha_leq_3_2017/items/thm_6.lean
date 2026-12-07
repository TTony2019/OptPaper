import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_1
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_2

/- The numerical part of the crossing argument in Theorem 3.2.  It is kept
   separate from the topological construction of successive crossings. -/
private theorem no_infinite_real_avd3_loops (a b : ℝ) (hab : a < b) (q : ℕ → ℝ)
    (hq_nonneg : ∀ n, 0 ≤ q n)
    (hdec : ∀ n, q (n + 1) ≤ q n - 4 * (b - a)) : False := by
  let δ : ℝ := 4 * (b - a)
  have hδ : 0 < δ := by
    dsimp [δ]
    nlinarith
  have hbound : ∀ n : ℕ, q n ≤ q 0 - (n : ℝ) * δ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := hdec n
      change q (n + 1) ≤ q n - δ at hd
      rw [Nat.cast_succ]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (q 0 / δ)
  have hnegative : q 0 - (n : ℝ) * δ < 0 := by
    have := (div_lt_iff₀ hδ).mp hn
    linarith
  exact (not_lt_of_ge (hq_nonneg n)) (lt_of_le_of_lt (hbound n) hnegative)

private theorem gradPhi_eq_zero_on_minimizer_real (Phi gradPhi : ℝ → ℝ) (phiMin : ℝ)
    (S : Set ℝ) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin) (hmin : ∀ y, phiMin ≤ Phi y)
    (hgrad : ∀ y : ℝ, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y) {z : ℝ}
    (hz : z ∈ S) : gradPhi z = 0 := by
  have hminimizer : Phi z = phiMin := (hS z).mp hz
  have hlocal : IsLocalMin Phi z := by
    apply Filter.Eventually.of_forall
    intro y
    rw [hminimizer]
    exact hmin y
  have hderiv : innerSL ℝ (gradPhi z) = 0 := by
    rw [← (hgrad z).fderiv]
    exact hlocal.fderiv_eq_zero
  have hself := congrArg (fun L : ℝ →L[ℝ] ℝ => L (gradPhi z)) hderiv
  have hnorm : ‖gradPhi z‖ = 0 := by
    apply (sq_eq_zero_iff).mp
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq,
      ContinuousLinearMap.zero_apply] using hself
  exact norm_eq_zero.mp hnorm

private theorem converges_of_distance_to_singleton (u : ℝ → ℝ) (S : Set ℝ) (z : ℝ)
    (hS : S = {z})
    (hdist : Filter.Tendsto (fun t => Metric.infDist (u t) S) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds z) := by
  have hdist' : Filter.Tendsto (fun t => dist (u t) z) Filter.atTop (nhds 0) := by
    simpa [hS, Metric.infDist_singleton] using hdist
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hnear : ∀ᶠ t : ℝ in Filter.atTop, dist (u t) z < ε :=
    hdist'.eventually (eventually_lt_nhds hε)
  rcases Filter.eventually_atTop.1 hnear with ⟨T, hT⟩
  exact ⟨T, hT⟩

/-- A nonempty closed convex subset of the line is one of the five familiar
closed interval shapes.  The singleton case is kept separate because it is
needed by the convergence proof before the crossing argument starts. -/
private theorem closed_convex_real_set_shape {S : Set ℝ} (hclosed : IsClosed S)
    (hconvex : Convex ℝ S) (hne : S.Nonempty) :
    S = Set.univ ∨ (∃ z, S = ({z} : Set ℝ)) ∨ (∃ a, S = Set.Ici a) ∨
      (∃ b, S = Set.Iic b) ∨ (∃ a b, a < b ∧ S = Set.Icc a b) := by
  have hord : S.OrdConnected := hconvex.ordConnected
  by_cases hbelow : BddBelow S
  · by_cases habove : BddAbove S
    · let a := sInf S
      let b := sSup S
      have ha : a ∈ S := by exact hclosed.csInf_mem hne hbelow
      have hb : b ∈ S := by exact hclosed.csSup_mem hne habove
      have hset : S = Set.Icc a b := by
        apply Set.Subset.antisymm
        · intro y hy
          exact ⟨csInf_le hbelow hy, le_csSup habove hy⟩
        · exact hord.out ha hb
      rcases lt_or_eq_of_le (le_csSup habove ha) with hab | hab
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, hset⟩)))
      · exact Or.inr (Or.inl ⟨a, by
          have hab' : a = b := by simpa [b] using hab
          rw [hset, hab']
          simp⟩)
    · let a := sInf S
      have ha : a ∈ S := by exact hclosed.csInf_mem hne hbelow
      have hlarge : ∀ y : ℝ, ∃ z ∈ S, y < z := not_bddAbove_iff.mp habove
      refine Or.inr (Or.inr (Or.inl ⟨a, ?_⟩))
      apply Set.Subset.antisymm
      · intro y hy
        exact csInf_le hbelow hy
      · intro y hy
        rcases hlarge y with ⟨z, hz, hyz⟩
        exact hord.out ha hz ⟨hy, hyz.le⟩
  · by_cases habove : BddAbove S
    · let b := sSup S
      have hb : b ∈ S := by exact hclosed.csSup_mem hne habove
      have hsmall : ∀ y : ℝ, ∃ z ∈ S, z < y := not_bddBelow_iff.mp hbelow
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, ?_⟩)))
      apply Set.Subset.antisymm
      · intro y hy
        exact le_csSup habove hy
      · intro y hy
        rcases hsmall y with ⟨z, hz, hzy⟩
        exact hord.out hz hb ⟨hzy.le, hy⟩
    · have hsmall : ∀ y : ℝ, ∃ z ∈ S, z < y := not_bddBelow_iff.mp hbelow
      have hlarge : ∀ y : ℝ, ∃ z ∈ S, y < z := not_bddAbove_iff.mp habove
      left
      apply Set.eq_univ_of_forall
      intro y
      rcases hsmall y with ⟨u, hu, huy⟩
      rcases hlarge y with ⟨v, hv, hyv⟩
      exact hord.out hu hv ⟨huy.le, hyv.le⟩

private theorem late_outside_of_not_eventually_mem {u : ℝ → ℝ} {S : Set ℝ}
    (h : ¬ ∃ T, ∀ t, T ≤ t → u t ∈ S) :
    ∀ R, ∃ t, R ≤ t ∧ u t ∉ S := by
  intro R
  by_contra hR
  push_neg at hR
  exact h ⟨R, fun t ht => hR t ht⟩

/-- A point whose distance from a closed right ray is small cannot lie far to
the left of its endpoint.  Keeping this as an inequality avoids committing to
an exact formula for `infDist`. -/
private theorem lower_lt_of_infDist_Ici_lt {y c ε : ℝ} (hε : 0 < ε)
    (h : Metric.infDist y (Set.Ici c) < ε) : c - ε < y := by
  by_cases hy : c ≤ y
  · linarith
  · have hyc : y < c := lt_of_not_ge hy
    have hbound : c - y ≤ Metric.infDist y (Set.Ici c) := by
      rw [Metric.le_infDist]
      · intro z hz
        change c ≤ z at hz
        rw [Real.dist_eq, abs_of_nonpos]
        · linarith [hz]
        · linarith [hz]
      · exact ⟨c, show c ∈ Set.Ici c by simp⟩
    have h' : c - y < ε := lt_of_le_of_lt hbound h
    linarith

/-- The reflected endpoint estimate for a closed left ray. -/
private theorem lt_upper_of_infDist_Iic_lt {y c ε : ℝ} (hε : 0 < ε)
    (h : Metric.infDist y (Set.Iic c) < ε) : y < c + ε := by
  by_cases hy : y ≤ c
  · linarith
  · have hcy : c < y := lt_of_not_ge hy
    have hbound : y - c ≤ Metric.infDist y (Set.Iic c) := by
      rw [Metric.le_infDist]
      · intro z hz
        change z ≤ c at hz
        rw [Real.dist_eq, abs_of_nonneg]
        · linarith [hz]
        · linarith [hz]
      · exact ⟨c, show c ∈ Set.Iic c by simp⟩
    have h' : y - c < ε := lt_of_le_of_lt hbound h
    linarith

private theorem lower_lt_of_infDist_Icc_lt {y c d ε : ℝ} (hcd : c ≤ d) (hε : 0 < ε)
    (h : Metric.infDist y (Set.Icc c d) < ε) : c - ε < y := by
  by_cases hy : c ≤ y
  · linarith
  · have hyc : y < c := lt_of_not_ge hy
    have hbound : c - y ≤ Metric.infDist y (Set.Icc c d) := by
      rw [Metric.le_infDist]
      · intro z hz
        rw [Real.dist_eq, abs_of_nonpos]
        · linarith [hz.1]
        · linarith [hz.1]
      · exact ⟨c, le_rfl, hcd⟩
    have h' : c - y < ε := lt_of_le_of_lt hbound h
    linarith

private theorem lt_upper_of_infDist_Icc_lt {y c d ε : ℝ} (hcd : c ≤ d) (hε : 0 < ε)
    (h : Metric.infDist y (Set.Icc c d) < ε) : y < d + ε := by
  by_cases hy : y ≤ d
  · linarith
  · have hdy : d < y := lt_of_not_ge hy
    have hbound : y - d ≤ Metric.infDist y (Set.Icc c d) := by
      rw [Metric.le_infDist]
      · intro z hz
        rw [Real.dist_eq, abs_of_nonneg]
        · linarith [hz.2]
        · linarith [hz.2]
      · exact ⟨d, hcd, le_rfl⟩
    have h' : y - d < ε := lt_of_le_of_lt hbound h
    linarith

/-- A trajectory approaching a right ray either converges to its endpoint, or
has a fixed positive excursion to the right while also visiting its exterior
arbitrarily late. -/
private theorem endpoint_or_two_sided_excursions_Ici (u : ℝ → ℝ) (c : ℝ)
    (hdist : Filter.Tendsto (fun t => Metric.infDist (u t) (Set.Ici c))
      Filter.atTop (nhds 0))
    (hout : ∀ R, ∃ t, R ≤ t ∧ u t ∉ Set.Ici c) :
    Filter.Tendsto u Filter.atTop (nhds c) ∨
      ∃ a b, a < b ∧ a ∈ Set.Ici c ∧ b ∈ Set.Ici c ∧
        (∀ R, ∃ L, R ≤ L ∧ u L < a) ∧
        (∀ R, ∃ U, R ≤ U ∧ b < u U) := by
  by_cases hgap : ∃ η, 0 < η ∧ ∀ R, ∃ t, R ≤ t ∧ c + η < u t
  · rcases hgap with ⟨η, hη, hright⟩
    right
    refine ⟨c, c + η / 2, by linarith, by simp, by simp; linarith, ?_, ?_⟩
    · intro R
      rcases hout R with ⟨L, hL, hLout⟩
      exact ⟨L, hL, lt_of_not_ge (by simpa using hLout)⟩
    · intro R
      rcases hright R with ⟨U, hU, hUgap⟩
      exact ⟨U, hU, by linarith⟩
  · left
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have hlower' := (Metric.tendsto_atTop.mp hdist) (ε / 2) hhalf
    rcases hlower' with ⟨Tlower, hTlower⟩
    have hupper : ∃ Tupper, ∀ t, Tupper ≤ t → u t ≤ c + ε / 2 := by
      by_contra hupper
      push_neg at hupper
      apply hgap
      exact ⟨ε / 2, hhalf, hupper⟩
    rcases hupper with ⟨Tupper, hTupper⟩
    refine ⟨max Tlower Tupper, ?_⟩
    intro t ht
    have hdistt' := hTlower t (le_trans (le_max_left _ _) ht)
    have hdistt : Metric.infDist (u t) (Set.Ici c) < ε / 2 := by
      rw [← abs_of_nonneg Metric.infDist_nonneg]
      simpa [Real.dist_eq] using hdistt'
    have hlower : c - ε / 2 < u t :=
      lower_lt_of_infDist_Ici_lt hhalf hdistt
    have hupp : u t ≤ c + ε / 2 := hTupper t (le_trans (le_max_right _ _) ht)
    rw [Real.dist_eq]
    apply (abs_lt).mpr
    constructor <;> linarith

/-- The reflected version of the right-ray alternative. -/
private theorem endpoint_or_two_sided_excursions_Iic (u : ℝ → ℝ) (c : ℝ)
    (hdist : Filter.Tendsto (fun t => Metric.infDist (u t) (Set.Iic c))
      Filter.atTop (nhds 0))
    (hout : ∀ R, ∃ t, R ≤ t ∧ u t ∉ Set.Iic c) :
    Filter.Tendsto u Filter.atTop (nhds c) ∨
      ∃ a b, a < b ∧ a ∈ Set.Iic c ∧ b ∈ Set.Iic c ∧
        (∀ R, ∃ L, R ≤ L ∧ u L < a) ∧
        (∀ R, ∃ U, R ≤ U ∧ b < u U) := by
  by_cases hgap : ∃ η, 0 < η ∧ ∀ R, ∃ t, R ≤ t ∧ u t < c - η
  · rcases hgap with ⟨η, hη, hleft⟩
    right
    refine ⟨c - η / 2, c, by linarith, by simp; linarith, by simp, ?_, ?_⟩
    · intro R
      rcases hleft R with ⟨L, hL, hLgap⟩
      exact ⟨L, hL, by linarith⟩
    · intro R
      rcases hout R with ⟨U, hU, hUout⟩
      exact ⟨U, hU, lt_of_not_ge (by simpa using hUout)⟩
  · left
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hhalf : 0 < ε / 2 := by linarith
    have hupper' := (Metric.tendsto_atTop.mp hdist) (ε / 2) hhalf
    rcases hupper' with ⟨Tupper, hTupper⟩
    have hlower : ∃ Tlower, ∀ t, Tlower ≤ t → c - ε / 2 ≤ u t := by
      by_contra hlower
      push_neg at hlower
      apply hgap
      exact ⟨ε / 2, hhalf, hlower⟩
    rcases hlower with ⟨Tlower, hTlower⟩
    refine ⟨max Tlower Tupper, ?_⟩
    intro t ht
    have hdistt' := hTupper t (le_trans (le_max_right _ _) ht)
    have hdistt : Metric.infDist (u t) (Set.Iic c) < ε / 2 := by
      rw [← abs_of_nonneg Metric.infDist_nonneg]
      simpa [Real.dist_eq] using hdistt'
    have hupp : u t < c + ε / 2 :=
      lt_upper_of_infDist_Iic_lt hhalf hdistt
    have hlow : c - ε / 2 ≤ u t := hTlower t (le_trans (le_max_left _ _) ht)
    rw [Real.dist_eq]
    apply (abs_lt).mpr
    constructor <;> linarith

private theorem endpoint_or_two_sided_excursions_Icc (u : ℝ → ℝ) (c d : ℝ) (hcd : c < d)
    (hdist : Filter.Tendsto (fun t => Metric.infDist (u t) (Set.Icc c d))
      Filter.atTop (nhds 0))
    (hout : ∀ R, ∃ t, R ≤ t ∧ u t ∉ Set.Icc c d) :
    (Filter.Tendsto u Filter.atTop (nhds c) ∨ Filter.Tendsto u Filter.atTop (nhds d)) ∨
      ∃ a b, a < b ∧ a ∈ Set.Icc c d ∧ b ∈ Set.Icc c d ∧
        (∀ R, ∃ L, R ≤ L ∧ u L < a) ∧ (∀ R, ∃ U, R ≤ U ∧ b < u U) := by
  have hexterior : ∀ {t}, u t ∉ Set.Icc c d → u t < c ∨ d < u t := by
    intro t ht
    rcases lt_or_ge (u t) c with h | h
    · exact Or.inl h
    · right
      exact lt_of_not_ge (by intro hdu; exact ht ⟨h, hdu⟩)
  let hleft : Prop := ∀ R, ∃ t, R ≤ t ∧ u t < c
  let hright : Prop := ∀ R, ∃ t, R ≤ t ∧ d < u t
  by_cases hl : hleft
  · by_cases hr : hright
    · right
      exact ⟨c, d, hcd, ⟨le_rfl, hcd.le⟩, ⟨hcd.le, le_rfl⟩, hl, hr⟩
    · have hr' : ∃ T, ∀ t, T ≤ t → u t ≤ d := by
        by_contra h
        push_neg at h
        apply hr
        intro R
        rcases h R with ⟨t, ht, htd⟩
        exact ⟨t, ht, htd⟩
      rcases hr' with ⟨T, hT⟩
      by_cases hgap : ∃ η, 0 < η ∧ ∀ R, ∃ t, R ≤ t ∧ c + η < u t
      · rcases hgap with ⟨η, hη, hg⟩
        right
        let b := min d (c + η / 2)
        refine ⟨c, b, ?_, ⟨le_rfl, hcd.le⟩, ?_, ?_, ?_⟩
        · dsimp [b]
          have : c < c + η / 2 := by linarith
          exact lt_min hcd this
        · dsimp [b]
          exact ⟨(lt_min hcd (by linarith)).le, min_le_left _ _⟩
        · intro R
          rcases hl R with ⟨L, hL, hLval⟩
          exact ⟨L, hL, hLval⟩
        · intro R
          rcases hg R with ⟨U, hU, hUval⟩
          refine ⟨U, hU, ?_⟩
          dsimp [b]
          have hb : min d (c + η / 2) ≤ c + η / 2 := min_le_right _ _
          linarith
      · left
        left
        apply Metric.tendsto_atTop.mpr
        intro ε hε
        have hhalf : 0 < ε / 2 := by linarith
        have hdist' := (Metric.tendsto_atTop.mp hdist) (ε / 2) hhalf
        rcases hdist' with ⟨Td, hTd⟩
        have hupper : ∃ Tu, ∀ t, Tu ≤ t → u t ≤ c + ε / 2 := by
          by_contra h
          push_neg at h
          apply hgap
          exact ⟨ε / 2, hhalf, h⟩
        rcases hupper with ⟨Tu, hTu⟩
        refine ⟨max Td Tu, ?_⟩
        intro t ht
        have hdt := hTd t (le_trans (le_max_left _ _) ht)
        have hdt' : Metric.infDist (u t) (Set.Icc c d) < ε / 2 := by
          rw [← abs_of_nonneg Metric.infDist_nonneg]
          simpa [Real.dist_eq] using hdt
        have hlow := lower_lt_of_infDist_Icc_lt hcd.le hhalf hdt'
        have hupp := hTu t (le_trans (le_max_right _ _) ht)
        rw [Real.dist_eq]
        exact abs_lt.mpr (by constructor <;> linarith)
  · have hl' : ∃ T, ∀ t, T ≤ t → c ≤ u t := by
      by_contra h
      push_neg at h
      apply hl
      intro R
      rcases h R with ⟨t, ht, htc⟩
      exact ⟨t, ht, htc⟩
    rcases hl' with ⟨T, hT⟩
    have hr : hright := by
      intro R
      rcases hout (max R T) with ⟨t, ht, htout⟩
      rcases hexterior htout with htc | htd
      · exact False.elim ((not_lt_of_ge (hT t (le_trans (le_max_right _ _) ht))) htc)
      · exact ⟨t, le_trans (le_max_left _ _) ht, htd⟩
    by_cases hgap : ∃ η, 0 < η ∧ ∀ R, ∃ t, R ≤ t ∧ u t < d - η
    · rcases hgap with ⟨η, hη, hg⟩
      right
      let a := max c (d - η / 2)
      refine ⟨a, d, ?_, ?_, ⟨hcd.le, le_rfl⟩, ?_, ?_⟩
      · dsimp [a]
        have : d - η / 2 < d := by linarith
        exact max_lt hcd this
      · dsimp [a]
        exact ⟨le_max_left _ _, le_trans (max_le hcd.le (by linarith)) le_rfl⟩
      · intro R
        rcases hg R with ⟨L, hL, hLval⟩
        refine ⟨L, hL, ?_⟩
        dsimp [a]
        have ha : d - η / 2 ≤ max c (d - η / 2) := le_max_right _ _
        linarith
      · exact hr
    · left
      right
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      have hhalf : 0 < ε / 2 := by linarith
      have hdist' := (Metric.tendsto_atTop.mp hdist) (ε / 2) hhalf
      rcases hdist' with ⟨Td, hTd⟩
      have hlower : ∃ Tl, ∀ t, Tl ≤ t → d - ε / 2 ≤ u t := by
        by_contra h
        push_neg at h
        apply hgap
        exact ⟨ε / 2, hhalf, h⟩
      rcases hlower with ⟨Tl, hTl⟩
      refine ⟨max Td Tl, ?_⟩
      intro t ht
      have hdt := hTd t (le_trans (le_max_left _ _) ht)
      have hdt' : Metric.infDist (u t) (Set.Icc c d) < ε / 2 := by
        rw [← abs_of_nonneg Metric.infDist_nonneg]
        simpa [Real.dist_eq] using hdt
      have hupp := lt_upper_of_infDist_Icc_lt hcd.le hhalf hdt'
      have hlow := hTl t (le_trans (le_max_right _ _) ht)
      rw [Real.dist_eq]
      exact abs_lt.mpr (by constructor <;> linarith)

/-- The minimizer set of a differentiable convex real function is closed and
convex.  Keeping this elementary fact local makes the geometric part of the
one-dimensional argument independent of the particular trajectory. -/
private theorem minimizer_set_closed_convex_real (Phi gradPhi : ℝ → ℝ) (phiMin : ℝ)
    (S : Set ℝ) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hgrad : ∀ y : ℝ, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y : ℝ, phiMin ≤ Phi y) : IsClosed S ∧ Convex ℝ S := by
  have hPhi_cont : Continuous Phi :=
    continuous_iff_continuousAt.2 fun y => (hgrad y).continuousAt
  have hSset : S = Phi ⁻¹' ({phiMin} : Set ℝ) := by
    ext y
    simpa using hS y
  constructor
  · rw [hSset]
    exact isClosed_singleton.preimage hPhi_cont
  · intro u hu v hv a b ha hb hab
    apply (hS _).mpr
    have hupper := hconvex.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    rw [(hS u).mp hu, (hS v).mp hv] at hupper
    have hupper' : Phi (a * u + b * v) ≤ a * phiMin + b * phiMin := by
      simpa only [smul_eq_mul] using hupper
    have hlower : phiMin ≤ Phi (a * u + b * v) := by
      simpa only [smul_eq_mul] using hmin (a • u + b • v)
    have hcomb : a * phiMin + b * phiMin = phiMin := by
      calc
        a * phiMin + b * phiMin = (a + b) * phiMin := by ring
        _ = phiMin := by rw [hab, one_mul]
    apply le_antisymm
    · change Phi (a * u + b * v) ≤ phiMin
      linarith
    · change phiMin ≤ Phi (a * u + b * v)
      exact hlower

/-- On a portion of the trajectory lying in the minimizer set, the AVD
equation is free and integration gives the weighted-velocity identity used in
the crossing argument. -/
private theorem inside_crossing_weighted_velocity (Phi gradPhi : ℝ → ℝ) (phiMin t0 : ℝ)
    (S : Set ℝ) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin) (hmin : ∀ y, phiMin ≤ Phi y)
    (hgrad : ∀ y : ℝ, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (x : ClassicalAVDSolution ℝ Phi gradPhi 3 t0) (a b s t : ℝ) (hs : t0 ≤ s) (hst : s ≤ t)
    (hxs : x.x s = a) (hxt : x.x t = b)
    (hseg : ∀ r ∈ Set.Icc s t, x.x r ∈ S) :
    t * x.velocity t - s * x.velocity s = -2 * (b - a) := by
  have hfree : ∀ r ∈ Set.Icc s t,
      r * x.acceleration r + 3 * x.velocity r = 0 := by
    intro r hr
    have hzero := gradPhi_eq_zero_on_minimizer_real Phi gradPhi phiMin S hS hmin hgrad
      (hseg r hr)
    have heq := x.equation r (le_trans hs hr.1)
    rw [hzero] at heq
    have hrpos : r ≠ 0 := ne_of_gt (lt_of_lt_of_le x.t0_pos (le_trans hs hr.1))
    have heq' : x.acceleration r + (3 / r) * x.velocity r = 0 := by
      simpa [smul_eq_mul] using heq
    field_simp [hrpos] at heq'
    linarith
  have hwderiv : ∀ r ∈ Set.Ioo s t,
      HasDerivAt (fun q => q * x.velocity q) (-2 * x.velocity r) r := by
    intro r hr
    have hv := (x.acceleration_is_deriv r (hs.trans hr.1.le)).hasDerivAt
      (Ici_mem_nhds (hs.trans_lt hr.1))
    have hw := (hasDerivAt_id (𝕜 := ℝ) r).mul hv
    have hfree' := hfree r ⟨hr.1.le, hr.2.le⟩
    have hw' : HasDerivAt (fun q => q * x.velocity q)
        (x.velocity r + r * x.acceleration r) r := by
      simpa only [id_eq, one_mul] using hw
    convert hw' using 1 <;> linarith
  have hsubset : Set.Icc s t ⊆ Set.Ici t0 := fun _ hr => hs.trans hr.1
  have hvcont : ContinuousOn x.velocity (Set.Icc s t) := by
    intro r hr
    exact (x.acceleration_is_deriv r (hsubset hr)).continuousWithinAt.mono hsubset
  have hxcont : ContinuousOn x.x (Set.Icc s t) :=
    x.twice_continuously_differentiable.continuousOn.mono hsubset
  have hvint : IntervalIntegrable x.velocity MeasureTheory.volume s t := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hst] using hvcont
  have hwdiff : IntervalIntegrable (fun r => -2 * x.velocity r)
      MeasureTheory.volume s t := hvint.const_mul (-2)
  have hW : (∫ r in s..t, -2 * x.velocity r) =
      t * x.velocity t - s * x.velocity s := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
      (continuousOn_id.mul hvcont) hwderiv hwdiff
  have hX : (∫ r in s..t, x.velocity r) = x.x t - x.x s := by
    have hxderiv : ∀ r ∈ Set.Ioo s t, HasDerivAt x.x (x.velocity r) r := by
      intro r hr
      exact (x.velocity_is_deriv r (hs.trans hr.1.le)).hasDerivAt
        (Ici_mem_nhds (hs.trans_lt hr.1))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hxcont hxderiv hvint
  rw [intervalIntegral.integral_const_mul, hX] at hW
  rw [hxt, hxs] at hW
  linarith

/-- A convex subset of the real line contains every interval between two of
its points.  This is the precise set-theoretic bridge from a crossing segment
to the hypothesis of `inside_crossing_weighted_velocity`. -/
private theorem real_interval_subset_of_convex {S : Set ℝ} (hSconvex : Convex ℝ S)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) : Set.Icc a b ⊆ S :=
  hSconvex.ordConnected.out ha hb

/-- The first crossing of a level on a compact time interval.  Besides the
existence supplied by the intermediate value theorem, the extremal choice is
what records that the path has not already crossed above the level. -/
private theorem first_level_hit_le (u : ℝ → ℝ) (hu : Continuous u) {L U c : ℝ}
    (hLU : L ≤ U) (hL : u L ≤ c) (hU : c ≤ u U) :
    ∃ t, t ∈ Set.Icc L U ∧ u t = c ∧ ∀ r ∈ Set.Icc L t, u r ≤ c := by
  have hhit : c ∈ Set.Icc (u L) (u U) := ⟨hL, hU⟩
  rcases (intermediate_value_Icc hLU hu.continuousOn) hhit with ⟨w, hw, huw⟩
  let K : Set ℝ := Set.Icc L U ∩ u ⁻¹' ({c} : Set ℝ)
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
  have hKnonempty : K.Nonempty := by
    refine ⟨w, hw, ?_⟩
    simpa using huw
  rcases hKcompact.exists_isMinOn hKnonempty continuousOn_id with ⟨t, htK, htmin⟩
  refine ⟨t, htK.1, by simpa using htK.2, ?_⟩
  intro r hr
  by_contra hrc
  have hcr : c < u r := lt_of_not_ge hrc
  have hrt : r ≤ t := hr.2
  have hrt' : r < t := by
    apply lt_of_le_of_ne hrt
    intro hEq
    subst r
    exact (not_lt_of_ge (le_of_eq htK.2)) hcr
  have hLr : L ≤ r := hr.1
  have hhit' : c ∈ Set.Icc (u L) (u r) := ⟨hL, le_of_lt hcr⟩
  rcases (intermediate_value_Icc hLr hu.continuousOn) hhit' with ⟨q, hq, huq⟩
  have hqK : q ∈ K := by
    constructor
    · exact ⟨hq.1, le_trans hq.2 (le_trans hrt htK.1.2)⟩
    · simpa [huq]
  have htq : t ≤ q := htmin hqK
  exact (not_le_of_gt (lt_of_le_of_lt hq.2 hrt')) htq

/-- Extremal level hits extract a whole ordered crossing, rather than merely
two unrelated intermediate-value witnesses. -/
private theorem upward_crossing_segment (u : ℝ → ℝ) (hu : Continuous u)
    {a b L U : ℝ} (hab : a < b) (hLU : L ≤ U) (hL : u L ≤ a) (hU : b ≤ u U) :
    ∃ s t, L ≤ s ∧ s ≤ t ∧ t ≤ U ∧ u s = a ∧ u t = b ∧
      ∀ r ∈ Set.Icc s t, u r ∈ Set.Icc a b := by
  rcases first_level_hit_le u hu hLU (le_trans hL (le_of_lt hab)) hU with
    ⟨t, ht, hut, htfirst⟩
  have hahit : a ∈ Set.Icc (u L) (u t) := by
    rw [hut]
    exact ⟨hL, le_of_lt hab⟩
  rcases (intermediate_value_Icc (a := L) (b := t) (f := u)
    ht.1 hu.continuousOn) hahit with
    ⟨w, hw, huw⟩
  let K : Set ℝ := Set.Icc L t ∩ u ⁻¹' ({a} : Set ℝ)
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hu)
  have hKnonempty : K.Nonempty := by
    refine ⟨w, hw, ?_⟩
    simpa using huw
  rcases hKcompact.exists_isMaxOn hKnonempty continuousOn_id with ⟨s, hsK, hsmax⟩
  refine ⟨s, t, hsK.1.1, hsK.1.2, ht.2, by simpa using hsK.2, hut, ?_⟩
  intro r hr
  have hrs : s ≤ r := hr.1
  have hrt : r ≤ t := hr.2
  have hrL : L ≤ r := le_trans hsK.1.1 hrs
  have hrupper : u r ≤ b := htfirst r ⟨hrL, hrt⟩
  refine ⟨?_, hrupper⟩
  by_contra hralower
  have hur : u r < a := lt_of_not_ge hralower
  have hsr : s < r := by
    apply lt_of_le_of_ne hrs
    intro hEq
    subst r
    exact (not_lt_of_ge (le_of_eq hsK.2.symm)) hur
  have hahit' : a ∈ Set.Icc (u r) (u t) := by
    rw [hut]
    exact ⟨le_of_lt hur, le_of_lt hab⟩
  rcases (intermediate_value_Icc (a := r) (b := t) (f := u) hrt hu.continuousOn) hahit' with
    ⟨q, hq, huq⟩
  have hqK : q ∈ K := by
    constructor
    · exact ⟨le_trans hsK.1.1 (le_trans hsr.le hq.1), hq.2⟩
    · simpa using huq
  have hqs : q ≤ s := hsmax hqK
  exact (not_le_of_gt (lt_of_lt_of_le hsr hq.1)) hqs

private theorem alternating_real_crossings (f : ℝ → ℝ) (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hleft : ∀ R, ∃ L, R ≤ L ∧ f L < a)
    (hright : ∀ R, ∃ U, R ≤ U ∧ b < f U) (R0 : ℝ) :
    ∃ s t u v : ℕ → ℝ,
      (∀ n, s n ≤ t n ∧ t n ≤ u n ∧ u n ≤ v n ∧ v n ≤ s (n + 1)) ∧
      (∀ n, f (s n) = a ∧ f (t n) = b ∧ f (u n) = b ∧ f (v n) = a) ∧
      (∀ n r, r ∈ Set.Icc (s n) (t n) → f r ∈ Set.Icc a b) ∧
      (∀ n r, r ∈ Set.Icc (u n) (v n) → f r ∈ Set.Icc a b) ∧ R0 ≤ s 0 := by
  have hnext : ∀ R, ∃ s t u v : ℝ, R ≤ s ∧ s ≤ t ∧ t ≤ u ∧ u ≤ v ∧
      f s = a ∧ f t = b ∧ f u = b ∧ f v = a ∧
      (∀ r ∈ Set.Icc s t, f r ∈ Set.Icc a b) ∧
      (∀ r ∈ Set.Icc u v, f r ∈ Set.Icc a b) := by
    intro R
    rcases hleft R with ⟨L, hRL, hLa⟩
    rcases hright L with ⟨U, hLU, hbU⟩
    rcases upward_crossing_segment f hf hab hLU hLa.le hbU.le with
      ⟨s, t, hLs, hst, htU, hsa, htb, hsegup⟩
    rcases hright t with ⟨L', htL', hbL'⟩
    rcases hleft L' with ⟨U', hL'U', hU'a⟩
    rcases upward_crossing_segment (fun r => -f r) hf.neg (neg_lt_neg hab)
      hL'U' (show -f L' ≤ -b by linarith) (show -a ≤ -f U' by linarith) with
      ⟨u, v, hL'u, huv, hvU', hus, hvs, hsegdown⟩
    refine ⟨s, t, u, v, le_trans hRL hLs, hst, le_trans htL' hL'u,
      huv, hsa, htb, ?_, ?_, hsegup, ?_⟩
    · linarith
    · linarith
    · intro r hr
      rcases hsegdown r hr with ⟨hlo, hhi⟩
      constructor <;> linarith
  let P : (ℝ × ℝ × ℝ × ℝ) → Prop := fun p =>
    p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧
    f p.1 = a ∧ f p.2.1 = b ∧ f p.2.2.1 = b ∧ f p.2.2.2 = a ∧
    (∀ r ∈ Set.Icc p.1 p.2.1, f r ∈ Set.Icc a b) ∧
    (∀ r ∈ Set.Icc p.2.2.1 p.2.2.2, f r ∈ Set.Icc a b)
  let next : ∀ R : ℝ, {p : ℝ × ℝ × ℝ × ℝ // R ≤ p.1 ∧ P p} := fun R =>
    let es := hnext R
    let s := Classical.choose es
    let et := Classical.choose (Classical.choose_spec es)
    let eu := Classical.choose (Classical.choose_spec (Classical.choose_spec es))
    let ev := Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec es)))
    ⟨(s, et, eu, ev), Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec es)))⟩
  let B : ℕ → {p : ℝ × ℝ × ℝ × ℝ // P p} := fun n =>
    Nat.rec ⟨(next R0).1, (next R0).2.2⟩
      (fun _ q => ⟨(next q.1.2.2.2).1, (next q.1.2.2.2).2.2⟩) n
  let s : ℕ → ℝ := fun n => (B n).1.1
  let t : ℕ → ℝ := fun n => (B n).1.2.1
  let u : ℕ → ℝ := fun n => (B n).1.2.2.1
  let v : ℕ → ℝ := fun n => (B n).1.2.2.2
  refine ⟨s, t, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hP := (B n).2
    dsimp [P] at hP
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    change (B n).1.2.2.2 ≤ (B (n + 1)).1.1
    rw [show n + 1 = Nat.succ n by omega]
    dsimp [B]
    exact (next (B n).1.2.2.2).2.1
  · intro n
    have hP := (B n).2
    dsimp [P] at hP
    exact ⟨hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1⟩
  · intro n r hr
    have hP := (B n).2
    dsimp [P] at hP
    exact hP.2.2.2.2.2.2.2.1 r hr
  · intro n r hr
    have hP := (B n).2
    dsimp [P] at hP
    exact hP.2.2.2.2.2.2.2.2 r hr
  · change R0 ≤ (B 0).1.1
    dsimp [B]
    exact (next R0).2.1

/-- A right-sided minimum on a nondegenerate interval has nonnegative
derivative.  This is phrased using a finite interval because that is the form
recorded by `upward_crossing_segment`. -/
private theorem right_deriv_nonneg_of_right_lower_bound {f : ℝ → ℝ} {s t d : ℝ}
    (hst : s < t) (hf : HasDerivWithinAt f d (Set.Icc s t) s)
    (hmin : ∀ r ∈ Set.Icc s t, f s ≤ f r) : 0 ≤ d := by
  have hlocal : IsLocalMinOn f (Set.Icc s t) s := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hmin r hr
  have hdir : t - s ∈ posTangentConeAt (Set.Icc s t) s := by
    have hseg : segment ℝ s t ⊆ Set.Icc s t := by
      rw [segment_eq_Icc hst.le]
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonneg := hlocal.hasFDerivWithinAt_nonneg hf hdir
  have hnonneg' : 0 ≤ (t - s) * d := by simpa using hnonneg
  exact nonneg_of_mul_nonneg_right hnonneg' (sub_pos.mpr hst)

/-- A left-sided maximum on a nondegenerate interval has nonnegative
derivative. -/
private theorem left_deriv_nonneg_of_left_upper_bound {f : ℝ → ℝ} {s t d : ℝ}
    (hst : s < t) (hf : HasDerivWithinAt f d (Set.Icc s t) t)
    (hmax : ∀ r ∈ Set.Icc s t, f r ≤ f t) : 0 ≤ d := by
  have hlocal : IsLocalMaxOn f (Set.Icc s t) t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hmax r hr
  have hdir : s - t ∈ posTangentConeAt (Set.Icc s t) t := by
    have hseg : segment ℝ t s ⊆ Set.Icc s t := by
      rw [segment_symm, segment_eq_Icc hst.le]
    exact sub_mem_posTangentConeAt_of_segment_subset hseg
  have hnonpos := hlocal.hasFDerivWithinAt_nonpos hf hdir
  have hnonpos' : (s - t) * d ≤ 0 := by simpa using hnonpos
  have hneg : s - t < 0 := sub_neg.mpr hst
  exact nonneg_of_mul_nonpos_right hnonpos' hneg

private theorem two_sided_excursions_contradict_avd3 (Phi gradPhi : ℝ → ℝ) (phiMin t0 : ℝ)
    (S : Set ℝ) (hconvex : ConvexOn ℝ Set.univ Phi)
    (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hgrad : ∀ y, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hmin : ∀ y, phiMin ≤ Phi y) (x : ClassicalAVDSolution ℝ Phi gradPhi 3 t0)
    {a b : ℝ} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S)
    (hleft : ∀ R, ∃ L, R ≤ L ∧ x.x L < a)
    (hright : ∀ R, ∃ U, R ≤ U ∧ b < x.x U) : False := by
  -- Clamp the argument so that the crossing construction only uses continuity on the ray.
  let f (r : ℝ) := x.x (max r t0)
  have hf : Continuous f :=
    x.twice_continuously_differentiable.continuousOn.comp_continuous
      (continuous_id.max continuous_const) (fun r => le_max_right r t0)
  have hf_eq {r : ℝ} (hr : t0 ≤ r) : f r = x.x r := by simp [f, max_eq_left hr]
  have hleft' (R : ℝ) : ∃ L, R ≤ L ∧ f L < a := by
    obtain ⟨L, hL, haL⟩ := hleft (max R t0)
    exact ⟨L, (le_max_left _ _).trans hL, by rwa [hf_eq ((le_max_right _ _).trans hL)]⟩
  have hright' (R : ℝ) : ∃ U, R ≤ U ∧ b < f U := by
    obtain ⟨U, hU, hbU⟩ := hright (max R t0)
    exact ⟨U, (le_max_left _ _).trans hU, by rwa [hf_eq ((le_max_right _ _).trans hU)]⟩
  rcases alternating_real_crossings f hf hab hleft' hright' t0 with
    ⟨s, t, u, v, hord, hval', hsegup', hsegdown', hs0⟩
  have htime : ∀ n, t0 ≤ s n := by
    intro n
    induction n with
    | zero => exact hs0
    | succ n ih =>
      exact le_trans ih (le_trans (hord n).1 (le_trans (hord n).2.1
        (le_trans (hord n).2.2.1 (hord n).2.2.2)))
  have htt (n : ℕ) : t0 ≤ t n := (htime n).trans (hord n).1
  have htu (n : ℕ) : t0 ≤ u n := (htt n).trans (hord n).2.1
  have htv (n : ℕ) : t0 ≤ v n := (htu n).trans (hord n).2.2.1
  have hval (n : ℕ) : x.x (s n) = a ∧ x.x (t n) = b ∧ x.x (u n) = b ∧ x.x (v n) = a := by
    simpa only [hf_eq (htime n), hf_eq (htt n), hf_eq (htu n), hf_eq (htv n)] using hval' n
  have hsegup (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (s n) (t n)) : x.x r ∈ Set.Icc a b := by
    simpa only [hf_eq ((htime n).trans hr.1)] using hsegup' n r hr
  have hsegdown (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (u n) (v n)) : x.x r ∈ Set.Icc a b := by
    simpa only [hf_eq ((htu n).trans hr.1)] using hsegdown' n r hr
  have hI : Set.Icc a b ⊆ S := real_interval_subset_of_convex
    (minimizer_set_closed_convex_real Phi gradPhi phiMin S hconvex hS hgrad hmin).2 ha hb
  have hup : ∀ n, t n * x.velocity (t n) - s n * x.velocity (s n) = -2 * (b - a) := by
    intro n
    exact inside_crossing_weighted_velocity Phi gradPhi phiMin t0 S hS hmin hgrad x a b
      (s n) (t n) (htime n) (hord n).1 (hval n).1
      (hval n).2.1 (fun r hr => hI (hsegup n r hr))
  have hdown : ∀ n, v n * x.velocity (v n) - u n * x.velocity (u n) = 2 * (b - a) := by
    intro n
    have h := inside_crossing_weighted_velocity Phi gradPhi phiMin t0 S hS hmin hgrad x b a
      (u n) (v n) (le_trans (htime n) (le_trans (hord n).1 (hord n).2.1))
      (hord n).2.2.1 (hval n).2.2.1 (hval n).2.2.2
      (fun r hr => hI (hsegdown n r hr))
    linarith
  have hup_abs : ∀ n, t n * |x.velocity (t n)| =
      s n * |x.velocity (s n)| - 2 * (b - a) := by
    intro n
    have hst : s n < t n := by
      apply lt_of_le_of_ne (hord n).1
      intro he
      have := congrArg x.x he
      rw [(hval n).1, (hval n).2.1] at this
      exact hab.ne this
    have hsvel : 0 ≤ x.velocity (s n) := by
      apply right_deriv_nonneg_of_right_lower_bound hst
        ((x.velocity_is_deriv _ (htime n)).mono (fun _ hr => (htime n).trans hr.1))
      intro r hr
      rw [(hval n).1]
      exact (hsegup n r hr).1
    have htvel : 0 ≤ x.velocity (t n) := by
      apply left_deriv_nonneg_of_left_upper_bound hst
        ((x.velocity_is_deriv _ (htt n)).mono (fun _ hr => (htime n).trans hr.1))
      intro r hr
      rw [(hval n).2.1]
      exact (hsegup n r hr).2
    rw [abs_of_nonneg htvel, abs_of_nonneg hsvel]
    linarith [hup n]
  have hdown_abs : ∀ n, v n * |x.velocity (v n)| =
      u n * |x.velocity (u n)| - 2 * (b - a) := by
    intro n
    have huv : u n < v n := by
      apply lt_of_le_of_ne (hord n).2.2.1
      intro he
      have := congrArg x.x he
      rw [(hval n).2.2.1, (hval n).2.2.2] at this
      exact hab.ne this.symm
    have huvel : x.velocity (u n) ≤ 0 := by
      have h := right_deriv_nonneg_of_right_lower_bound huv
        (((x.velocity_is_deriv _ (htu n)).mono (fun _ hr => (htu n).trans hr.1)).neg)
        (fun r hr => by
          change -x.x (u n) ≤ -x.x r
          linarith [(hsegdown n r hr).2, (hval n).2.2.1])
      linarith
    have hvvel : x.velocity (v n) ≤ 0 := by
      have h := left_deriv_nonneg_of_left_upper_bound huv
        (((x.velocity_is_deriv _ (htv n)).mono (fun _ hr => (htu n).trans hr.1)).neg)
        (fun r hr => by
          change -x.x r ≤ -x.x (v n)
          linarith [(hsegdown n r hr).1, (hval n).2.2.2])
      linarith
    rw [abs_of_nonpos hvvel, abs_of_nonpos huvel]
    linarith [hdown n]
  have hreturn_b : ∀ n, u n * |x.velocity (u n)| ≤ t n * |x.velocity (t n)| := by
    intro n
    have h := avd_return_speed_bound_at_three ℝ Phi gradPhi phiMin t0 (t n) (u n)
      S hS hconvex hmin hgrad x (htt n) (htu n) (hord n).2.1
      ⟨by rw [(hval n).2.1, (hval n).2.2.1], by rw [(hval n).2.1]; exact hb⟩
    simpa only [Real.norm_eq_abs] using h
  have hreturn_a : ∀ n, s (n + 1) * |x.velocity (s (n + 1))| ≤
      v n * |x.velocity (v n)| := by
    intro n
    have h := avd_return_speed_bound_at_three ℝ Phi gradPhi phiMin t0 (v n) (s (n + 1))
      S hS hconvex hmin hgrad x (htv n) (htime (n + 1)) (hord n).2.2.2
      ⟨by rw [(hval n).2.2.2, (hval (n + 1)).1], by rw [(hval n).2.2.2]; exact ha⟩
    simpa only [Real.norm_eq_abs] using h
  let q : ℕ → ℝ := fun n => s n * |x.velocity (s n)|
  have hqnonneg : ∀ n, 0 ≤ q n := by
    intro n
    dsimp [q]
    exact mul_nonneg (lt_of_lt_of_le x.t0_pos (htime n)).le (abs_nonneg _)
  have hdec : ∀ n, q (n + 1) ≤ q n - 4 * (b - a) := by
    intro n
    dsimp [q]
    calc
      s (n + 1) * |x.velocity (s (n + 1))| ≤ v n * |x.velocity (v n)| := hreturn_a n
      _ = u n * |x.velocity (u n)| - 2 * (b - a) := hdown_abs n
      _ ≤ t n * |x.velocity (t n)| - 2 * (b - a) := sub_le_sub_right (hreturn_b n) _
      _ = s n * |x.velocity (s n)| - 2 * (b - a) - 2 * (b - a) := by rw [hup_abs n]
      _ = s n * |x.velocity (s n)| - 4 * (b - a) := by ring
  exact no_infinite_real_avd3_loops a b hab q hqnonneg hdec

/-- Theorem 3.2: convergence of the critical AVD trajectory on the line. -/
theorem critical_avd_converges_on_real_line (Phi gradPhi : ℝ → ℝ) (phiMin t0 : ℝ) (S : Set ℝ)
    (hconvex : ConvexOn ℝ Set.univ Phi) (hS : ∀ z, z ∈ S ↔ Phi z = phiMin)
    (hSnonempty : S.Nonempty)
    (hgrad : ∀ y : ℝ, HasFDerivAt Phi (innerSL ℝ (gradPhi y)) y)
    (hgrad_cont : Continuous gradPhi) (hmin : ∀ y : ℝ, phiMin ≤ Phi y)
    (x : ClassicalAVDSolution ℝ Phi gradPhi 3 t0) :
    ∃ z ∈ S, Filter.Tendsto x.x Filter.atTop (nhds z) := by
  rcases critical_trajectory_distance_to_minimizers ℝ Phi gradPhi phiMin t0 hconvex S hS
    hSnonempty hgrad hgrad_cont hmin x with ⟨_, hEdist, htailInside⟩
  have hdist : Filter.Tendsto (fun t => Metric.infDist (x.x t) S) Filter.atTop (nhds 0) := by
    have hreal := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp hEdist
    simpa [Function.comp_def, distanceToSet, Metric.infDist] using hreal
  have hSgeometry := minimizer_set_closed_convex_real Phi gradPhi phiMin S hconvex hS hgrad hmin
  have hSclosed : IsClosed S := hSgeometry.1
  have hSconvex : Convex ℝ S := hSgeometry.2
  by_cases hinside : ∃ T, ∀ t, T ≤ t → x.x t ∈ S
  · exact htailInside hinside
  · by_cases hsingle : ∃ z, S = {z}
    · rcases hsingle with ⟨z, hz⟩
      exact ⟨z, by simp [hz], converges_of_distance_to_singleton x.x S z hz hdist⟩
    · have hout : ∀ R, ∃ t, R ≤ t ∧ x.x t ∉ S :=
        late_outside_of_not_eventually_mem hinside
      have hshape := closed_convex_real_set_shape hSclosed hSconvex hSnonempty
      rcases hshape with huniv | hshape
      · exfalso
        apply hinside
        refine ⟨t0, ?_⟩
        intro t ht
        rw [huniv]
        exact Set.mem_univ t
      rcases hshape with hsingleShape | hshape
      · exact False.elim (hsingle hsingleShape)
      rcases hshape with hIci | hshape
      · rcases hIci with ⟨c, hc⟩
        have hcase := endpoint_or_two_sided_excursions_Ici x.x c (by simpa [hc] using hdist)
          (by simpa [hc] using hout)
        rcases hcase with hlim | hcross
        · exact ⟨c, by rw [hc]; simp, hlim⟩
        · rcases hcross with ⟨a, b, hab, ha, hb, hleft, hright⟩
          exfalso
          apply two_sided_excursions_contradict_avd3 Phi gradPhi phiMin t0 S hconvex hS hgrad
            hmin x hab
          · simpa [hc] using ha
          · simpa [hc] using hb
          · exact hleft
          · exact hright
      rcases hshape with hIic | hIcc
      · rcases hIic with ⟨c, hc⟩
        have hcase := endpoint_or_two_sided_excursions_Iic x.x c (by simpa [hc] using hdist)
          (by simpa [hc] using hout)
        rcases hcase with hlim | hcross
        · exact ⟨c, by rw [hc]; simp, hlim⟩
        · rcases hcross with ⟨a, b, hab, ha, hb, hleft, hright⟩
          exfalso
          apply two_sided_excursions_contradict_avd3 Phi gradPhi phiMin t0 S hconvex hS hgrad
            hmin x hab
          · simpa [hc] using ha
          · simpa [hc] using hb
          · exact hleft
          · exact hright
      · rcases hIcc with ⟨c, d, hcd, hc⟩
        have hcase := endpoint_or_two_sided_excursions_Icc x.x c d hcd
          (by simpa [hc] using hdist) (by simpa [hc] using hout)
        rcases hcase with (hlim | hlim) | hcross
        · exact ⟨c, by rw [hc]; exact ⟨le_rfl, hcd.le⟩, hlim⟩
        · exact ⟨d, by rw [hc]; exact ⟨hcd.le, le_rfl⟩, hlim⟩
        · rcases hcross with ⟨a, b, hab, ha, hb, hleft, hright⟩
          exfalso
          apply two_sided_excursions_contradict_avd3 Phi gradPhi phiMin t0 S hconvex hS hgrad
            hmin x hab
          · simpa [hc] using ha
          · simpa [hc] using hb
          · exact hleft
          · exact hright
