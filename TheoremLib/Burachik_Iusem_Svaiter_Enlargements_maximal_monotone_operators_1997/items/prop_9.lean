import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_9

open Filter Set Topology

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

private theorem iterate_quasi_fejer {n : ℕ}
    {g : Space n → WithTop ℝ}
    {z : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {ε : ℕ → ℝ}
    (hstep : ∀ k, bregmanDistance g z (x (k + 1)) ≤
      bregmanDistance g z (x k) + ε k) :
    ∀ k, bregmanDistance g z (x k) ≤
      bregmanDistance g z (x 0) + ∑ i ∈ Finset.range k, ε i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [ih, hstep k]

private theorem summable_positive_drops_of_quasi_descent (a ε : ℕ → ℝ)
    (ha0 : ∀ k, 0 ≤ a k) (hε0 : ∀ k, 0 ≤ ε k) (hεsum : Summable ε)
    (hstep : ∀ k, a (k + 1) ≤ a k + ε k) :
    Summable (fun k ↦ max 0 (a k - a (k + 1))) := by
  apply summable_of_sum_range_le (fun k => le_max_left _ _)
  intro N
  calc
    ∑ k ∈ Finset.range N, max 0 (a k - a (k + 1)) ≤
        ∑ k ∈ Finset.range N, (a k - a (k + 1) + ε k) := by
      gcongr with k hk
      by_cases hle : a k ≤ a (k + 1)
      · rw [max_eq_left (sub_nonpos.mpr hle)]
        linarith [hstep k]
      · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hle))]
        linarith [hε0 k]
    _ = (a 0 - a N) + ∑ k ∈ Finset.range N, ε k := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ a 0 + ∑' k, ε k := by
      have hprefix : ∑ k ∈ Finset.range N, ε k ≤ ∑' k, ε k :=
        hεsum.sum_le_tsum (Finset.range N) (fun k _ => hε0 k)
      linarith [ha0 N]

private theorem quasi_descent_tendsto_zero_of_subsequence
    (a ε : ℕ → ℝ) (ha0 : ∀ k, 0 ≤ a k) (hε0 : ∀ k, 0 ≤ ε k)
    (hεsum : Summable ε) (hstep : ∀ k, a (k + 1) ≤ a k + ε k)
    (l : ℕ → ℕ) (hl : StrictMono l) (hsub : Tendsto (a ∘ l) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  let tail : ℕ → ℝ := fun n => ∑' i, ε i - ∑ i ∈ Finset.range n, ε i
  have htail0 : ∀ n, 0 ≤ tail n := by
    intro n
    dsimp [tail]
    exact sub_nonneg.mpr (hεsum.sum_le_tsum (Finset.range n) (fun i _ => hε0 i))
  have htail_succ : ∀ n, tail (n + 1) = tail n - ε n := by
    intro n
    simp only [tail, Finset.sum_range_succ]
    ring
  have htail : Tendsto tail atTop (𝓝 0) := by
    have hpref := hεsum.tendsto_sum_tsum_nat
    have hconst : Tendsto (fun _ : ℕ => ∑' i, ε i) atTop (𝓝 (∑' i, ε i)) :=
      tendsto_const_nhds
    simpa only [tail, sub_self] using hconst.sub hpref
  let b : ℕ → ℝ := fun n => a n + tail n
  have hb_succ : ∀ n, b (n + 1) ≤ b n := by
    intro n
    rw [show b (n + 1) = a (n + 1) + tail (n + 1) by rfl,
      show b n = a n + tail n by rfl, htail_succ n]
    linarith [hstep n]
  have hbanti : Antitone b := antitone_nat_of_succ_le hb_succ
  have hb_lower : BddBelow (Set.range b) := by
    refine ⟨0, ?_⟩
    rintro q ⟨n, rfl⟩
    exact add_nonneg (ha0 n) (htail0 n)
  let L : ℝ := ⨅ n : ℕ, b n
  have hb : Tendsto b atTop (𝓝 L) := tendsto_atTop_ciInf hbanti hb_lower
  have hsubb : Tendsto (b ∘ l) atTop (𝓝 0) := by
    have htail_l : Tendsto (tail ∘ l) atTop (𝓝 0) := htail.comp hl.tendsto_atTop
    simpa only [b, Function.comp_apply, add_zero] using hsub.add htail_l
  have hLb : Tendsto (b ∘ l) atTop (𝓝 L) := hb.comp hl.tendsto_atTop
  have hL : L = 0 := tendsto_nhds_unique hLb hsubb
  have hab : Tendsto a atTop (𝓝 (L - 0)) := by
    simpa only [b, add_sub_cancel_right] using hb.sub htail
  simpa [hL] using hab

private theorem bregman_nonneg {n : ℕ} {C C0 : Set (Space n)}
    {g : Space n → WithTop ℝ} (hg : IsBregmanFunction C C0 g)
    {z y : Space n} (hz : z ∈ C) (hy : y ∈ C0) :
    0 ≤ bregmanDistance g z y := by
  let f : Space n → ℝ := fun w ↦ (g w).untopD 0
  have hopen : IsOpen C0 := hg.zone_eq_interior.symm ▸ isOpen_interior
  have hyC : y ∈ C := interior_subset (hg.zone_eq_interior ▸ hy)
  have hd : DifferentiableAt ℝ f y :=
    (hg.continuouslyDifferentiable_on.differentiableOn (by norm_num) y hy).differentiableAt
      (hopen.mem_nhds hy)
  let line := AffineMap.lineMap (k := ℝ) y z
  have hconv : ConvexOn ℝ (line ⁻¹' C) (f ∘ line) :=
    hg.strictConvex_on.convexOn.comp_affineMap line
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • (z - y)) (z - y) 0 := by
    simpa only [id_eq, one_smul, zero_add, Pi.add_apply] using
      (hasDerivAt_const (0 : ℝ) y).add ((hasDerivAt_id (x := (0 : ℝ))).smul_const (z - y))
  have hderiv : HasDerivAt (f ∘ line) (inner ℝ (gradient f y) (z - y)) 0 := by
    have heq : (f ∘ line) = fun t : ℝ ↦ f (y + t • (z - y)) := by
      funext t
      change f (AffineMap.lineMap y z t) = _
      rw [AffineMap.lineMap_apply_module', add_comm (t • (z - y)) y]
    rw [heq]
    exact (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).comp_hasDerivAt_of_eq 0 hline
      (by simp)
  have hslope := hconv.le_slope_of_hasDerivAt
    (show (0 : ℝ) ∈ line ⁻¹' C by simpa [line] using hyC)
    (show (1 : ℝ) ∈ line ⁻¹' C by simpa [line] using hz) zero_lt_one hderiv
  rw [slope_def_field] at hslope
  simp [line] at hslope
  change 0 ≤ f z - f y - inner ℝ (gradient f y) (z - y)
  linarith

private theorem tendsto_of_bregman_vanishes {n : ℕ} {C C0 : Set (Space n)}
    {g : Space n → WithTop ℝ} (hg : IsBregmanFunction C C0 g)
    {z : Space n} (hz : z ∈ C) {x : ℕ → Space n} (hx : ∀ k, x k ∈ C0)
    (hb : Bornology.IsBounded (Set.range x))
    (hzero : Tendsto (fun k ↦ bregmanDistance g z (x k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 z) := by
  by_contra h
  have hfreq : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ k in atTop, ε ≤ dist (x k) z := by
    rw [Metric.tendsto_atTop] at h
    push_neg at h
    obtain ⟨ε, hε, h⟩ := h
    exact ⟨ε, hε, frequently_atTop.mpr h⟩
  obtain ⟨ε, hε, hfreq⟩ := hfreq
  obtain ⟨w, hwbad, l, hl, hw⟩ :=
    (hb.isCompact_closure.inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const) :
        IsClosed {q : Space n | ε ≤ dist q z})).tendsto_subseq'
          (hfreq.mono fun k hk ↦ ⟨subset_closure (mem_range_self k), hk⟩)
  have hwfar : ε ≤ dist w z := hwbad.2
  have hwne : z ≠ w := by
    intro hzw
    subst w
    rw [dist_self] at hwfar
    exact hε.not_ge hwfar
  have hwC : w ∈ C :=
    hg.closed.mem_of_tendsto hw (Eventually.of_forall fun k ↦
      interior_subset (hg.zone_eq_interior ▸ hx (l k)))
  let m : Space n := (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w
  have hm : m ∈ C := hg.convex hz hwC (by norm_num) (by norm_num) (by norm_num)
  let gap : ℝ := ((g z).untopD 0 + (g w).untopD 0) / 2 - (g m).untopD 0
  have hgap : 0 < gap := by
    have hs := hg.strictConvex_on.2 hz hwC hwne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    change (g m).untopD 0 < _ at hs
    simp only [smul_eq_mul] at hs
    dsimp [gap]
    linarith
  have hbound (k : ℕ) :
      gap ≤ (bregmanDistance g z (x (l k)) + bregmanDistance g w (x (l k))) / 2 := by
    have hn := bregman_nonneg hg hm (hx (l k))
    have heq : m - x (l k) =
        (1 / 2 : ℝ) • (z - x (l k)) + (1 / 2 : ℝ) • (w - x (l k)) := by
      dsimp [m]
      module
    simp only [gap, bregmanDistance] at hn ⊢
    rw [heq, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hn
    linarith
  have hwzero := hg.convergence_to_zero (x ∘ l) w (fun k ↦ hx (l k)) hw
  have ht := ((hzero.comp hl.tendsto_atTop).add hwzero).div_const 2
  have hle : gap ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [add_zero, zero_div, Function.comp_apply] using ht) hbound
  exact hgap.not_ge hle

/-- Proposition 9 records the boundedness and convergence consequences of quasi-Fejer behavior. -/
theorem quasiFejer_bounded_and_cluster_convergent {n : ℕ}
    (C C0 Q : Set (Space n)) (g : Space n → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (h : IsQuasiFejerBregman C C0 Q g hg x) :
    (Q.Nonempty → Bornology.IsBounded (Set.range x)) ∧
    (∀ z ∈ Q, ∃ l : ℕ → ℕ, StrictMono l ∧
      Tendsto (fun k ↦ bregmanDistance g z (x (l k)) - bregmanDistance g z (x (l k + 1))) atTop (𝓝 0)) ∧
    (∀ xstar, xstar ∈ Q → (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (x ∘ l) atTop (𝓝 xstar)) →
      Tendsto x atTop (𝓝 xstar)) := by
  rcases h with ⟨hQC, hxC0, hqf⟩
  have hbounded (hQ : Q.Nonempty) : Bornology.IsBounded (Set.range x) := by
    rcases hQ with ⟨z0, hz0⟩
    rcases hqf z0 hz0 with ⟨ε0, hε00, hε0sum, hstep0⟩
    have hiter0 := iterate_quasi_fejer hstep0
    let δ := bregmanDistance g z0 (x 0) + ∑' i, ε0 i
    have hlevel := hg.bounded_level_sets z0 (hQC hz0) δ
    apply hlevel.subset
    rintro y ⟨k, rfl⟩
    refine ⟨hxC0 k, ?_⟩
    have hpref : ∑ i ∈ Finset.range k, ε0 i ≤ ∑' i, ε0 i :=
      hε0sum.sum_le_tsum (Finset.range k) (fun i _ => hε00 i)
    dsimp [δ]
    linarith [hiter0 k]
  refine ⟨hbounded, ?_, ?_⟩
  · intro z hz
    rcases hqf z hz with ⟨ε, hε0, hεsum, hstep⟩
    let a : ℕ → ℝ := fun k => bregmanDistance g z (x k)
    have ha0 : ∀ k, 0 ≤ a k := fun k => bregman_nonneg hg (hQC hz) (hxC0 k)
    have hdrop := summable_positive_drops_of_quasi_descent a ε ha0 hε0 hεsum
      (by intro k; exact hstep k)
    have hdrop0 : Tendsto (fun k => max 0 (a k - a (k + 1))) atTop (𝓝 0) :=
      hdrop.tendsto_atTop_zero
    refine ⟨id, strictMono_id, ?_⟩
    have hlower : Tendsto (fun k => -ε k) atTop (𝓝 0) :=
      by simpa using hεsum.tendsto_atTop_zero.neg
    have hmid : Tendsto (fun k => a k - a (k + 1)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlower hdrop0
      · intro k
        linarith [hstep k]
      · intro k
        exact le_max_right _ _
    simpa [a] using hmid
  · intro xstar hxstar hcluster
    rcases hcluster with ⟨l, hl, hxl⟩
    rcases hqf xstar hxstar with ⟨ε, hε0, hεsum, hstep⟩
    let a : ℕ → ℝ := fun k => bregmanDistance g xstar (x k)
    have ha0 : ∀ k, 0 ≤ a k := fun k => bregman_nonneg hg (hQC hxstar) (hxC0 k)
    have hsub : Tendsto (a ∘ l) atTop (𝓝 0) := by
      simpa [a, Function.comp_def] using
        hg.convergence_to_zero (x ∘ l) xstar (fun k => hxC0 (l k)) hxl
    have hzero : Tendsto a atTop (𝓝 0) :=
      quasi_descent_tendsto_zero_of_subsequence a ε ha0 hε0 hεsum
        (by intro k; exact hstep k) l hl hsub
    apply tendsto_of_bregman_vanishes hg (hQC hxstar) hxC0 (hbounded ⟨xstar, hxstar⟩)
    simpa [a] using hzero
