import Mathlib
import Foundation.Convex.WeakClosed
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.algo_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

/-- A minimizer of a proper extended-real-valued function has a finite value. -/
private theorem minimizer_value_finite_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    {p : H} (hp : f p = sInf (Set.range f)) : f p ≠ ⊤ ∧ f p ≠ ⊥ := by
  constructor
  · obtain ⟨w, hw⟩ := hproper.2
    have hwtop : f w < ⊤ := by
      simpa [ERealFunction.mem_dom_iff] using hw
    rw [hp]
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨w, rfl⟩) hwtop)
  · exact hproper.1 p

/-- Every iterate after the initial point has a finite objective value when a
minimizer exists. -/
private theorem proximal_successor_value_finite_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    {p : H} (hp : f p = sInf (Set.range f)) (i : ℕ) :
    f (P.x (i + 1)) ≠ ⊤ ∧ f (P.x (i + 1)) ≠ ⊥ := by
  obtain ⟨hp_top, hp_bot⟩ := minimizer_value_finite_local hproper hp
  constructor
  · intro htop
    have hs := (P.step i).2.2 p
    have hrhs_top : f p +
        ((‖p - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) ≠ ⊤ :=
      EReal.add_ne_top hp_top (EReal.coe_ne_top _)
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
    exact hrhs_top (top_unique hs)
  · exact hproper.1 _

private theorem proximal_objective_succ_le_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (i : ℕ) :
    f (P.x (i + 1)) ≤ f (P.x i) := by
  have hs := (P.step i).2.2 (P.x i)
  have hq : (0 : EReal) ≤
      ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := by
    exact_mod_cast div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (P.positive i).le)
  calc
    f (P.x (i + 1)) ≤ f (P.x (i + 1)) +
        ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) :=
      le_add_of_nonneg_right hq
    _ ≤ f (P.x i) + ((‖P.x i - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := hs
    _ = f (P.x i) := by simp

private theorem proximal_supporting_inequality_finite_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {ρ : ℝ} {x z u : H} (hρ : 0 < ρ)
    (hmin : ∀ w, f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      f w + ((‖w - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal))
    (hz_top : f z ≠ ⊤) (hu_top : f u ≠ ⊤) :
    f z + (inner ℝ (ρ⁻¹ • (x - z)) (u - z) : ℝ) ≤ f u := by
  by_contra h
  push Not at h
  let d : H := u - z
  let gap : ℝ := (f z).toReal + inner ℝ (ρ⁻¹ • (x - z)) d - (f u).toReal
  have hgap : 0 < gap := by
    dsimp [gap, d]
    rw [← EReal.coe_toReal hu_top (hproper.1 u),
      ← EReal.coe_toReal hz_top (hproper.1 z)] at h
    have h' : (f u).toReal < (f z).toReal +
        inner ℝ (ρ⁻¹ • (x - z)) (u - z) := by exact_mod_cast h
    linarith
  let C : ℝ := ‖d‖ ^ 2 / (2 * ρ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sq_nonneg _) (by positivity)
  let t : ℝ := gap / (2 * (C + gap))
  have hden : 0 < 2 * (C + gap) := by positivity
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos hgap hden
  have ht_lt_one : t < 1 := by
    have ht_le_half : t ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      dsimp [t]
      nlinarith [hC]
    linarith
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht_lt_one)
  have htC_lt_gap : t * C < gap := by
    have ht_eq : t * (2 * (C + gap)) = gap := by
      dsimp [t]
      field_simp
    nlinarith [hC, hgap, ht]
  have hconv := hconvex z u (1 - t) t (sub_nonneg.mpr (le_of_lt ht_lt_one))
    (le_of_lt ht) (by ring)
  have hmin' := hmin ((1 - t) • z + t • u)
  have hcombE : f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      ((↑(1 - t) : EReal) * f z + (↑t : EReal) * f u) +
        ((‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) :=
    hmin'.trans (add_le_add_left hconv _)
  have hcomb : (f z).toReal + ‖z - x‖ ^ 2 / (2 * ρ) ≤
      (1 - t) * (f z).toReal + t * (f u).toReal +
        ‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) := by
    have hprod_z_top : (↑(1 - t) : EReal) * f z ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast h1t_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hz_top⟩
    have hprod_u_top : (↑t : EReal) * f u ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hu_top⟩
    have hprod_z_bot : (↑(1 - t) : EReal) * f z ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 z), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast h1t_nonneg)⟩
    have hprod_u_bot : (↑t : EReal) * f u ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 u), Or.inl (EReal.coe_ne_top _), Or.inl (by positivity)⟩
    have hsum_top : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊤ :=
      EReal.add_ne_top hprod_z_top hprod_u_top
    have hsum_bot : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hprod_z_bot, hprod_u_bot⟩
    have hh := EReal.toReal_le_toReal hcombE
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 z, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hsum_top (EReal.coe_ne_top _))
    rw [EReal.toReal_add hz_top (hproper.1 z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hsum_top hsum_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hprod_z_top hprod_z_bot hprod_u_top hprod_u_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hh
    norm_num at hh
    exact hh
  have hu : (1 - t) • z + t • u - x = (z - x) + t • d := by
    dsimp [d]
    module
  have hnorm : ‖(1 - t) • z + t • u - x‖ ^ 2 =
      ‖z - x‖ ^ 2 + 2 * t * inner ℝ (z - x) d + t ^ 2 * ‖d‖ ^ 2 := by
    rw [hu, norm_add_sq_real]
    rw [inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    ring_nf
  have hlinear : inner ℝ (ρ⁻¹ • (x - z)) d = - inner ℝ (z - x) d / ρ := by
    rw [inner_smul_left]
    have hxz : x - z = -(z - x) := by module
    rw [hxz, inner_neg_left]
    rw [div_eq_mul_inv]
    rw [starRingEnd_apply, star_trivial]
    ring_nf
  have hdescent : 0 ≤ -gap + t * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    field_simp [ne_of_gt hρ] at hcomb ⊢
    nlinarith
  linarith

private theorem proximal_three_point_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {p : H} (hp : f p = sInf (Set.range f)) (i : ℕ) :
    2 * ρ (i + 1) * ((f (P.x (i + 1))).toReal - (f p).toReal) +
        ‖P.x (i + 1) - p‖ ^ 2 + ‖P.x (i + 1) - P.x i‖ ^ 2 ≤
      ‖P.x i - p‖ ^ 2 := by
  obtain ⟨hztop, hzbot⟩ := proximal_successor_value_finite_local P hproper hp i
  obtain ⟨hptop, _⟩ := minimizer_value_finite_local hproper hp
  have hρ : 0 < ρ (i + 1) := P.positive i
  have hs := proximal_supporting_inequality_finite_local hproper hconvex hρ
    (P.step i).2.2 hztop hptop
  have hpreal := EReal.toReal_le_toReal hs
    (EReal.add_ne_bot_iff.mpr ⟨hzbot, EReal.coe_ne_bot _⟩) hptop
  rw [EReal.toReal_add hztop hzbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, real_inner_smul_left] at hpreal
  have hscaled := mul_le_mul_of_nonneg_left hpreal (show 0 ≤ 2 * ρ (i + 1) by positivity)
  have hmul : 2 * ρ (i + 1) * ((ρ (i + 1))⁻¹ *
      inner ℝ (P.x i - P.x (i + 1)) (p - P.x (i + 1))) =
      2 * inner ℝ (P.x i - P.x (i + 1)) (p - P.x (i + 1)) := by
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hρ.ne', mul_one]
  rw [mul_add, hmul] at hscaled
  have hid : 2 * inner ℝ (P.x i - P.x (i + 1)) (p - P.x (i + 1)) =
      ‖P.x i - P.x (i + 1)‖ ^ 2 + ‖p - P.x (i + 1)‖ ^ 2 - ‖p - P.x i‖ ^ 2 := by
    have hsq := norm_sub_sq_real (p - P.x (i + 1)) (P.x i - P.x (i + 1))
    rw [real_inner_comm] at hsq
    have hvec : p - P.x (i + 1) - (P.x i - P.x (i + 1)) = p - P.x i := by abel
    rw [hvec] at hsq
    linarith
  rw [norm_sub_rev (P.x (i + 1)) p, norm_sub_rev (P.x (i + 1)) (P.x i), norm_sub_rev (P.x i) p]
  linarith [hid]

private theorem proximal_fejer_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {p : H} (hp : f p = sInf (Set.range f)) (i : ℕ) :
    ‖P.x (i + 1) - p‖ ≤ ‖P.x i - p‖ := by
  have hthree := proximal_three_point_local P hproper hconvex hp i
  have hmin : f p ≤ f (P.x (i + 1)) := by
    rw [hp]
    exact sInf_le ⟨P.x (i + 1), rfl⟩
  have hgap : 0 ≤ ((f (P.x (i + 1))).toReal - (f p).toReal) := by
    exact sub_nonneg.mpr (EReal.toReal_le_toReal hmin
      (minimizer_value_finite_local hproper hp).2
      (proximal_successor_value_finite_local P hproper hp i).1)
  have hsq : ‖P.x (i + 1) - p‖ ^ 2 ≤ ‖P.x i - p‖ ^ 2 := by
    nlinarith [sq_nonneg ‖P.x (i + 1) - P.x i‖, P.positive i]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem proximal_weighted_gap_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {p : H} (hp : f p = sInf (Set.range f)) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ρ (i + 1)) *
      ((f (P.x (n + 1))).toReal - (f p).toReal) ≤ ‖P.x 0 - p‖ ^ 2 / 2 := by
  have hanti : Antitone (fun i ↦ f (P.x i)) :=
    antitone_nat_of_succ_le (proximal_objective_succ_le_local P)
  let term : ℕ → ℝ := fun i =>
    2 * ρ (i + 1) * ((f (P.x (i + 1))).toReal - (f p).toReal)
  have hsum (m : ℕ) : (∑ i ∈ Finset.range m, term i) + ‖P.x m - p‖ ^ 2 ≤
      ‖P.x 0 - p‖ ^ 2 := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have hstep := proximal_three_point_local P hproper hconvex hp i
      change term i + ‖P.x (i + 1) - p‖ ^ 2 + ‖P.x (i + 1) - P.x i‖ ^ 2 ≤
        ‖P.x i - p‖ ^ 2 at hstep
      linarith [sq_nonneg ‖P.x (i + 1) - P.x i‖]
  have hmono (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      2 * ρ (i + 1) * ((f (P.x (n + 1))).toReal - (f p).toReal) ≤ term i := by
    have hin : i + 1 ≤ n + 1 := by have := Finset.mem_range.mp hi; omega
    have hle := EReal.toReal_le_toReal (hanti hin) (hproper.1 _)
      (proximal_successor_value_finite_local P hproper hp i).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hle _) (mul_nonneg (by norm_num) (P.positive i).le)
  have hcompare := Finset.sum_le_sum hmono
  simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul] at hcompare
  linarith [hsum (n + 1), sq_nonneg ‖P.x (n + 1) - p‖]

private theorem convexFunction_lowerLevelSet_convex_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hconvex : ConvexFunction ℝ f) (r : ℝ) :
    Convex ℝ (ERealFunction.lowerLevelSet f r) := by
  intro x hx y hy a b ha hb hab
  rw [ERealFunction.mem_lowerLevelSet_iff] at hx hy ⊢
  calc
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
      hconvex x y a b ha hb hab
    _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (r : EReal) := by gcongr
    _ = (r : EReal) := by
      norm_cast
      calc
        a * r + b * r = (a + b) * r := by ring
        _ = 1 * r := by rw [hab]
        _ = r := one_mul _

private theorem eventually_lt_of_tendsto_weakly_of_convex_lsc_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → EReal)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    {u : ℕ → H} {x : H} (hweak : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (u n)) Filter.atTop (nhds (toWeakSpace ℝ H x)))
    {r : ℝ} (hr : (r : EReal) < f x) : ∀ᶠ n in Filter.atTop, (r : EReal) < f (u n) := by
  let C : Set H := ERealFunction.lowerLevelSet f r
  have hC_closed : IsClosed C :=
    (ERealFunction.lowerSemicontinuous_iff_isClosed_lowerLevelSet f).mp hclosed r
  have hC_convex : Convex ℝ C := convexFunction_lowerLevelSet_convex_local f hconvex r
  have hweak_closed : IsClosed ((toWeakSpace ℝ H) '' C) :=
    (isClosed_iff_weak_image_isClosed_of_convex hC_convex).mp hC_closed
  have hx_not : toWeakSpace ℝ H x ∉ (toWeakSpace ℝ H) '' C := by
    rintro ⟨z, hz, hzx⟩
    have hzx' : z = x := (toWeakSpace ℝ H).injective hzx
    have : f x ≤ (r : EReal) := by simpa [C, hzx'] using hz
    exact (not_le_of_gt hr) this
  have hevent : ∀ᶠ n in Filter.atTop,
      toWeakSpace ℝ H (u n) ∈ ((toWeakSpace ℝ H) '' C)ᶜ :=
    hweak.eventually (hweak_closed.isOpen_compl.mem_nhds hx_not)
  filter_upwards [hevent] with n hn
  have hu_not : u n ∉ C := by
    intro hu
    exact hn ⟨u n, hu, rfl⟩
  exact lt_of_not_ge (by simpa [C] using hu_not)

/-- Brézis--Lions weak convergence theorem. -/
theorem brezis_lions_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f)
    (hσ : Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ρ (k + 1)) Filter.atTop Filter.atTop)
    (hmin : ({x | f x = sInf (Set.range f)}).Nonempty) :
    ∃ xstar ∈ {x | f x = sInf (Set.range f)},
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (P.x n)) Filter.atTop
        (nhds (toWeakSpace ℝ H xstar)) := by
  have hminset := hmin
  obtain ⟨p, hp⟩ := hmin
  have hdist : ∀ z ∈ {x | f x = sInf (Set.range f)}, ∃ l : ℝ,
      Filter.Tendsto (fun n ↦ ‖P.x n - z‖) Filter.atTop (nhds l) := by
    intro z hz
    have hanti : Antitone (fun n ↦ ‖P.x n - z‖) :=
      antitone_nat_of_succ_le (proximal_fejer_local P hproper hconvex hz)
    refine ⟨⨅ n, ‖P.x n - z‖, tendsto_atTop_ciInf hanti ?_⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact norm_nonneg _
  have hevent : ∀ r : ℝ, (f p).toReal < r →
      ∀ᶠ n in Filter.atTop, f (P.x n) < (r : EReal) := by
    intro r hr
    have hlarge := (Filter.tendsto_atTop.1 hσ)
      (‖P.x 0 - p‖ ^ 2 / (2 * (r - (f p).toReal)) + 1)
    filter_upwards [hlarge, Filter.eventually_ge_atTop (1 : ℕ)] with n hn hnpos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let t : ℝ := ∑ i ∈ Finset.range (m + 1), ρ (i + 1)
    have hd : 0 < r - (f p).toReal := sub_pos.mpr hr
    have hq : ‖P.x 0 - p‖ ^ 2 / (2 * (r - (f p).toReal)) < t :=
      lt_of_lt_of_le (by linarith) hn
    have ht : 0 < t := lt_of_le_of_lt (by positivity) hq
    have hbound := proximal_weighted_gap_local P hproper hconvex hp m
    change t * ((f (P.x (m + 1))).toReal - (f p).toReal) ≤ ‖P.x 0 - p‖ ^ 2 / 2 at hbound
    have hsmall : ‖P.x 0 - p‖ ^ 2 / 2 < t * (r - (f p).toReal) := by
      have := (div_lt_iff₀ (show 0 < 2 * (r - (f p).toReal) by positivity)).mp hq
      linarith
    have hlt := (mul_lt_mul_iff_right₀ ht).mp (hbound.trans_lt hsmall)
    have hv := (proximal_successor_value_finite_local P hproper hp m)
    rw [← EReal.coe_toReal hv.1 hv.2]
    exact EReal.coe_lt_coe (by linarith)

  have hcluster : ∀ z, IsSequentialClusterPt (fun n ↦ toWeakSpace ℝ H (P.x n))
      (toWeakSpace ℝ H z) → z ∈ {x | f x = sInf (Set.range f)} := by
    intro z hz
    by_contra hnot
    have hle : f p ≤ f z := by rw [hp]; exact sInf_le ⟨z, rfl⟩
    have hlt : f p < f z := lt_of_le_of_ne hle (by intro e; exact hnot (by simpa only [Set.mem_setOf_eq, ← e] using hp))
    obtain ⟨r, hrp, hrz⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨φ, hφ, hweak⟩ := hz
    have hlo := eventually_lt_of_tendsto_weakly_of_convex_lsc_local f hclosed hconvex hweak hrz
    have hrp' : (f p).toReal < r := by
      rw [← EReal.coe_toReal (minimizer_value_finite_local hproper hp).1 (hproper.1 p)] at hrp
      exact EReal.coe_lt_coe_iff.mp hrp
    have hup := hφ.tendsto_atTop.eventually (hevent r hrp')
    have hfalse : ∀ᶠ k : ℕ in Filter.atTop, False := by
      filter_upwards [hlo, hup] with k hk hk'
      exact (not_lt_of_ge hk'.le) hk
    obtain ⟨k, hk⟩ := Filter.Eventually.exists hfalse
    exact hk
  rcases opial_lemma hminset P.x hdist hcluster with ⟨xstar, hxstar, hweak⟩
  exact ⟨xstar, hxstar, hweak⟩
end Guler1991
