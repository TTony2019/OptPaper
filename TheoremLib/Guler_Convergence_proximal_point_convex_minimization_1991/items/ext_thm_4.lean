import Mathlib
import Foundation.Convex.WeakClosed
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.algo_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

private theorem ereal_exists_real_between {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊥)
    (hab : a < b) : ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  by_cases ha_bot : a = ⊥
  · subst ha_bot
    by_cases hb_top : b = ⊤
    · subst b
      exact ⟨0, EReal.bot_lt_coe _, EReal.coe_lt_top _⟩
    · refine ⟨b.toReal - 1, EReal.bot_lt_coe _, ?_⟩
      rw [← EReal.coe_toReal hb_top hb]
      exact_mod_cast sub_one_lt _
  · by_cases hb_top : b = ⊤
    · subst b
      refine ⟨a.toReal + 1, ?_, EReal.coe_lt_top _⟩
      rw [← EReal.coe_toReal ha ha_bot]
      exact_mod_cast lt_add_one _
    ·
      have ha' : (a.toReal : EReal) = a := EReal.coe_toReal ha ha_bot
      have hb' : (b.toReal : EReal) = b := EReal.coe_toReal hb_top hb
      have hab' : a.toReal < b.toReal := by
        apply EReal.coe_lt_coe_iff.mp
        rw [ha', hb']
        exact hab
      have hleft : a < (((a.toReal + b.toReal) / 2 : ℝ) : EReal) := by
        rw [← ha']
        exact_mod_cast (by linarith : a.toReal < (a.toReal + b.toReal) / 2)
      have hright : (((a.toReal + b.toReal) / 2 : ℝ) : EReal) < b := by
        rw [← hb']
        exact_mod_cast (by linarith : (a.toReal + b.toReal) / 2 < b.toReal)
      exact ⟨_, hleft, hright⟩

private theorem convexFunction_lowerLevelSet_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hconvex : ConvexFunction ℝ f) (r : ℝ) :
    Convex ℝ (ERealFunction.lowerLevelSet f r) := by
  intro x hx y hy a b ha hb hab
  rw [ERealFunction.mem_lowerLevelSet_iff] at hx hy ⊢
  calc
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y :=
      hconvex x y a b ha hb hab
    _ ≤ (a : EReal) * (r : EReal) + (b : EReal) * (r : EReal) := by
      gcongr
    _ = (r : EReal) := by
      norm_cast
      calc
        a * r + b * r = (a + b) * r := by ring
        _ = 1 * r := by rw [hab]
        _ = r := one_mul _

private theorem eventually_lt_of_tendsto_weakly_of_convex_lsc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : H → EReal)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    {u : ℕ → H} {x : H} (hweak : Filter.Tendsto
      (fun n ↦ toWeakSpace ℝ H (u n)) Filter.atTop (nhds (toWeakSpace ℝ H x)))
    {r : ℝ} (hr : (r : EReal) < f x) : ∀ᶠ n in Filter.atTop, (r : EReal) < f (u n) := by
  let C : Set H := ERealFunction.lowerLevelSet f r
  have hC_closed : IsClosed C := by
    exact (ERealFunction.lowerSemicontinuous_iff_isClosed_lowerLevelSet f).mp hclosed r
  have hC_convex : Convex ℝ C := by
    exact convexFunction_lowerLevelSet_convex f hconvex r
  have hweak_closed : IsClosed ((toWeakSpace ℝ H) '' C) :=
    (isClosed_iff_weak_image_isClosed_of_convex hC_convex).mp hC_closed
  have hx_not : toWeakSpace ℝ H x ∉ (toWeakSpace ℝ H) '' C := by
    rintro ⟨z, hz, hzx⟩
    have hzx' : z = x := (toWeakSpace ℝ H).injective hzx
    have : f x ≤ (r : EReal) := by
      simpa [C, hzx'] using hz
    exact (not_le_of_gt hr) this
  have hevent : ∀ᶠ n in Filter.atTop,
      toWeakSpace ℝ H (u n) ∈ ((toWeakSpace ℝ H) '' C)ᶜ := by
    exact hweak.eventually (hweak_closed.isOpen_compl.mem_nhds hx_not)
  filter_upwards [hevent] with n hn
  have hu_not : u n ∉ C := by
    intro hu
    exact hn ⟨u n, hu, rfl⟩
  exact lt_of_not_ge (by simpa [C] using hu_not)

private theorem minimizer_of_bounded_minimizing_trajectory {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (u : ℕ → H) (hbounded : Bornology.IsBounded (Set.range u))
    (hobj : Filter.Tendsto (fun n ↦ f (u n)) Filter.atTop
      (nhds (sInf (Set.range f))) ) :
    ∃ x, f x = sInf (Set.range f) := by
  obtain ⟨xbar, φ, hφ, hweak⟩ :=
    bounded_sequence_has_weakly_convergent_subsequence u hbounded
  have hobj_sub : Filter.Tendsto (fun n ↦ f (u (φ n))) Filter.atTop
      (nhds (sInf (Set.range f))) := by
    simpa [Function.comp_def] using hobj.comp hφ.tendsto_atTop
  refine ⟨xbar, le_antisymm ?_ (sInf_le ⟨xbar, rfl⟩)⟩
  by_contra hnot
  have hlt : sInf (Set.range f) < f xbar := lt_of_not_ge hnot
  obtain ⟨v, hv_dom⟩ := hproper.2
  have hv_top : f v < ⊤ := by
    simpa [ERealFunction.mem_dom_iff] using hv_dom
  have hInf_top : sInf (Set.range f) ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨v, rfl⟩) hv_top)
  obtain ⟨r, hrInf, hrx⟩ := ereal_exists_real_between hInf_top (hproper.1 xbar) hlt
  have hbelow : ∀ᶠ n in Filter.atTop, f (u (φ n)) < (r : EReal) :=
    (tendsto_order.1 hobj_sub).2 _ hrInf
  have habove : ∀ᶠ n in Filter.atTop, (r : EReal) < f (u (φ n)) :=
    eventually_lt_of_tendsto_weakly_of_convex_lsc f hclosed hconvex hweak hrx
  rcases (hbelow.and habove).exists with ⟨n, hnbelow, hnabove⟩
  exact (not_lt_of_ge hnbelow.le) hnabove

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
    ring
  have hlinear : inner ℝ (ρ⁻¹ • (x - z)) d = - inner ℝ (z - x) d / ρ := by
    rw [inner_smul_left]
    have hxz : x - z = -(z - x) := by module
    rw [hxz, inner_neg_left]
    rw [div_eq_mul_inv]
    rw [starRingEnd_apply, star_trivial]
    ring
  have hdescent : 0 ≤ -gap + t * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    field_simp [ne_of_gt hρ] at hcomb ⊢
    nlinarith
  linarith

private abbrev accumulatedStep (ρ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ρ (i + 1)

private theorem proximal_successor_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f) (i : ℕ) :
    f (P.x (i + 1)) ≠ ⊤ := by
  obtain ⟨u, hu⟩ := hproper.2
  have hu_top : f u ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff f u).mp hu)
  intro htop
  have hs := (P.step i).2.2 u
  rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact (EReal.add_ne_top hu_top (EReal.coe_ne_top _)) (top_unique hs)

private theorem proximal_values_antitone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) : Antitone (fun i ↦ f (P.x i)) := by
  apply antitone_nat_of_succ_le
  intro i
  have hs := (P.step i).2.2 (P.x i)
  have hq : (0 : EReal) ≤
      ((‖P.x (i + 1) - P.x i‖ ^ 2 / (2 * ρ (i + 1)) : ℝ) : EReal) := by
    exact_mod_cast div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (P.positive i).le)
  calc
    f (P.x (i + 1)) ≤ f (P.x (i + 1)) + _ := le_add_of_nonneg_right hq
    _ ≤ _ := hs
    _ = f (P.x i) := by simp

private theorem proximal_step_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {u : H} (hu : f u ≠ ⊤) (i : ℕ) :
    2 * ρ (i + 1) * ((f (P.x (i + 1))).toReal - (f u).toReal) +
        ‖u - P.x (i + 1)‖ ^ 2 ≤ ‖u - P.x i‖ ^ 2 := by
  have hρ := P.positive i
  have hz := proximal_successor_finite P hproper i
  have hs := proximal_supporting_inequality_finite_local hproper hconvex hρ
    (P.step i).2.2 hz hu
  have hr := EReal.toReal_le_toReal hs
    (EReal.add_ne_bot_iff.mpr ⟨hproper.1 _, EReal.coe_ne_bot _⟩) hu
  rw [EReal.toReal_add hz (hproper.1 _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe, real_inner_smul_left] at hr
  have hscaled := mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (P.positive i).le)
  have hcancel : 2 * ρ (i + 1) * ((ρ (i + 1))⁻¹ *
      inner ℝ (P.x i - P.x (i + 1)) (u - P.x (i + 1))) =
      2 * inner ℝ (P.x i - P.x (i + 1)) (u - P.x (i + 1)) := by
    rw [← mul_assoc, mul_assoc 2, mul_inv_cancel₀ hρ.ne', mul_one]
  rw [mul_add, hcancel] at hscaled
  have hsq := norm_sub_sq_real (u - P.x (i + 1)) (P.x i - P.x (i + 1))
  rw [real_inner_comm, show u - P.x (i + 1) - (P.x i - P.x (i + 1)) = u - P.x i by abel] at hsq
  linarith only [hscaled, hsq, sq_nonneg ‖P.x i - P.x (i + 1)‖]

private theorem proximal_global_upper_estimate_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {u : H} (hu : f u ≠ ⊤) (n : ℕ) :
    (f (P.x (n + 1))).toReal - (f u).toReal ≤
      ‖u - P.x 0‖ ^ 2 / (2 * accumulatedStep ρ (n + 1)) := by
  let gap := (f (P.x (n + 1))).toReal - (f u).toReal
  have hsum (m : ℕ) (hm : m ≤ n + 1) :
      2 * accumulatedStep ρ m * gap + ‖u - P.x m‖ ^ 2 ≤ ‖u - P.x 0‖ ^ 2 := by
    induction m with
    | zero => simp [accumulatedStep]
    | succ i ih =>
      have hprev := ih (by omega)
      have hstep := proximal_step_estimate P hproper hconvex hu i
      have hval := EReal.toReal_le_toReal (proximal_values_antitone P hm)
        (hproper.1 _) (proximal_successor_finite P hproper i)
      have hgap : gap ≤ (f (P.x (i + 1))).toReal - (f u).toReal :=
        sub_le_sub_right hval _
      have hscaled := mul_le_mul_of_nonneg_left hgap (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (P.positive i).le)
      simp only [accumulatedStep, Finset.sum_range_succ] at hprev ⊢
      linarith only [hprev, hstep, hscaled]
  have hpos : 0 < accumulatedStep ρ (n + 1) :=
    Finset.sum_pos (fun i _ => P.positive i) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  apply (le_div_iff₀ (mul_pos (by norm_num) hpos)).2
  linarith only [hsum (n + 1) le_rfl, sq_nonneg ‖u - P.x (n + 1)‖]

private theorem proximal_values_tendsto_sInf_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f)
    (hσ : Filter.Tendsto (accumulatedStep ρ) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ f (P.x n)) Filter.atTop (nhds (sInf (Set.range f))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [] with n
    exact lt_of_lt_of_le ha (sInf_le ⟨P.x n, rfl⟩)
  · intro b hb
    obtain ⟨fu, ⟨u, rfl⟩, hu_lt_b⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hb
    by_cases hb_top : b = ⊤
    · subst b
      refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      have hnpos : 0 < n := by omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
      exact lt_top_iff_ne_top.mpr (proximal_successor_finite P hproper i)
    have hfu_top : f u ≠ ⊤ := ne_top_of_le_ne_top hb_top (le_of_lt hu_lt_b)
    have hfu_bot : f u ≠ ⊥ := hproper.1 u
    have hb_bot : b ≠ ⊥ := by
      intro hb_bot
      rw [hb_bot] at hu_lt_b
      exact (not_lt_of_ge bot_le) hu_lt_b
    have hgap : 0 < b.toReal - (f u).toReal := by
      have hrewrite : ((f u).toReal : EReal) < (b.toReal : EReal) := by
        rw [EReal.coe_toReal hfu_top hfu_bot, EReal.coe_toReal hb_top hb_bot]
        exact hu_lt_b
      have hreal := EReal.coe_lt_coe_iff.mp hrewrite
      linarith
    have hinv : Filter.Tendsto (fun n ↦ (accumulatedStep ρ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hσ
    have hq : Filter.Tendsto (fun n ↦ ‖u - P.x 0‖ ^ 2 / (2 * accumulatedStep ρ n))
        Filter.atTop (nhds 0) := by
      convert hinv.const_mul (‖u - P.x 0‖ ^ 2 / 2) using 1
      ext n
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
      simp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hq) (b.toReal - (f u).toReal) hgap
    refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : 0 < n := by omega
    have hq_lt : ‖u - P.x 0‖ ^ 2 / (2 * accumulatedStep ρ n) < b.toReal - (f u).toReal := by
      have hσpos : 0 < accumulatedStep ρ n := by
        unfold accumulatedStep
        calc
          0 < ρ (0 + 1) := P.positive 0
          _ ≤ ∑ k ∈ Finset.range n, ρ (k + 1) :=
            Finset.single_le_sum (fun k _ => le_of_lt (P.positive k))
              (Finset.mem_range.mpr hnpos)
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hh
      · exact hh
      · positivity
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
    have hglobal := proximal_global_upper_estimate_local P hproper hconvex hfu_top i
    have hreal : (f (P.x (i + 1))).toReal < b.toReal := by linarith only [hglobal, hq_lt]
    have hcast := EReal.coe_lt_coe hreal
    rwa [EReal.coe_toReal (proximal_successor_finite P hproper i) (hproper.1 _),
      EReal.coe_toReal hb_top hb_bot] at hcast

private theorem bounded_of_proximal_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {p : H} (hp : f p = sInf (Set.range f)) :
    Bornology.IsBounded (Set.range P.x) := by
  have hmin (x : H) : f p ≤ f x := hp.trans_le (sInf_le ⟨x, rfl⟩)
  have hp_top := ne_top_of_le_ne_top (proximal_successor_finite P hproper 0) (hmin _)
  have hdist (n : ℕ) : ‖p - P.x n‖ ^ 2 ≤ ‖p - P.x 0‖ ^ 2 := by
    induction n with
    | zero => exact le_rfl
    | succ i ih =>
      have hstep := proximal_step_estimate P hproper hconvex hp_top i
      have hgap := sub_nonneg.mpr (EReal.toReal_le_toReal (hmin (P.x (i + 1)))
        (hproper.1 _) (proximal_successor_finite P hproper i))
      have hterm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (P.positive i).le) hgap
      linarith only [hstep, ih, hterm]
  apply isBounded_iff_forall_norm_le.2
  refine ⟨‖p‖ + ‖p - P.x 0‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hr := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hdist n)
  calc
    ‖P.x n‖ = ‖p - (p - P.x n)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖p‖ + ‖p - P.x n‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add le_rfl hr

/-- Reich's bounded-trajectory criterion. -/
theorem reich_bounded_trajectory_criterion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (hσ : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ρ (i + 1)) Filter.atTop Filter.atTop) :
    Bornology.IsBounded (Set.range P.x) ↔ (∃ xstar, f xstar = sInf (Set.range f)) := by
  constructor
  · intro hbounded
    have hobj := proximal_values_tendsto_sInf_local P hproper hconvex hσ
    exact minimizer_of_bounded_minimizing_trajectory f hproper hclosed hconvex P.x hbounded hobj
  · rintro ⟨p, hp⟩
    exact bounded_of_proximal_minimizer P hproper hconvex hp

/-- In the absence of a minimizer, the norms of the iterates tend to infinity. -/
theorem reich_trajectory_norm_tendsto_atTop_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hσ : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, ρ (i + 1)) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ ‖P.x n‖) Filter.atTop Filter.atTop ↔
      ¬ ∃ p, f p = sInf (Set.range f) := by
  constructor
  · intro ht hn
    obtain ⟨p, hp⟩ := hn
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1
      (bounded_of_proximal_minimizer P hproper hconvex hp)
    obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.1 ht) (R + 1)).exists
    have hbound := hR (P.x n) ⟨n, rfl⟩
    linarith
  · intro hnone
    apply Filter.tendsto_atTop.2
    intro R
    by_contra hR
    have hfreq : ∃ᶠ n in Filter.atTop, ‖P.x n‖ < R := by
      simpa only [not_le] using Filter.not_eventually.mp hR
    obtain ⟨φ, hφ, hφR⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hbounded : Bornology.IsBounded (Set.range (P.x ∘ φ)) := by
      refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact (hφR n).le
    have hobj := proximal_values_tendsto_sInf_local P hproper hconvex hσ
    exact hnone (minimizer_of_bounded_minimizing_trajectory f hproper hclosed hconvex
      (P.x ∘ φ) hbounded (hobj.comp hφ.tendsto_atTop))

end Guler1991
