import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.WeakClosed
import Foundation.Convex.ProximalOperator
import Mathlib

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

open scoped Pointwise

/-- The unique proximal minimizer predicate for a proper lsc convex extended-real function. -/
def IsExtendedProximalPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (lam : ℝ) (x z : H) : Prop :=
  ∀ w, (lam : EReal) * u z + (‖x - z‖ ^ 2 / 2 : ℝ) ≤
    (lam : EReal) * u w + (‖x - w‖ ^ 2 / 2 : ℝ)

/-- The weak-compactness direct method, stated for an objective whose lower
levels are closed and convex. -/
private theorem exists_isMinOn_of_bounded_closed_convex_level
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (g : H → EReal) {C : Set H}
    (hCne : C.Nonempty) (hCbdd : Bornology.IsBounded C) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C)
    (hlevel_closed : ∀ r : EReal, IsClosed {x : H | g x ≤ r})
    (hlevel_conv : ∀ r : EReal, Convex ℝ {x : H | g x ≤ r}) :
    ∃ p ∈ C, IsMinOn g C p := by
  let e := toWeakSpace ℝ H
  let gW : WeakSpace ℝ H → EReal := fun w => g (e.symm w)
  have hgW_lsc : LowerSemicontinuous gW := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    have hpre : gW ⁻¹' Set.Iic r = e '' {x : H | g x ≤ r} := by
      ext w
      constructor
      · intro hw
        refine ⟨e.symm w, hw, ?_⟩
        simp [e]
      · rintro ⟨x, hx, rfl⟩
        simpa [gW, e] using hx
    rw [hpre]
    exact (isClosed_iff_weak_image_isClosed_of_convex (hlevel_conv r)).1 (hlevel_closed r)
  let W : Set (WeakSpace ℝ H) := e '' C
  have hWcompact : IsCompact W := by
    simpa [W, e] using
      weaklyCompact_of_bounded_closed_convex (C := C) hCbdd hCclosed hCconv
  have hWne : W.Nonempty := by
    rcases hCne with ⟨x, hx⟩
    exact ⟨e x, ⟨x, hx, rfl⟩⟩
  rcases (hgW_lsc.lowerSemicontinuousOn W).exists_isMinOn hWne hWcompact with
    ⟨w, hwW, hwmin⟩
  rcases hwW with ⟨p, hpC, hpw⟩
  refine ⟨p, hpC, ?_⟩
  rw [isMinOn_iff] at hwmin ⊢
  intro y hyC
  have hyW : e y ∈ W := ⟨y, hyC, rfl⟩
  have h := hwmin (e y) hyW
  have hp_symm : e.symm w = p := by
    rw [← hpw]
    simp [e]
  simpa [gW, e, hp_symm] using h

/-- A minimizer of the extended-real proximal objective satisfies its supporting
inequality.  This local bridge supplies the reverse resolvent inclusion. -/
private theorem extended_proximal_residual_mem_subgradient_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (hproper : ERealFunction.IsProper u)
    (hconv : Convex ℝ (ERealFunction.epigraph u)) {lam : ℝ} (hlam : 0 < lam)
    (x w : H) (hmin : IsExtendedProximalPoint u lam x w) :
    lam⁻¹ • (x - w) ∈ subdifferential u w := by
  change ∀ y, (inner ℝ (y - w) (lam⁻¹ • (x - w)) : EReal) + u w ≤ u y
  simp only [add_comm _ (u w)]
  intro y
  have hw_top : u w ≠ ⊤ := by
    rcases hproper.2 with ⟨q, hq⟩
    have hq_top : u q ≠ ⊤ := ne_of_lt ((ERealFunction.mem_dom_iff u q).mp hq)
    intro htop
    have hbad := hmin q
    rw [htop, EReal.mul_top_of_pos (by exact_mod_cast hlam),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hbad
    exact (not_le_of_gt (EReal.add_lt_top
      ((EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hq_top⟩)
      (EReal.coe_ne_top _))) hbad
  by_cases hy_top : u y = ⊤
  · rw [hy_top]
    exact le_top
  by_contra h
  push Not at h
  let d : H := y - w
  let gap : ℝ := (u w).toReal + inner ℝ (lam⁻¹ • (x - w)) d - (u y).toReal
  have hgap : 0 < gap := by
    dsimp [gap, d]
    rw [← EReal.coe_toReal hy_top (hproper.1 y),
      ← EReal.coe_toReal hw_top (hproper.1 w)] at h
    have h' : (u y).toReal < (u w).toReal +
        inner ℝ (y - w) (lam⁻¹ • (x - w)) := by
      exact_mod_cast h
    rw [real_inner_comm] at h'
    linarith
  let C : ℝ := ‖d‖ ^ 2 / (2 * lam)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sq_nonneg _) (by positivity)
  let r : ℝ := gap / (2 * (C + gap))
  have hden : 0 < 2 * (C + gap) := by positivity
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos hgap hden
  have hr_lt_one : r < 1 := by
    have hr_le_half : r ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      dsimp [r]
      nlinarith [hC]
    linarith
  have h1r_nonneg : 0 ≤ 1 - r := sub_nonneg.mpr (le_of_lt hr_lt_one)
  have hrC_lt_gap : r * C < gap := by
    have hr_eq : r * (2 * (C + gap)) = gap := by
      dsimp [r]
      field_simp
    nlinarith [hC, hgap, hr]
  have hw_epi : (w, (u w).toReal) ∈ ERealFunction.epigraph u := EReal.le_coe_toReal hw_top
  have hy_epi : (y, (u y).toReal) ∈ ERealFunction.epigraph u := EReal.le_coe_toReal hy_top
  have hconv_pair := hconv hw_epi hy_epi h1r_nonneg (le_of_lt hr) (by ring)
  have hconv' : u ((1 - r) • w + r • y) ≤
      ((↑(1 - r) : EReal) * u w + (↑r : EReal) * u y) := by
    rw [ERealFunction.mem_epigraph_iff] at hconv_pair
    calc
      u ((1 - r) • w + r • y) ≤ ↑((1 - r) * (u w).toReal + r * (u y).toReal) := by
        simpa [Prod.smul_mk] using hconv_pair
      _ = (↑(1 - r) : EReal) * u w + (↑r : EReal) * u y := by
        rw [← EReal.coe_toReal hw_top (hproper.1 w),
          ← EReal.coe_toReal hy_top (hproper.1 y)]
        push_cast
        simp
  have hmin' := hmin ((1 - r) • w + r • y)
  have hscaled := mul_le_mul_of_nonneg_left hconv'
    (show (0 : EReal) ≤ (lam : EReal) by exact_mod_cast hlam.le)
  rw [EReal.left_distrib_of_nonneg_of_ne_top
    (show (0 : EReal) ≤ (lam : EReal) by exact_mod_cast hlam.le) (EReal.coe_ne_top lam)] at hscaled
  rw [← EReal.left_distrib_of_nonneg_of_ne_top
    (show (0 : EReal) ≤ (lam : EReal) by exact_mod_cast hlam.le) (EReal.coe_ne_top lam)] at hscaled
  have hcombE : (lam : EReal) * u w + (‖x - w‖ ^ 2 / 2 : ℝ) ≤
      (lam : EReal) * ((↑(1 - r) : EReal) * u w + (↑r : EReal) * u y) +
        (‖x - ((1 - r) • w + r • y)‖ ^ 2 / 2 : ℝ) :=
    hmin'.trans (add_le_add_left hscaled _)
  have hcomb : lam * (u w).toReal + ‖x - w‖ ^ 2 / 2 ≤
      lam * ((1 - r) * (u w).toReal + r * (u y).toReal) +
        ‖x - ((1 - r) • w + r • y)‖ ^ 2 / 2 := by
    have hprod_w_top : (↑(1 - r) : EReal) * u w ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (by exact_mod_cast h1r_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hw_top⟩
    have hprod_y_top : (↑r : EReal) * u y ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hy_top⟩
    have hprod_w_bot : (↑(1 - r) : EReal) * u w ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.1 w), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast h1r_nonneg)⟩
    have hprod_y_bot : (↑r : EReal) * u y ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.1 y), Or.inl (EReal.coe_ne_top _), Or.inl (by positivity)⟩
    have hsum_top := EReal.add_ne_top hprod_w_top hprod_y_top
    have hsum_bot := EReal.add_ne_bot_iff.mpr ⟨hprod_w_bot, hprod_y_bot⟩
    have hmul_top : (lam : EReal) * ((↑(1-r) : EReal) * u w + (↑r : EReal) * u y) ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hsum_top⟩
    have hmul_bot : (lam : EReal) * ((↑(1-r) : EReal) * u w + (↑r : EReal) * u y) ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hsum_bot, Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast hlam.le)⟩
    have hleft_top : (lam : EReal) * u w ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast hlam.le), Or.inl (EReal.coe_ne_top _), Or.inr hw_top⟩
    have hleft_bot : (lam : EReal) * u w ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 w), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast hlam.le)⟩
    have hh := EReal.toReal_le_toReal hcombE
      (EReal.add_ne_bot_iff.mpr ⟨hleft_bot, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hmul_top (EReal.coe_ne_top _))
    rw [EReal.toReal_add hleft_top hleft_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hh
    rw [EReal.toReal_add hmul_top hmul_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hh
    simp only [EReal.toReal_mul] at hh
    rw [EReal.toReal_add hprod_w_top hprod_w_bot hprod_y_top hprod_y_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hh
    norm_num at hh
    exact hh
  have hsegment : x - ((1 - r) • w + r • y) = (x - w) - r • d := by
    dsimp [d]
    module
  have hnorm : ‖x - ((1 - r) • w + r • y)‖ ^ 2 =
      ‖x - w‖ ^ 2 - 2 * r * inner ℝ (x - w) d + r ^ 2 * ‖d‖ ^ 2 := by
    rw [hsegment, norm_sub_sq_real, inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    ring
  have hlinear : inner ℝ (lam⁻¹ • (x - w)) d = inner ℝ (x - w) d / lam := by
    rw [inner_smul_left, div_eq_mul_inv, starRingEnd_apply, star_trivial]
    ring
  have hdescent : 0 ≤ -gap + r * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    field_simp [ne_of_gt hlam] at hcomb ⊢
    nlinarith
  linarith

/-- A proximal point exists uniquely for every positive parameter. -/
theorem extended_proximal_exists_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (u : H → EReal) (hproper : ERealFunction.IsProper u) (hlsc : LowerSemicontinuous u)
    (hconv : Convex ℝ (ERealFunction.epigraph u)) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    ∃! z, IsExtendedProximalPoint u lam x z := by
  let f := properIoi u hproper
  let scale : PosReal := ⟨lam, hlam⟩
  have hf : f ∈ Γ₀(H) :=
    properIoi_mem_gammaZero_of_mem_gamma hproper
      ⟨isConvex_of_convex_epigraph hproper hconv, hlsc⟩
  have hpoint (z : H) :
      z ∈ proximalPoints (scale • f) x ↔ IsExtendedProximalPoint u lam x z := by
    rw [proximalPoints, ERealFunction.mem_argmin_iff, isMinOn_univ_iff]
    simp only [proximalObjective, posReal_smul_apply, f, scale, IsExtendedProximalPoint,
      div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ)⁻¹)]
  obtain ⟨z, hz, huniq⟩ := hasUniqueProxPoint_of_mem_gammaZero (smul_mem_gammaZero f hf scale) x
  exact ⟨z, (hpoint z).mp hz, fun w hw => huniq w ((hpoint w).mpr hw)⟩

/-- Proximal optimality inclusion for a proper extended-real convex function. -/
theorem extended_proximal_optimality_iff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (hproper : ERealFunction.IsProper u)
    (hconv : Convex ℝ (ERealFunction.epigraph u)) {lam : ℝ} (hlam : 0 < lam) (x z : H) :
    IsExtendedProximalPoint u lam x z ↔ ∃ p ∈ subdifferential u z, x = z + lam • p := by
  constructor
  · intro hz
    refine ⟨lam⁻¹ • (x - z), extended_proximal_residual_mem_subgradient_local u hproper hconv
      hlam x z hz, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
    abel
  · rintro ⟨p, hp, hx⟩
    intro w
    have hsub : u z + (inner ℝ (w - z) p : EReal) ≤ u w := by
      simpa only [add_comm (u z)] using hp w
    have hscaled : (lam : EReal) * u z + (lam * inner ℝ (w - z) p : ℝ) ≤
        (lam : EReal) * u w := by
      have h := mul_le_mul_of_nonneg_left hsub (show (0 : EReal) ≤ (lam : EReal) by
        exact_mod_cast hlam.le)
      rw [EReal.left_distrib_of_nonneg_of_ne_top (show (0 : EReal) ≤ (lam : EReal) by
        exact_mod_cast hlam.le) (EReal.coe_ne_top lam)] at h
      simpa only [EReal.coe_mul] using h
    have hnorm : ‖z + lam • p - w‖ ^ 2 =
        lam ^ 2 * ‖p‖ ^ 2 - 2 * lam * inner ℝ (w - z) p + ‖w - z‖ ^ 2 := by
      rw [show z + lam • p - w = lam • p - (w - z) by module, norm_sub_sq_real,
        real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      rw [real_inner_comm p (w - z)]
      ring
    have hzero : (0 : ℝ) ≤ ‖w - z‖ ^ 2 := sq_nonneg _
    have hquad : (lam ^ 2 * ‖p‖ ^ 2 / 2 : ℝ) ≤
        lam * inner ℝ (w - z) p + ‖z + lam • p - w‖ ^ 2 / 2 := by
      rw [hnorm]
      nlinarith
    have hqz : ‖z + lam • p - z‖ ^ 2 / 2 = lam ^ 2 * ‖p‖ ^ 2 / 2 := by
      rw [show z + lam • p - z = lam • p by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hlam]
      ring
    have hquadE : ((lam ^ 2 * ‖p‖ ^ 2 / 2 : ℝ) : EReal) ≤
        (lam * inner ℝ (w - z) p : ℝ) + (‖z + lam • p - w‖ ^ 2 / 2 : ℝ) := by
      rw [← EReal.coe_add]
      exact_mod_cast hquad
    have hfirst := add_le_add_left hquadE ((lam : EReal) * u z)
    have hsecond := add_le_add_right hscaled (‖z + lam • p - w‖ ^ 2 / 2 : ℝ)
    have hmain : (lam : EReal) * u z + (lam ^ 2 * ‖p‖ ^ 2 / 2 : ℝ) ≤
        (lam : EReal) * u w + (‖z + lam • p - w‖ ^ 2 / 2 : ℝ) := by
      calc
        (lam : EReal) * u z + (lam ^ 2 * ‖p‖ ^ 2 / 2 : ℝ) ≤
            (lam : EReal) * u z + (lam * inner ℝ (w - z) p : ℝ) +
              (‖z + lam • p - w‖ ^ 2 / 2 : ℝ) := by
                convert hfirst using 1 <;> ac_rfl
        _ ≤ (lam : EReal) * u w + (‖z + lam • p - w‖ ^ 2 / 2 : ℝ) := by
              convert hsecond using 1 <;> ac_rfl
    have hsq : (lam * ‖p‖) ^ 2 = lam ^ 2 * ‖p‖ ^ 2 := by ring
    simpa [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hlam, hsq] using hmain

/-- `z` is a proximal point of `u` at `x` with parameter `lam`. -/
def IsProximalPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → ℝ) (lam : ℝ) (x z : H) : Prop :=
  ∀ w, lam * u z + ‖x - z‖ ^ 2 / 2 ≤ lam * u w + ‖x - w‖ ^ 2 / 2

/-- A map realizing the proximal point of `u` at every positive parameter. -/
def IsProximalMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → ℝ) (prox : ℝ → H → H) : Prop :=
  ∀ lam x, 0 < lam → IsProximalPoint u lam x (prox lam x)

private theorem ge_of_ge_sub_mul_forall_pos {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → A ≥ B - t * C) : A ≥ B := by
  by_contra hAB
  have hBA : 0 < B - A := sub_pos.mpr (lt_of_not_ge hAB)
  let t : ℝ := min (1 / 2) ((B - A) / (2 * (C + 1)))
  have hC1 : 0 < C + 1 := by linarith
  have ht_pos : 0 < t := by
    dsimp [t]
    positivity
  have ht_le_one : t ≤ 1 := by
    dsimp [t]
    exact le_trans (min_le_left _ _) (by norm_num)
  have ht_bound : t * C < B - A := by
    have ht_le : t ≤ (B - A) / (2 * (C + 1)) := min_le_right _ _
    have hnonneg : 0 ≤ t := le_of_lt ht_pos
    calc
      t * C ≤ t * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hnonneg
      _ ≤ ((B - A) / (2 * (C + 1))) * (C + 1) :=
        mul_le_mul_of_nonneg_right ht_le (by linarith)
      _ = (B - A) / 2 := by field_simp
      _ < B - A := by linarith
  have hmain := h t ht_pos ht_le_one
  linarith

private theorem prox_minimizer_subgradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : H → ℝ) (hconv : ConvexOn ℝ Set.univ u)
    {lam : ℝ} (hlam : 0 < lam) (x z : H) (hz : IsProximalPoint u lam x z) :
    lam⁻¹ • (x - z) ∈ subdifferential u z := by
  change ∀ w : H, (⟪w - z, lam⁻¹ • (x - z)⟫_ℝ : EReal) + (u z : EReal) ≤ (u w : EReal)
  intro w
  norm_cast
  let d : H := w - z
  have hsegment : ∀ t : ℝ, 0 < t → t ≤ 1 →
      u w - u z ≥ lam⁻¹ * inner ℝ (x - z) d - (t / (2 * lam)) * ‖d‖ ^ 2 := by
    intro t ht ht1
    have hcv := hconv.2 (Set.mem_univ z) (Set.mem_univ w)
      (sub_nonneg.mpr ht1) (le_of_lt ht) (by ring)
    have hcv' : u (z + t • d) ≤ (1 - t) * u z + t * u w := by
      rw [show z + t • d = (1 - t) • z + t • w by dsimp [d]; module]
      simpa [smul_eq_mul] using hcv
    have hmin := hz (z + t • d)
    have hnorm : ‖x - (z + t • d)‖ ^ 2 =
        ‖x - z‖ ^ 2 - 2 * t * inner ℝ (x - z) d + t ^ 2 * ‖d‖ ^ 2 := by
      rw [show x - (z + t • d) = (x - z) - t • d by module, norm_sub_sq_real,
        real_inner_smul_right, norm_smul]
      rw [Real.norm_eq_abs, abs_of_pos ht]
      ring
    rw [hnorm] at hmin
    have hlt : 0 < lam * t := mul_pos hlam ht
    field_simp [ne_of_gt hlam] at *
    nlinarith
  have hC : 0 ≤ ‖d‖ ^ 2 / (2 * lam) := by positivity
  have hsegment' : ∀ t : ℝ, 0 < t → t ≤ 1 →
      u w - u z ≥ lam⁻¹ * inner ℝ (x - z) d - t * (‖d‖ ^ 2 / (2 * lam)) := by
    intro t ht ht1
    have hs := hsegment t ht ht1
    convert hs using 1
    field_simp [ne_of_gt hlam]
  have hlim := ge_of_ge_sub_mul_forall_pos hC hsegment'
  rw [real_inner_comm, real_inner_smul_left]
  dsimp [d] at hlim
  nlinarith

/-- Proximal optimality inclusion for a convex subdifferential. -/
theorem proximal_optimality_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → ℝ) (hconv : ConvexOn ℝ Set.univ u)
    {lam : ℝ} (hlam : 0 < lam) (x z : H) :
    IsProximalPoint u lam x z ↔ ∃ p ∈ subdifferential u z, x = z + lam • p := by
  constructor
  · intro hz
    refine ⟨lam⁻¹ • (x - z), prox_minimizer_subgradient u hconv hlam x z hz, ?_⟩
    calc
      x = z + (x - z) := by abel
      _ = z + lam • (lam⁻¹ • (x - z)) := by
        rw [smul_smul]
        congr 1
        field_simp
        simp
  · rintro ⟨p, hp, hx⟩
    change ∀ w : H, lam * u z + ‖x - z‖ ^ 2 / 2 ≤ lam * u w + ‖x - w‖ ^ 2 / 2
    intro w
    change ∀ y : H, (⟪y - z, p⟫_ℝ : EReal) + (u z : EReal) ≤ (u y : EReal) at hp
    norm_cast at hp
    have hsub := hp w
    rw [real_inner_comm] at hsub
    have hscaled : lam * u z + lam * inner ℝ p (w - z) ≤ lam * u w := by
      nlinarith [mul_le_mul_of_nonneg_left hsub (le_of_lt hlam)]
    have hnorm : ‖z + lam • p - w‖ ^ 2 =
        lam ^ 2 * ‖p‖ ^ 2 - 2 * lam * inner ℝ p (w - z) + ‖w - z‖ ^ 2 := by
      rw [show z + lam • p - w = lam • p - (w - z) by module, norm_sub_sq_real,
        real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      ring
    rw [hx]
    have hzero : 0 ≤ ‖w - z‖ ^ 2 := sq_nonneg _
    rw [show z + lam • p - z = lam • p by module, norm_smul, Real.norm_eq_abs, abs_of_pos hlam,
      hnorm]
    nlinarith

end Attouch2019
