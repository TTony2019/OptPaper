import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_9
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_3
import Foundation.Convex.FenchelRockafellar
import Mathlib

namespace ERealFunction

open scoped InnerProductSpace Pointwise

private theorem composite_subdifferential_split
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f g : H → Set.Ioi (⊥ : EReal))
    (hf : f ∈ Γ₀(H)) (hg : g ∈ Γ₀(H))
    (hcone : Set.cone (effectiveDomain f - effectiveDomain g) =
      ((Submodule.span ℝ (effectiveDomain f - effectiveDomain g)).topologicalClosure : Set H))
    (x w : H) (hfx : (f x : EReal) ≠ ⊤) (hgx : (g x : EReal) ≠ ⊤)
    (hw : w ∈ subdifferential (f + g) x) :
    ∃ p ∈ subdifferential f x, ∃ q ∈ subdifferential g x, p + q = w := by
  have hfp := isProper_of_mem_gammaZero hf
  have hgp := isProper_of_mem_gammaZero hg
  have hdom : (effectiveDomain (f + g)).Nonempty := by
    refine ⟨x, (mem_effectiveDomain_pointwiseAdd_iff f g x).2 ⟨?_, ?_⟩⟩
    · exact mem_effectiveDomain_iff.mpr (lt_of_le_of_ne le_top hfx)
    · exact mem_effectiveDomain_iff.mpr (lt_of_le_of_ne le_top hgx)
  obtain ⟨p, hp⟩ := attouchBrezis_split_attainment f g hf hg hcone w
  let q := w - p
  have hpq : p + q = w := by dsimp [q]; abel
  let fp := f.asEReal∗ p
  let gq := g.asEReal∗ q
  have hpbot : fp ≠ ⊥ := conjugate_ne_bot_of_isProper hfp _
  have hqbot : gq ≠ ⊥ := conjugate_ne_bot_of_isProper hgp _
  have hfy := (mem_subdifferential_iff_fenchel_young_eq (f + g) hdom x w).1 hw
  change ((f + g) x : EReal) + (f + g).asEReal∗ w = (inner ℝ x w : EReal) at hfy
  rw [hp] at hfy
  change (f x : EReal) + (g x : EReal) + (fp + gq) = (inner ℝ x w : EReal) at hfy
  have hfnebot := (hfp.1 x : (f x : EReal) ≠ ⊥)
  have hgnebot := (hgp.1 x : (g x : EReal) ≠ ⊥)
  have hfgnebot : (f x : EReal) + (g x : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hfnebot, hgnebot⟩
  have hptop : fp ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_of_ne_bot hqbot, EReal.add_top_of_ne_bot hfgnebot] at hfy
    exact (EReal.coe_ne_top _).symm hfy
  have hqtop : gq ≠ ⊤ := by
    intro htop
    rw [htop, EReal.add_top_of_ne_bot hpbot, EReal.add_top_of_ne_bot hfgnebot] at hfy
    exact (EReal.coe_ne_top _).symm hfy
  have h1 := fenchel_young_inequality hfp x p
  have h2 := fenchel_young_inequality hgp x q
  change (inner ℝ x p : EReal) ≤ (f x : EReal) + fp at h1
  change (inner ℝ x q : EReal) ≤ (g x : EReal) + gq at h2
  rw [← EReal.coe_toReal hfx hfnebot, ← EReal.coe_toReal hgx hgnebot,
    ← EReal.coe_toReal hptop hpbot, ← EReal.coe_toReal hqtop hqbot] at hfy
  rw [← EReal.coe_toReal hfx hfnebot, ← EReal.coe_toReal hptop hpbot] at h1
  rw [← EReal.coe_toReal hgx hgnebot, ← EReal.coe_toReal hqtop hqbot] at h2
  norm_cast at hfy h1 h2
  have hinner : inner ℝ x p + inner ℝ x q = inner ℝ x w := by
    rw [← inner_add_right, hpq]
  refine ⟨p, (mem_subdifferential_iff_fenchel_young_eq f hf.2.nonempty x p).2 ?_,
    q, (mem_subdifferential_iff_fenchel_young_eq g hg.2.nonempty x q).2 ?_, hpq⟩
  · change (f x : EReal) + fp = (inner ℝ x p : EReal)
    rw [← EReal.coe_toReal hfx hfnebot, ← EReal.coe_toReal hptop hpbot, ← EReal.coe_add]
    congr 1
    linarith
  · change (g x : EReal) + gq = (inner ℝ x q : EReal)
    rw [← EReal.coe_toReal hgx hgnebot, ← EReal.coe_toReal hqtop hqbot, ← EReal.coe_add]
    congr 1
    linarith

end ERealFunction

namespace Attouch2019

open Filter ERealFunction
open scoped InnerProductSpace Pointwise

private noncomputable def translatedComposite {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a : H) (h : ℝ) (u : H) : EReal :=
  (φ u : EReal) + ((h⁻¹ : ℝ) : EReal) * g (a + h • u)

private theorem composite_eq_coe_of_finite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a : H) (h : ℝ) (u : H)
    (hg : IsProper g) (hu : g (a + h • u) ≠ ⊤) :
    translatedComposite φ g a h u = ((φ u + h⁻¹ * (g (a + h • u)).toReal : ℝ) : EReal) := by
  unfold translatedComposite
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_toReal hu (hg.1 _)]

private theorem composite_finite_of_finite
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a : H) (h : ℝ) (u : H)
    (hh : 0 < h) (hval : translatedComposite φ g a h u ≠ ⊤) :
    g (a + h • u) ≠ ⊤ := by
  intro hu
  apply hval
  unfold translatedComposite
  rw [hu, EReal.coe_mul_top_of_pos (inv_pos.mpr hh), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private theorem composite_proper
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a : H) (h : ℝ)
    (hh : 0 < h) (hg : IsProper g) : IsProper (translatedComposite φ g a h) := by
  constructor
  · intro u
    apply EReal.add_ne_bot_iff.mpr
    refine ⟨EReal.coe_ne_bot _, (EReal.mul_ne_bot _ _).mpr ?_⟩
    exact ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hg.1 _),
      Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr (inv_nonneg.mpr hh.le))⟩
  · obtain ⟨x, hx⟩ := hg.2
    let u := h⁻¹ • (x - a)
    have heq : a + h • u = x := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    have hxfin : g (a + h • u) ≠ ⊤ := by
      rw [heq]
      exact ((mem_dom_iff g x).mp hx).ne
    refine ⟨u, (mem_dom_iff _ _).mpr ?_⟩
    rw [composite_eq_coe_of_finite φ g a h u hg hxfin]
    exact EReal.coe_lt_top _

private theorem composite_convex_epigraph
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a : H) (h : ℝ)
    (hh : 0 < h) (hg : IsProper g) (hφ : ConvexOn ℝ Set.univ φ)
    (hgc : Convex ℝ (ERealFunction.epigraph g)) :
    Convex ℝ (ERealFunction.epigraph (translatedComposite φ g a h)) := by
  intro x hx y hy θ κ hθ hκ hsum
  rcases x with ⟨u, ru⟩
  rcases y with ⟨v, rv⟩
  rw [mem_epigraph_iff] at hx hy
  have hfu := composite_finite_of_finite φ g a h u hh (hx.trans_lt (EReal.coe_lt_top _)).ne
  have hfv := composite_finite_of_finite φ g a h v hh (hy.trans_lt (EReal.coe_lt_top _)).ne
  let xu := a + h • u
  let xv := a + h • v
  let q := θ • u + κ • v
  let gu := (g xu).toReal
  let gv := (g xv).toReal
  have hgu : (xu, gu) ∈ ERealFunction.epigraph g :=
    (mem_epigraph_iff _ _ _).mpr (EReal.le_coe_toReal hfu)
  have hgv : (xv, gv) ∈ ERealFunction.epigraph g :=
    (mem_epigraph_iff _ _ _).mpr (EReal.le_coe_toReal hfv)
  have hw : θ • xu + κ • xv = a + h • q := by
    dsimp [xu, xv, q]
    simp only [smul_add, smul_smul]
    calc
      _ = (θ + κ) • a + ((h * θ) • u + (h * κ) • v) := by module
      _ = _ := by rw [hsum, one_smul]
  have hepi := hgc hgu hgv hθ hκ hsum
  have hbound : g (a + h • q) ≤ ((θ * gu + κ * gv : ℝ) : EReal) := by
    rw [← hw]
    exact (mem_epigraph_iff _ _ _).mp hepi
  have hfq : g (a + h • q) ≠ ⊤ := (hbound.trans_lt (EReal.coe_lt_top _)).ne
  have hreal : (g (a + h • q)).toReal ≤ θ * gu + κ * gv := by
    rw [← EReal.coe_toReal hfq (hg.1 _)] at hbound
    exact EReal.coe_le_coe_iff.mp hbound
  have hφq : φ q ≤ θ * φ u + κ * φ v :=
    hφ.2 (Set.mem_univ u) (Set.mem_univ v) hθ hκ hsum
  rw [composite_eq_coe_of_finite φ g a h u hg hfu] at hx
  rw [composite_eq_coe_of_finite φ g a h v hg hfv] at hy
  norm_cast at hx hy
  change (q, θ * ru + κ * rv) ∈ ERealFunction.epigraph (translatedComposite φ g a h)
  rw [mem_epigraph_iff, composite_eq_coe_of_finite φ g a h q hg hfq]
  apply EReal.coe_le_coe_iff.mpr
  have hg' := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hh.le)
  have hx' := mul_le_mul_of_nonneg_left hx hθ
  have hy' := mul_le_mul_of_nonneg_left hy hκ
  change φ u + h⁻¹ * gu ≤ ru at hx
  change φ v + h⁻¹ * gv ≤ rv at hy
  change θ * (φ u + h⁻¹ * gu) ≤ θ * ru at hx'
  change κ * (φ v + h⁻¹ * gv) ≤ κ * rv at hy'
  linarith


private theorem composite_subgradient_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (a u b : H) (h γ : ℝ)
    (hh : 0 < h) (hγ : 0 < γ) (hg : IsProper g)
    (hφ : ConvexOn ℝ Set.univ φ) (hgc : Convex ℝ (ERealFunction.epigraph g))
    (v : H)
    (hprox : IsExtendedProximalPoint (translatedComposite φ g a h)
      (h / (1 + h * γ)) ((1 + h * γ)⁻¹ • u - (h / (1 + h * γ)) • b) v) :
    g (a + h • v) ≠ ⊤ ∧ ∃ w ∈ subdifferential (translatedComposite φ g a h) v,
      h⁻¹ • (v - u) + γ • v + w + b = 0 := by
  let lam := h / (1 + h * γ)
  let q := (1 + h * γ)⁻¹ • u - lam • b
  let F := translatedComposite φ g a h
  have hden : 0 < 1 + h * γ := by positivity
  have hlam : 0 < lam := div_pos hh hden
  have hproper : IsProper F := composite_proper φ g a h hh hg
  have hc : Convex ℝ (ERealFunction.epigraph F) := composite_convex_epigraph φ g a h hh hg hφ hgc
  have hF : F v ≠ ⊤ := by
    intro htop
    obtain ⟨z, hz⟩ := hproper.2
    have hzfin := ((mem_dom_iff F z).mp hz).ne
    have hs := hprox z
    change (lam : EReal) * F v + (‖q - v‖ ^ 2 / 2 : ℝ) ≤
      (lam : EReal) * F z + (‖q - z‖ ^ 2 / 2 : ℝ) at hs
    rw [htop, EReal.coe_mul_top_of_pos hlam, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      ← EReal.coe_toReal hzfin (hproper.1 z), ← EReal.coe_mul, ← EReal.coe_add] at hs
    exact (not_le_of_gt (EReal.coe_lt_top _)) hs
  obtain ⟨w, hw, heq⟩ := (extended_proximal_optimality_iff F hproper hc hlam q v).1 hprox
  refine ⟨composite_finite_of_finite φ g a h v hh hF, w, hw, ?_⟩
  have heqzero : q - v - lam • w = 0 := by rw [heq]; abel
  have hformula :
      h⁻¹ • (v - u) + γ • v + w + b =
        -((1 + h * γ) / h) • (q - v - lam • w) := by
    apply (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr hh.ne')).mp
    dsimp [q, lam]
    simp only [smul_sub, smul_add, smul_smul]
    field_simp [hh.ne', hden.ne']
    module
  rw [hformula, heqzero, smul_zero]

private theorem composite_energy_comparison
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (h r : ℝ) (a v w : H)
    (hg : IsProper g) (hφ0 : φ 0 = 0) (hfric : r * ‖v‖ ≤ φ v)
    (ha : g a ≠ ⊤) (hv : g (a + h • v) ≠ ⊤)
    (hw : w ∈ subdifferential (translatedComposite φ g a h) v) :
    r * ‖v‖ + h⁻¹ * ((g (a + h • v)).toReal - (g a).toReal) ≤ inner ℝ w v := by
  have htest := hw 0
  change (inner ℝ (0 - v) w : EReal) + translatedComposite φ g a h v ≤
    translatedComposite φ g a h 0 at htest
  have ha0 : g (a + h • (0 : H)) ≠ ⊤ := by simpa using ha
  rw [composite_eq_coe_of_finite φ g a _ v hg hv,
    composite_eq_coe_of_finite φ g a _ 0 hg ha0, ← EReal.coe_add] at htest
  have hr := EReal.coe_le_coe_iff.mp htest
  simp only [zero_sub, inner_neg_left, hφ0, smul_zero, add_zero] at hr
  rw [real_inner_comm w v] at hr
  linarith



open scoped InnerProductSpace
open Filter

/-- Energy loss from the composite subgradient inequality at zero.
The test at zero uses the sum subgradient directly. -/
private theorem composite_energy_drop
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f G : H → ℝ) (grad : H → H) (L h γ r : ℝ) (x₀ x₁ u v w : H)
    (hh : 0 < h) (hLpos : 0 < L) (hstep : h ≤ 2 * γ / L)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L)
    (hx : x₁ - x₀ = h • v)
    (heq : h⁻¹ • (v - u) + γ • v + w + grad x₀ = 0)
    (hsub : r * ‖v‖ + h⁻¹ * (G x₁ - G x₀) ≤ inner ℝ w v) :
    ((1 / 2 : ℝ) * ‖v‖ ^ 2 + f x₁ + G x₁) -
      ((1 / 2 : ℝ) * ‖u‖ ^ 2 + f x₀ + G x₀) + r * ‖x₁ - x₀‖ ≤ 0 := by
  have hpair := congrArg (fun q : H => inner ℝ q v) heq
  change inner ℝ (h⁻¹ • (v - u) + γ • v + w + grad x₀) v = inner ℝ 0 v at hpair
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, real_inner_self_eq_norm_sq]
    at hpair
  have hscaled := congrArg (fun q : ℝ => h * q) hpair
  change h * (h⁻¹ * inner ℝ (v - u) v + γ * ‖v‖ ^ 2 +
    inner ℝ w v + inner ℝ (grad x₀) v) = h * 0 at hscaled
  have hpol : inner ℝ (v - u) v =
      (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖u‖ ^ 2 + ‖v - u‖ ^ 2) := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm v u]
    ring
  have hnorm : ‖x₁ - x₀‖ = h * ‖v‖ := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  have hdescent := descent_inequality f grad L hgrad hL x₀ x₁
  rw [hnorm, hx, real_inner_smul_right] at hdescent
  have hstep' : 0 ≤ 2 * γ - h * L :=
    sub_nonneg.mpr ((le_div_iff₀ hLpos).mp hstep)
  have hcoef : 0 ≤ h * γ - L / 2 * h ^ 2 := by
    nlinarith [mul_nonneg hh.le hstep']
  have hmain : (1 / 2 : ℝ) * (‖v‖ ^ 2 - ‖u‖ ^ 2 + ‖v - u‖ ^ 2) +
      h * γ * ‖v‖ ^ 2 + h * inner ℝ w v + h * inner ℝ (grad x₀) v = 0 := by
    rw [hpol] at hscaled
    field_simp [hh.ne'] at hscaled
    nlinarith
  have hsub' : h * (r * ‖v‖) + (G x₁ - G x₀) ≤ h * inner ℝ w v := by
    have hs := mul_le_mul_of_nonneg_left hsub hh.le
    rw [mul_add, ← mul_assoc h h⁻¹ (G x₁ - G x₀), mul_inv_cancel₀ hh.ne', one_mul] at hs
    exact hs
  rw [hnorm]
  nlinarith [hdescent, hmain, hsub', sq_nonneg ‖v - u‖,
    mul_nonneg hcoef (sq_nonneg ‖v‖)]


/-- A sequence with summable successive distances converges in a complete normed group. -/
private theorem tendsto_of_summable_successive_norm_local
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] (u : ℕ → H)
    (hu : Summable (fun n => ‖u (n + 1) - u n‖)) :
    ∃ xlim, Filter.Tendsto u Filter.atTop (nhds xlim) := by
  let d : ℕ → H := fun n => u (n + 1) - u n
  have hd : Summable d := by
    apply Summable.of_norm
    simpa [d] using hu
  refine ⟨u 0 + ∑' n, d n, ?_⟩
  have hsum (n : ℕ) : u n = u 0 + ∑ i ∈ Finset.range n, d i := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          u (n + 1) = (u (n + 1) - u n) + u n := (sub_add_cancel _ _).symm
          _ = u n + (u (n + 1) - u n) := add_comm _ _
          _ = u 0 + (∑ i ∈ Finset.range n, d i) + d n := by
            rw [← ih]
          _ = u 0 + ∑ i ∈ Finset.range (n + 1), d i := by
            rw [Finset.sum_range_succ, add_assoc]
  have hpartial : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (∑' n, d n)) := hd.hasSum.tendsto_sum_nat
  have ht : Filter.Tendsto (fun n => u 0 + ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (u 0 + ∑' n, d n)) := tendsto_const_nhds.add hpartial
  apply Filter.Tendsto.congr (f₁ := fun n => u 0 + ∑ i ∈ Finset.range n, d i)
    (f₂ := u) (fun n => (hsum n).symm) ht


/-- Finite length of the composite dynamics, proved directly from its proximal update. -/
private theorem composite_finite_length
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ f : H → ℝ) (g : H → EReal) (prox : ℕ → ℝ → H → H) (grad : H → H)
    (L h γ r m : ℝ) (x : ℕ → H)
    (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L) (hstep : h ≤ 2 * γ / L)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L)
    (hg : IsProper g) (hgc : Convex ℝ (ERealFunction.epigraph g))
    (hφ : ConvexOn ℝ Set.univ φ) (hφ0 : φ 0 = 0)
    (hr : 0 < r) (hfric : ∀ v, r * ‖v‖ ≤ φ v)
    (hm : ∀ y, (m : EReal) ≤ (f y : EReal) + g y)
    (halgo : IsIPGDFComposite φ f g prox grad h γ x) :
    (∀ k ≥ 2, g (x k) ≠ ⊤) ∧ Summable (fun k => ‖x (k + 1) - x k‖) ∧
      ∃ z, Filter.Tendsto x Filter.atTop (nhds z) := by
  let vel : ℕ → H := fun k => h⁻¹ • (x k - x (k - 1))
  let lam := h / (1 + h * γ)
  have hvel_step (k : ℕ) : h • vel (k + 1) = x (k + 1) - x k := by
    simp [vel, smul_smul, hh.ne']
  have hdisc (k : ℕ) (hk : 1 ≤ k) :
      g (x (k + 1)) ≠ ⊤ ∧
        ∃ w ∈ subdifferential (translatedComposite φ g (x k) h) (vel (k + 1)),
          h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + w + grad (x k) = 0 := by
    let q : H := (1 + h * γ)⁻¹ • vel k - lam • grad (x k)
    have hq : q = (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - lam • grad (x k) := by
      simp only [q, vel, smul_smul, mul_inv, mul_comm]
    have hrec : x (k + 1) = x k + h • prox k lam q := by
      rw [hq]
      exact (halgo.2 k hk).2.2
    have hrec' : x k + h • vel (k + 1) = x (k + 1) := by
      rw [hvel_step]
      abel
    have hp : prox k lam q = vel (k + 1) := by
      apply (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr hh.ne')).mp
      apply add_left_cancel (a := x k)
      exact hrec.symm.trans hrec'.symm
    have hprox : IsExtendedProximalPoint (translatedComposite φ g (x k) h) lam q (vel (k + 1)) := by
      rw [← hp]
      exact (halgo.2 k hk).1 q
    have HS := composite_subgradient_step φ g (x k) (vel k) (grad (x k)) h γ
      hh hγ hg hφ hgc (vel (k + 1)) hprox
    rwa [hrec'] at HS
  have hfinite (k : ℕ) (hk : 2 ≤ k) : g (x k) ≠ ⊤ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (hdisc k (by omega)).1
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖vel k‖ ^ 2 + f (x k) + (g (x k)).toReal - m
  have hnonneg (k : ℕ) (hk : 2 ≤ k) : 0 ≤ E k := by
    have hx := hm (x k)
    rw [← EReal.coe_toReal (hfinite k hk) (hg.1 _), ← EReal.coe_add] at hx
    have hb := EReal.coe_le_coe_iff.mp hx
    dsimp [E]
    linarith [sq_nonneg ‖vel k‖]
  have hdrop (k : ℕ) (hk : 2 ≤ k) :
      E (k + 1) - E k + r * ‖x (k + 1) - x k‖ ≤ 0 := by
    obtain ⟨hn, w, hw, heq⟩ := hdisc k (by omega)
    have hval : x k + h • vel (k + 1) = x (k + 1) := by rw [hvel_step]; abel
    have hn' : g (x k + h • vel (k + 1)) ≠ ⊤ := hval.symm ▸ hn
    have hcompare := composite_energy_comparison φ g h r (x k) (vel (k + 1)) w
      hg hφ0 (hfric _) (hfinite k hk) hn' hw
    rw [hval] at hcompare
    have hi := composite_energy_drop f (fun y => (g y).toReal) grad L h γ r
      (x k) (x (k + 1)) (vel k) (vel (k + 1)) w hh hLpos hstep hgrad hL
      (hvel_step k).symm heq hcompare
    dsimp [E]
    linarith
  have hb (n : ℕ) :
      r * (∑ i ∈ Finset.range n, ‖x (i + 2 + 1) - x (i + 2)‖) ≤ E 2 - E (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hd := hdrop (n + 2) (by omega)
      rw [Nat.succ_add]
      linarith
  have hsum : Summable (fun k => ‖x (k + 1) - x k‖) := by
    apply (summable_nat_add_iff 2).mp
    apply summable_of_sum_range_le (fun _ => norm_nonneg _) (c := E 2 / r)
    intro n
    apply (le_div_iff₀ hr).2
    rw [mul_comm]
    exact (hb n).trans (sub_le_self _ (hnonneg (n + 2) (by omega)))
  exact ⟨hfinite, hsum, tendsto_of_summable_successive_norm_local x hsum⟩



private theorem translated_composite_subgradient_split
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → ℝ) (g : H → EReal) (a v w : H) (h : ℝ) (hh : 0 < h)
    (hφ : ConvexOn ℝ Set.univ φ) (hφc : Continuous φ) (hg : IsProper g)
    (hgc : Convex ℝ (ERealFunction.epigraph g)) (hglsc : LowerSemicontinuous g)
    (hv : g (a + h • v) ≠ ⊤) (hw : w ∈ subdifferential (translatedComposite φ g a h) v) :
    ∃ p ∈ subdifferential φ v, ∃ q ∈ subdifferential g (a + h • v), p + q = w := by
  let G : H → EReal := fun u => g (a + h • u)
  let Gs : H → EReal := fun u => ((h⁻¹ : ℝ) : EReal) * G u
  let F : H → EReal := fun u => φ u
  have hGs_proper : IsProper Gs := by
    have heq : translatedComposite (fun _ : H => 0) g a h = Gs := by
      funext u
      simp [translatedComposite, Gs, G]
    rw [← heq]
    exact composite_proper (fun _ : H => 0) g a h hh hg
  have hG : G ∈ Γ(H) := by
    refine ⟨?_, hglsc.comp (continuous_const.add (continuous_const_smul h))⟩
    have hgc' := isConvex_of_convex_epigraph hg hgc
    intro u v' b hb₀ hb₁
    have heq : a + h • (b • u + (1 - b) • v') =
        b • (a + h • u) + (1 - b) • (a + h • v') := by
      simp only [smul_add, smul_smul]
      module
    change g (a + h • (b • u + (1 - b) • v')) ≤ _
    rw [heq]
    exact hgc' hb₀ hb₁
  have hF_proper : IsProper F := by
    refine ⟨fun _ => EReal.coe_ne_bot _, 0, (mem_dom_iff _ _).mpr (EReal.coe_lt_top _)⟩
  let f := properIoi F hF_proper
  let k := properIoi Gs hGs_proper
  have hf : f ∈ Γ₀(H) := by
    apply properIoi_mem_gammaZero_of_mem_gamma hF_proper
    refine ⟨?_, (continuous_coe_real_ereal.comp hφc).lowerSemicontinuous⟩
    intro x y b hb₀ hb₁
    have hb := hφ.2 (Set.mem_univ x) (Set.mem_univ y) hb₀
      (sub_nonneg.mpr hb₁) (by ring : b + (1 - b) = 1)
    change (φ (b • x + (1 - b) • y) : EReal) ≤
      (b : EReal) * (φ x : EReal) + ((1 : EReal) - (b : EReal)) * (φ y : EReal)
    rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.mpr hb
  have hk : k ∈ Γ₀(H) := properIoi_mem_gammaZero_of_mem_gamma hGs_proper
    (const_mul_mem_gamma_of_nonneg hG (inv_nonneg.mpr hh.le))
  have hdom_f : effectiveDomain f = Set.univ := by
    ext u
    simp only [mem_effectiveDomain_iff, Set.mem_univ, iff_true]
    exact EReal.coe_lt_top _
  have hdifference : effectiveDomain f - effectiveDomain k = Set.univ := by
    obtain ⟨y, hy⟩ := hk.2.nonempty
    rw [hdom_f]
    ext u
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    exact Set.mem_sub.mpr ⟨u + y, Set.mem_univ _, y, hy, add_sub_cancel_right _ _⟩
  have hcone : Set.cone (effectiveDomain f - effectiveDomain k) =
      ((Submodule.span ℝ (effectiveDomain f - effectiveDomain k)).topologicalClosure : Set H) := by
    rw [hdifference, Submodule.span_univ, Submodule.topologicalClosure_coe, Submodule.top_coe, closure_univ]
    exact Set.eq_univ_of_univ_subset ConvexCone.subset_hull
  have hkfinite : (k v : EReal) ≠ ⊤ := by
    change Gs v ≠ ⊤
    dsimp [Gs, G]
    rw [← EReal.coe_toReal hv (hg.1 _), ← EReal.coe_mul]
    exact EReal.coe_ne_top _
  have hw' : w ∈ subdifferential (f + k) v := hw
  obtain ⟨p, hp, q, hq, hpq⟩ := composite_subdifferential_split f k hf hk hcone v w
    (EReal.coe_ne_top _) hkfinite hw'
  refine ⟨p, hp, q, ?_, hpq⟩
  intro y
  by_cases hy : g y = ⊤
  · rw [hy]
    exact le_top
  let u := h⁻¹ • (y - a)
  have heq : a + h • u = y := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    abel
  have hq' := hq u
  change (inner ℝ (u - v) q : EReal) + Gs v ≤ Gs u at hq'
  dsimp only [Gs, G] at hq'
  rw [heq, ← EReal.coe_toReal hv (hg.1 _), ← EReal.coe_toReal hy (hg.1 _),
    ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hq'
  have hreal := EReal.coe_le_coe_iff.mp hq'
  have hmove : h • (u - v) = y - (a + h • v) := by
    rw [smul_sub]
    rw [show h • u = y - a from by rw [← heq]; abel]
    abel
  have hscaled := mul_le_mul_of_nonneg_left hreal hh.le
  rw [mul_add,
    ← real_inner_smul_left, hmove,
    ← mul_assoc h h⁻¹, ← mul_assoc h h⁻¹, mul_inv_cancel₀ hh.ne', one_mul, one_mul] at hscaled
  change (inner ℝ (y - (a + h • v)) q : EReal) + g (a + h • v) ≤ g y
  rw [← EReal.coe_toReal hv (hg.1 _), ← EReal.coe_toReal hy (hg.1 _), ← EReal.coe_add]
  exact EReal.coe_le_coe_iff.mpr hscaled


private theorem composite_subgradient_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (g : H → EReal) (h : ℝ) (a v w : ℕ → H) (z b : H)
    (hh : 0 < h) (hφ : Continuous φ) (hg : IsProper g) (hglsc : LowerSemicontinuous g)
    (ha : Tendsto a atTop (nhds z)) (hv : Tendsto v atTop (nhds 0))
    (hw : Tendsto w atTop (nhds b))
    (hsub : ∀ᶠ n in atTop, g (a n + h • v n) ≠ ⊤ ∧
      w n ∈ subdifferential (translatedComposite φ g (a n) h) (v n)) :
    g z ≠ ⊤ ∧ b ∈ subdifferential (translatedComposite φ g z h) 0 := by
  have hlim (y : H) (hy : g y ≠ ⊤) :
      g z ≤ (((g y).toReal + h * (φ (h⁻¹ • (y - z)) - φ 0 -
        inner ℝ (h⁻¹ • (y - z)) b)) : ℝ) := by
    let u : ℕ → H := fun n => h⁻¹ • (y - a n)
    let c : ℕ → ℝ := fun n => (g y).toReal +
      h * (φ (u n) - φ (v n) - inner ℝ (u n - v n) (w n))
    have hu : Tendsto u atTop (nhds (h⁻¹ • (y - z))) :=
      (tendsto_const_nhds.sub ha).const_smul _
    have hc : Tendsto c atTop (nhds ((g y).toReal +
        h * (φ (h⁻¹ • (y - z)) - φ 0 - inner ℝ (h⁻¹ • (y - z)) b))) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds.add (tendsto_const_nhds.mul
          (((hφ.continuousAt.tendsto.comp hu).sub (hφ.continuousAt.tendsto.comp hv)).sub
            ((hu.sub hv).inner hw))))
    have hx : Tendsto (fun n => a n + h • v n) atTop (nhds z) := by
      simpa only [smul_zero, add_zero] using ha.add (hv.const_smul h)
    have hepi : ∀ᶠ n in atTop, (a n + h • v n, (c n : EReal)) ∈
        {p : H × EReal | g p.1 ≤ p.2} := by
      filter_upwards [hsub] with n hn
      have heq : a n + h • u n = y := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
        abel
      have htest := hn.2 (u n)
      change (inner ℝ (u n - v n) (w n) : EReal) +
        translatedComposite φ g (a n) h (v n) ≤ translatedComposite φ g (a n) h (u n) at htest
      rw [composite_eq_coe_of_finite φ g (a n) h (v n) hg hn.1,
        composite_eq_coe_of_finite φ g (a n) h (u n) hg (heq.symm ▸ hy),
        heq, ← EReal.coe_add] at htest
      have hreal := EReal.coe_le_coe_iff.mp htest
      have hscaled := mul_le_mul_of_nonneg_left hreal hh.le
      simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hscaled
      change g (a n + h • v n) ≤ (c n : EReal)
      rw [← EReal.coe_toReal hn.1 (hg.1 _)]
      apply EReal.coe_le_coe_iff.mpr
      dsimp [c]
      linarith
    exact hglsc.isClosed_epigraph.mem_of_tendsto
      (hx.prodMk_nhds (continuous_coe_real_ereal.continuousAt.tendsto.comp hc)) hepi
  obtain ⟨y₀, hy₀⟩ := hg.2
  have hz : g z ≠ ⊤ :=
    ((hlim y₀ ((mem_dom_iff _ _).1 hy₀).ne).trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨hz, fun u => ?_⟩
  change (inner ℝ (u - 0) b : EReal) + translatedComposite φ g z h 0 ≤
    translatedComposite φ g z h u
  by_cases hu : g (z + h • u) = ⊤
  · unfold translatedComposite
    rw [hu, EReal.coe_mul_top_of_pos (inv_pos.mpr hh), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have hzu : h⁻¹ • (z + h • u - z) = u := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have hb := hlim (z + h • u) hu
  rw [hzu, ← EReal.coe_toReal hz (hg.1 _)] at hb
  have hreal := EReal.coe_le_coe_iff.mp hb
  have hs := mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hh.le)
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul] at hs
  have hz' : g (z + h • (0 : H)) ≠ ⊤ := by simpa using hz
  rw [composite_eq_coe_of_finite φ g z h 0 hg hz',
    composite_eq_coe_of_finite φ g z h u hg hu, ← EReal.coe_add]
  apply EReal.coe_le_coe_iff.mpr
  simp only [sub_zero, smul_zero, add_zero]
  linarith



private theorem eventually_mem_of_bounded_subgradients
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (G : Set (H × H)) (hG : IsClosed G)
    (x q a : ℕ → H) (xlim alim : H)
    (hx : Tendsto x atTop (nhds xlim)) (ha : Tendsto a atTop (nhds alim))
    (hgraph : ∀ k, (x k, q k) ∈ G) (hq : Bornology.IsBounded (Set.range q))
    (U : Set H) (hU : IsOpen U)
    (hlimit : ∀ qlim, (xlim, qlim) ∈ G → alim - qlim ∈ U) :
    ∀ᶠ k in atTop, a k - q k ∈ U := by
  by_contra h
  have hbad : ∃ᶠ k in atTop, a k - q k ∉ U := by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨n, hn, hbadn⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨C, hC⟩ := Bornology.IsBounded.exists_norm_le hq
  obtain ⟨qlim, -, m, hm, hqm⟩ := (isCompact_closedBall (0 : H) C).tendsto_subseq
    (x := fun k => q (n k)) (fun k => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC _ ⟨n k, rfl⟩)
  have hnm := hn.tendsto_atTop.comp hm.tendsto_atTop
  have hpair := (hx.comp hnm).prodMk_nhds hqm
  have hmem : (xlim, qlim) ∈ G :=
    hG.mem_of_tendsto hpair (Eventually.of_forall fun k => hgraph (n (m k)))
  have hlim := (ha.comp hnm).sub hqm
  have hmemb := hlim.eventually (hU.mem_nhds (hlimit qlim hmem))
  exact (hmemb.and (Eventually.of_forall fun k => hbadn (m k))).exists.elim
    (fun k hk => hk.2 hk.1)

private theorem zero_of_monotone_interior
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H → Set H) {v p : H}
    (hpi : p ∈ interior (S 0))
    (hmono : ∀ q ∈ S 0, 0 ≤ inner ℝ (p - q) v) : v = 0 := by
  by_contra hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpi)
  let c := r / (2 * ‖v‖)
  have hc : 0 < c := div_pos hr (by positivity)
  let q := p + c • v
  have hq : q ∈ S 0 := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [q]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hnorm := norm_pos_iff.mpr hne
    dsimp [c]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm.ne']
    linarith
  have hh := hmono q hq
  rw [show p - q = -(c • v) by dsimp [q]; abel, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hh
  exact (not_lt_of_ge hh) (neg_neg_of_pos (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne))))



private theorem closed_subdifferential_graph
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → EReal) (hg : IsProper g) (hglsc : LowerSemicontinuous g) :
    IsClosed {p : H × H | p.2 ∈ subdifferential g p.1} := by
  apply IsSeqClosed.isClosed
  intro u z hu hzu
  change z.2 ∈ subdifferential g z.1
  intro y
  change (inner ℝ (y - z.1) z.2 : EReal) + g z.1 ≤ g y
  by_cases hy : g y = ⊤
  · rw [hy]
    exact le_top
  let c : ℕ → ℝ := fun n => (g y).toReal - inner ℝ (y - (u n).1) (u n).2
  have hx : Tendsto (fun n => (u n).1) atTop (nhds z.1) :=
    continuous_fst.continuousAt.tendsto.comp hzu
  have hp : Tendsto (fun n => (u n).2) atTop (nhds z.2) :=
    continuous_snd.continuousAt.tendsto.comp hzu
  have hc : Tendsto c atTop (nhds ((g y).toReal - inner ℝ (y - z.1) z.2)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.sub hx).inner hp)
  have hm : ∀ᶠ n in atTop, ((u n).1, (c n : EReal)) ∈ {p : H × EReal | g p.1 ≤ p.2} := by
    exact Eventually.of_forall fun n => by
      have hi := (hu n : (u n).2 ∈ subdifferential g (u n).1) y
      change (inner ℝ (y - (u n).1) (u n).2 : EReal) + g (u n).1 ≤ g y at hi
      rw [← EReal.coe_toReal hy (hg.1 _)] at hi
      change g (u n).1 ≤ (c n : EReal)
      have hn : g (u n).1 ≠ ⊤ := by
        intro htop
        rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hi
        exact (not_le_of_gt (EReal.coe_lt_top _)) hi
      rw [← EReal.coe_toReal hn (hg.1 _), ← EReal.coe_add] at hi
      rw [← EReal.coe_toReal hn (hg.1 _)]
      apply EReal.coe_le_coe_iff.mpr
      linarith [EReal.coe_le_coe_iff.mp hi]
  have hz := hglsc.isClosed_epigraph.mem_of_tendsto
    (hx.prodMk_nhds (continuous_coe_real_ereal.continuousAt.tendsto.comp hc)) hm
  change g z.1 ≤ (((g y).toReal - inner ℝ (y - z.1) z.2 : ℝ) : EReal) at hz
  have hfin := (hz.trans_lt (EReal.coe_lt_top _)).ne
  rw [← EReal.coe_toReal hy (hg.1 _), ← EReal.coe_toReal hfin (hg.1 _), ← EReal.coe_add]
  rw [← EReal.coe_toReal hfin (hg.1 _)] at hz
  apply EReal.coe_le_coe_iff.mpr
  linarith [EReal.coe_le_coe_iff.mp hz]

private theorem bounded_subgradients_near_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (hφ : Continuous φ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ v : H, ‖v‖ < δ → ∀ p ∈ subdifferential φ v, ‖p‖ ≤ C := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := (0 : H))) 1 zero_lt_one
  refine ⟨δ / 2, by positivity, 4 / δ, ?_⟩
  intro v hv p hp
  by_cases hp0 : p = 0
  · rw [hp0, norm_zero]
    positivity
  have hp_pos := norm_pos_iff.mpr hp0
  let t : ℝ := δ / (2 * ‖p‖)
  have ht : 0 < t := by dsimp [t]; positivity
  have hsize : ‖t • p‖ = δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hp_pos.ne']
  have htest := hp (v + t • p)
  change (inner ℝ (v + t • p - v) p : EReal) + (φ v : EReal) ≤ (φ (v + t • p) : EReal) at htest
  rw [add_sub_cancel_left, ← EReal.coe_add] at htest
  have hreal := EReal.coe_le_coe_iff.mp htest
  have hvφ : |φ v - φ 0| < 1 := by
    apply hbound
    simpa [dist_zero_right] using (show ‖v‖ < δ by linarith)
  have hyφ : |φ (v + t • p) - φ 0| < 1 := by
    apply hbound
    simp only [dist_zero_right]
    linarith [norm_add_le v (t • p)]
  have hi : inner ℝ (t • p) p = (δ / 2) * ‖p‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp [t]
    field_simp
  rw [hi] at hreal
  apply (le_div_iff₀ hδ).2
  linarith [(abs_lt.mp hvφ).1, (abs_lt.mp hyφ).2]




/-- Theorem 6.1 for the composite IPGDF recurrence. -/
theorem composite_ipgdf_converges
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ f : H → ℝ) (g : H → EReal) (subdφ : H → Set H)
    (prox : ℕ → ℝ → H → H) (grad : H → H) (L h γ r : ℝ) (x : ℕ → H)
    (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L)
    (hgrad : HasGradient f grad) (hL : HasLipschitzGradient grad L)
    (hgc : Convex ℝ (ERealFunction.epigraph g))
    (hg : IsProper g) (hglsc : LowerSemicontinuous g)
    (hinf : ∃ m : ℝ, ∀ y, (m : EReal) ≤ (f y : EReal) + g y)
    (hDF : HasDryFriction φ subdφ r) (hstep : h ≤ 2 * γ / L)
    (halgo : IsIPGDFComposite φ f g prox grad h γ x) :
    ∃ z, Tendsto x atTop (nhds z) ∧ Summable (fun k => ‖x (k + 1) - x k‖) ∧
      (∃ p ∈ subdφ 0, ∃ q ∈ subdifferential g z, p + q + grad z = 0) ∧
      (∀ [FiniteDimensional ℝ H],
        (∀ q ∈ subdifferential g z, -grad z - q ∈ interior (subdφ 0)) →
          ∃ N, ∀ k ≥ N, x k = x N) := by
  obtain ⟨m, hm⟩ := hinf
  obtain ⟨r', hr', hfric⟩ := (dryFriction_ball_iff_linear_lower_bound φ hDF.zero_value).1
    ⟨r, hDF.radius_pos, hDF.ball_subset⟩
  obtain ⟨_, hsum, z, hz⟩ := composite_finite_length φ f g prox grad L h γ r' m x
    hh hγ hLpos hstep hgrad hL hg hgc hDF.convex hDF.zero_value hr' hfric hm halgo
  let a : ℕ → H := fun n => x (n + 1)
  let v : ℕ → H := fun n => h⁻¹ • (x (n + 2) - x (n + 1))
  let u : ℕ → H := fun n => h⁻¹ • (x (n + 1) - x n)
  let w : ℕ → H := fun n => -(h⁻¹ • (v n - u n) + γ • v n + grad (a n))
  have hrec (n : ℕ) : a n + h • v n = x (n + 2) := by
    dsimp [a, v]
    rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
    abel
  have hsub (n : ℕ) : g (a n + h • v n) ≠ ⊤ ∧
      w n ∈ subdifferential (translatedComposite φ g (a n) h) (v n) := by
    let lam := h / (1 + h * γ)
    let y := (1 + h * γ)⁻¹ • u n - lam • grad (a n)
    have hy : y = (h * (1 + h * γ))⁻¹ • (x (n + 1) - x n) - lam • grad (a n) := by
      simp only [y, a, u, smul_smul, mul_inv, mul_comm]
    have halgon := halgo.2 (n + 1) (by omega)
    have heq : x (n + 2) = a n + h • prox (n + 1) lam y := by
      rw [hy]
      simpa [a, lam] using halgon.2.2
    have hp : prox (n + 1) lam y = v n := by
      apply (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.mpr hh.ne')).mp
      apply add_left_cancel (a := a n)
      exact heq.symm.trans (hrec n).symm
    have hprox : IsExtendedProximalPoint (translatedComposite φ g (a n) h)
      lam y (v n) := by
      rw [← hp]
      exact halgon.1 y
    obtain ⟨hn, p, hp', hzero⟩ := composite_subgradient_step φ g (a n) (u n) (grad (a n)) h γ
      hh hγ hg hDF.convex hgc (v n) hprox
    have hwp : w n = p := by
      calc
        w n = p - (h⁻¹ • (v n - u n) + γ • v n + p + grad (a n)) := by
          dsimp [w]
          abel
        _ = p := by rw [hzero, sub_zero]
    exact ⟨hn, hwp.symm ▸ hp'⟩
  have ha : Tendsto a atTop (nhds z) := hz.comp (tendsto_add_atTop_nat 1)
  have hx2 : Tendsto (fun n => x (n + 2)) atTop (nhds z) :=
    hz.comp (tendsto_add_atTop_nat 2)
  have hv : Tendsto v atTop (nhds 0) := by
    simpa only [sub_self, smul_zero] using (hx2.sub ha).const_smul h⁻¹
  have hu : Tendsto u atTop (nhds 0) := by
    simpa only [sub_self, smul_zero] using (ha.sub hz).const_smul h⁻¹
  have hgradc : Continuous grad := by
    have hLip : LipschitzWith ⟨L, hLpos.le⟩ grad :=
      LipschitzWith.of_dist_le_mul fun x y => by simpa only [dist_eq_norm] using hL x y
    exact hLip.continuous
  have hw : Tendsto w atTop (nhds (-grad z)) := by
    simpa only [sub_self, smul_zero, zero_add] using
      ((((hv.sub hu).const_smul h⁻¹).add (hv.const_smul γ)).add
        (hgradc.continuousAt.tendsto.comp ha)).neg
  obtain ⟨hzfin, hzsub⟩ := composite_subgradient_limit φ g h a v w z (-grad z) hh
    hDF.continuous hg hglsc ha hv hw (Eventually.of_forall hsub)
  have hz' : g (z + h • (0 : H)) ≠ ⊤ := by simpa using hzfin
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ :=
    translated_composite_subgradient_split φ g z 0 (-grad z) h hh hDF.convex
      hDF.continuous hg hgc hglsc hz' hzsub
  refine ⟨z, hz, hsum, ⟨p₀, ?_, q₀, ?_, by rw [hpq₀, neg_add_cancel]⟩, ?_⟩
  · simpa only [hDF.subd_eq] using hp₀
  · simpa only [smul_zero, add_zero] using hq₀
  intro hFinite hInterior
  have hsplit (n : ℕ) : ∃ p ∈ subdifferential φ (v n), ∃ q ∈ subdifferential g (x (n + 2)),
      p + q = w n := by
    rw [← hrec n]
    exact translated_composite_subgradient_split φ g (a n) (v n) (w n) h hh hDF.convex
      hDF.continuous hg hgc hglsc (hsub n).1 (hsub n).2
  choose p hp q hq hpq using hsplit
  obtain ⟨δ, hδ, C, hpbound⟩ := bounded_subgradients_near_zero φ hDF.continuous
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto w hw).exists_norm_le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hv.eventually (Metric.ball_mem_nhds _ hδ))
  have hqbound : Bornology.IsBounded (Set.range (fun n => q (n + K))) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨M + C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hv' : ‖v (n + K)‖ < δ := by
      simpa only [Metric.mem_ball, dist_zero_right] using hK (n + K) (by omega)
    have hp' := hpbound (v (n + K)) hv' (p (n + K)) (hp _)
    have hw' := hM _ ⟨n + K, rfl⟩
    have heq : q (n + K) = w (n + K) - p (n + K) := by
      rw [← hpq (n + K)]
      abel
    change ‖q (n + K)‖ ≤ M + C
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add hw' hp')
  have htail := tendsto_add_atTop_nat K
  have hmem : ∀ᶠ n in atTop, w (n + K) - q (n + K) ∈ interior (subdφ 0) :=
    eventually_mem_of_bounded_subgradients {a : H × H | a.2 ∈ subdifferential g a.1}
      (closed_subdifferential_graph g hg hglsc)
      (fun n => x (n + K + 2)) (fun n => q (n + K)) (fun n => w (n + K)) z (-grad z)
      (hx2.comp htail) (hw.comp htail) (fun n => hq (n + K)) hqbound
      (interior (subdφ 0)) isOpen_interior hInterior
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
  have hzero (n : ℕ) (hn : N ≤ n) : v (n + K) = 0 := by
    have hpi : p (n + K) ∈ interior (subdifferential φ 0) := by
      have hh' := hN n hn
      rw [← hpq (n + K), add_sub_cancel_right, hDF.subd_eq] at hh'
      exact hh'
    apply zero_of_monotone_interior (subdifferential φ) hpi
    intro s hs
    let F : H → EReal := fun y => φ y
    have hF : IsProper F :=
      ⟨fun _ => EReal.coe_ne_bot _, 0, (mem_dom_iff _ _).mpr (EReal.coe_lt_top _)⟩
    have hm' := isMonotone_subdifferential F hF (p (n + K)) (hp (n + K)) s hs
    simpa only [sub_zero] using hm'
  have hsucc (j : ℕ) (hj : N + K + 1 ≤ j) : x (j + 1) = x j := by
    let n := j - K - 1
    have hn : N ≤ n := by dsimp [n]; omega
    have hindex : n + K + 1 = j := by dsimp [n]; omega
    have heq := hrec (n + K)
    rw [hzero n hn, smul_zero, add_zero] at heq
    have hindex' : n + K + 2 = j + 1 := by omega
    change x (n + K + 1) = x (n + K + 2) at heq
    rw [hindex, hindex'] at heq
    exact heq.symm
  refine ⟨N + K + 1, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (hsucc j hj).trans ih



end Attouch2019
