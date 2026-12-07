import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_9
import Foundation.FixedPoint.Nonexpansive

open scoped Pointwise

private theorem relaxed_proximal_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (proxF : H → H) (h β lam : ℝ) (k : ℕ)
    (hh : 0 < h)
    (hidentified : h⁻¹ • (x (k + 1) - x k) + (β / lam) • (x k - proxF (x k)) = 0) :
    x (k + 1) = x k + (h * β / lam) • (proxF (x k) - x k) := by
  have hprod : h⁻¹ • (x (k + 1) - x k) = (β / lam) • (proxF (x k) - x k) := by
    calc
      h⁻¹ • (x (k + 1) - x k) = -((β / lam) • (x k - proxF (x k))) := by
        simpa [add_eq_zero_iff_eq_neg] using hidentified
      _ = (β / lam) • (proxF (x k) - x k) := by simp [sub_eq_add_neg]
  have hstep : x (k + 1) - x k = (h * β / lam) • (proxF (x k) - x k) := by
    have hh : h ≠ 0 := ne_of_gt hh
    calc
      x (k + 1) - x k = (h * h⁻¹) • (x (k + 1) - x k) := by
        field_simp [hh]; simp
      _ = h • (h⁻¹ • (x (k + 1) - x k)) := by simp [smul_smul]
      _ = h • ((β / lam) • (proxF (x k) - x k)) := by rw [hprod]
      _ = (h * β / lam) • (proxF (x k) - x k) := by
        rw [smul_smul]
        ring_nf
  calc
    x (k + 1) = (x (k + 1) - x k) + x k := by abel
    _ = ((h * β / lam) • (proxF (x k) - x k)) + x k := by rw [hstep]
    _ = x k + (h * β / lam) • (proxF (x k) - x k) := by abel

/-- Remark 6.1: the tail from Theorem 6.1 is a Krasnosel'skii–Mann iteration
    of the reflected proximal operator, with weight `h * β / (2 * lam)`. -/
theorem rem_4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y : ℕ → H) (f : H → EReal) (φ : H → ℝ) (proxF proxφ : H → H)
    (xmin : H) (r h γ β lam : ℝ)
    (hr : 0 < r) (hclosed : LowerSemicontinuous f) (hconvex : ConvexOn ℝ Set.univ f)
    (hproper : ERealFunction.IsProper f) (hmin : ∀ z, f xmin ≤ f z) (hdf : DryFriction r φ)
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ 0 < lam ∧
      γ / h - (γ * β + 1) / (2 * lam) ≥ 0)
    (hprox : ∀ u ξ, lam • f (proxF u) + (‖u - proxF u‖ ^ 2 / 2 : ℝ) ≤
      lam • f ξ + (‖u - ξ‖ ^ 2 / 2 : ℝ))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + (β / lam) • (x (k - 1) - proxF (x (k - 1))) ∧
      x (k + 1) = x k - (β * h / lam) • (x k - proxF (x k)) + h • proxφ
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (lam * (1 + γ * h))) •
          (x k - proxF (x k))))
    (hlamφ : 0 < h / (1 + γ * h))
    (hproxφ : ∀ u, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlamφ⟩ : ERealFunction.PosReal) • φ.toEReal) u (proxφ u)) :
    0 < h * β / lam ∧ h * β / lam < 2 ∧ FirmlyNonexpansive proxF ∧
    LipschitzWith 1 (fun u => (2 : ℝ) • proxF u - u) ∧
    (∀ u, proxF u = u ↔ ∀ z, f u ≤ f z) ∧
    (∃ N, ∀ k ≥ N,
      x (k + 1) = x k + (h * β / lam) • (proxF (x k) - x k) ∧
      x (k + 1) = (1 - (h * β / lam) / 2) • x k +
        ((h * β / lam) / 2) • ((2 : ℝ) • proxF (x k) - x k)) ∧
    (∃ xLim, (∀ z, f xLim ≤ f z) ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H xLim))) := by
  obtain ⟨hconverges, ⟨N, htail⟩, _⟩ :=
    thm_9 x y f φ proxF proxφ xmin r h γ β lam hr hclosed hconvex hproper hmin hdf
      hparams hprox hgen hproxφ
  rcases hparams with ⟨hh, hγ, hβ, hlam, hbound⟩
  have hclear : (γ * β + 1) * h ≤ γ * (2 * lam) :=
    (div_le_div_iff₀ (by positivity : 0 < 2 * lam) hh).mp (sub_nonneg.mp hbound)
  have hlt : h * β < 2 * lam :=
    lt_of_mul_lt_mul_left (show γ * (h * β) < γ * (2 * lam) by nlinarith) hγ.le
  let fIoi : H → Set.Ioi (⊥ : EReal) := ERealFunction.properIoi f hproper
  have hfxmin : f xmin < ⊤ := by
    obtain ⟨z, hz⟩ := hproper.2
    exact (hmin z).trans_lt hz
  have hf : fIoi ∈ Γ₀(H) := by
    rw [ERealFunction.mem_gammaZero_iff]
    refine ⟨?_, ⟨xmin, ERealFunction.mem_effectiveDomain_iff.mpr hfxmin⟩, subset_rfl, ?_⟩
    · simpa [fIoi] using hclosed
    · intro u _ v _ α hα0 hα1
      simpa [fIoi] using hconvex.2 (Set.mem_univ u) (Set.mem_univ v)
        hα0.le (sub_nonneg.mpr hα1.le) (by ring)
  let lamPos : ERealFunction.PosReal := ⟨lam, hlam⟩
  have hfscaled := ERealFunction.smul_mem_gammaZero fIoi hf lamPos
  have hup := ERealFunction.hasUniqueProxPoint_of_mem_gammaZero hfscaled
  have hmap : proxF = ERealFunction.proximityOperator (lamPos • fIoi) hup := by
    funext u
    apply ERealFunction.eq_proximityOperator_of_isProxPoint _ hup
    unfold ERealFunction.IsProxPoint ERealFunction.proximalPoints
    rw [ERealFunction.mem_argmin_iff, isMinOn_univ_iff]
    intro ξ
    simpa [ERealFunction.proximalObjective, ERealFunction.posReal_smul_apply, lamPos, fIoi,
      ERealFunction.properIoi_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hprox u ξ
  have hfirm : FirmlyNonexpansive proxF := by
    rw [hmap]
    exact ERealFunction.proximityOperator_firmlyNonexpansive_of_mem_gammaZero hfscaled
  have hreflect : LipschitzWith 1 (fun u => (2 : ℝ) • proxF u - u) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have h := (reflectedMap_nonexpansive_iff_firmlyNonexpansiveOn Set.univ
      (fun z : (Set.univ : Set H) => proxF z)).mpr hfirm
      ⟨u, Set.mem_univ u⟩ ⟨v, Set.mem_univ v⟩
    simpa [reflectedMap, dist_eq_norm] using h
  have hfixed (u : H) : proxF u = u ↔ ∀ z, f u ≤ f z := by
    have hprox_iff : proxF u = u ↔ ERealFunction.IsProxPoint (lamPos • fIoi) u u := by
      constructor
      · intro heq
        have hp := ERealFunction.proximityOperator_isProxPoint (lamPos • fIoi) hup u
        rwa [← hmap, heq] at hp
      · intro hp
        exact (congrFun hmap u).trans
          (ERealFunction.eq_proximityOperator_of_isProxPoint _ hup hp).symm
    rw [hprox_iff, ERealFunction.isProxPoint_iff_forall_inner_add_le _ hfscaled.2]
    have hsub : (∀ z, (inner ℝ (z - u) (u - u) : EReal) +
        ((lamPos • fIoi) u : EReal) ≤ ((lamPos • fIoi) z : EReal)) ↔
        (0 : H) ∈ ERealFunction.subdifferential (lamPos • fIoi) u := by
      rw [ERealFunction.mem_subdifferential_iff, sub_self]
      rfl
    rw [hsub]
    rw [ERealFunction.subdifferential_posReal_smul_eq_smul fIoi lamPos]
    change (0 : H) ∈ lam • ERealFunction.subdifferential fIoi u ↔ _
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hlam.ne', smul_zero,
      ERealFunction.mem_subdifferential_iff]
    simp only [inner_zero_right, EReal.coe_zero, zero_add]
    rfl
  refine ⟨by positivity, (div_lt_iff₀ hlam).mpr hlt, hfirm, hreflect, hfixed, ⟨N, ?_⟩, hconverges⟩
  intro k hk
  have hstep := relaxed_proximal_step x proxF h β lam k hh (htail k hk)
  refine ⟨hstep, hstep.trans ?_⟩
  module
