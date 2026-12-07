import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_5

namespace AttouchFadiliKungurtsevHessianDamping2023

open Set MeasureTheory

/-- Classical unperturbed dynamics on a half-line with positive initial time. -/
def IsUnperturbedInertialTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ) (α t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∃ (gradf : H → H) (dx ddx : ℝ → H),
    (∀ z, HasGradientAt f (gradf z) z) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt x (dx t) (Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Ici t₀) t ∧
      ddx t + (α / t) • dx t + gradf (x t) = 0

/-- Unperturbed dynamics for the scalar norm, using its convex subdifferential. -/
def IsNormInertialTrajectory (α t₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  ∃ dx ddx : ℝ → ℝ,
    (∀ t ∈ Ici t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) ∧
    (∀ T > t₀, AbsolutelyContinuousOnInterval dx t₀ T) ∧
    ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt dx (ddx t) t ∧
      ∃ ξ : ℝ, (∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) ∧
        ddx t + (α / t) * dx t + ξ = 0

private def HasObjectiveUpperRate (gap : ℝ → ℝ) (p t₀ : ℝ) : Prop :=
  ∃ C ≥ 0, ∃ T ≥ t₀, ∀ t ≥ T, |gap t| ≤ C * t ^ (-p)

private def HasObjectiveLowerRate (gap : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ c > 0, ∀ T : ℝ, ∃ t ≥ T, 0 < t ∧ c * t ^ (-p) ≤ |gap t|

/-- Objective-value part of Theorem 3.2 used in Remark 3.3. -/
def Remark33PerturbedRate (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : Prop :=
  ∀ (t₀ α β : ℝ) (f : H → ℝ) (gradf : H → H) (e de x dx : ℝ → H),
    3 < α → 0 < β → ContDiff ℝ 2 f → (∀ z, HasGradientAt f (gradf z) z) →
    ConvexOn ℝ univ f → (∃ z, ∀ w, f z ≤ f w) → 0 < t₀ →
    (∃ ddx dgradf : ℝ → H, ∀ t ∈ Ici t₀,
      HasDerivWithinAt x (dx t) (Ici t₀) t ∧
      HasDerivWithinAt dx (ddx t) (Ici t₀) t ∧
      HasDerivWithinAt (fun s => gradf (x s)) (dgradf t) (Ici t₀) t ∧
      ddx t + (α / t) • dx t + β • (dgradf t + de t) + gradf (x t) + e t = 0) →
    (∀ t ∈ Ici t₀, HasDerivWithinAt e (de t) (Ici t₀) t) →
    ContinuousOn de (Ici t₀) →
    IntegrableOn (fun t => t * ‖e t‖) (Ici t₀) →
    IntegrableOn (fun t => t * ‖de t‖) (Ici t₀) →
    ∀ ε > 0, ∃ T, ∀ t ≥ T, |t ^ 2 * (f (x t) - sInf (range f))| ≤ ε

theorem remark_3_3_perturbed_rate (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : Remark33PerturbedRate H := by
  intro t₀ α β f gradf e de x dx hα hβ hf hg hconv hmin ht hpath he hde he_int hde_int
  exact (theorem_3_2 t₀ α β f gradf e de x dx hα hβ hf hg hconv hmin ht hpath he
    hde he_int hde_int).1

/-- Large finite powers admit explicit trajectories with decay exponents tending to two. -/
theorem remark_3_3_power_rate (α : ℝ) (hα : 3 ≤ α) (R ε : ℝ) (hε : 0 < ε) :
    ∃ r > max R 2, ∃ p ∈ Ioo 2 (2 + ε), ∃ t₀ > 0, ∃ x : ℝ → ℝ,
      IsUnperturbedInertialTrajectory (fun z => ‖z‖ ^ r) α t₀ x ∧
      HasObjectiveUpperRate (fun t => ‖x t‖ ^ r) p t₀ ∧
      HasObjectiveLowerRate (fun t => ‖x t‖ ^ r) p := by
  let r : ℝ := max R (max 4 (2 + 4 / ε)) + 1
  have hR : R < r := by dsimp [r]; linarith [le_max_left R (max 4 (2 + 4 / ε))]
  have h4 : 4 < r := by
    dsimp [r]
    linarith [(le_max_left 4 (2 + 4 / ε)).trans (le_max_right R _)]
  have hdiv : 4 / ε < r - 2 := by
    dsimp [r]
    linarith [(le_max_right 4 (2 + 4 / ε)).trans (le_max_right R _)]
  have hr2 : 0 < r - 2 := by linarith
  let k : ℝ := 2 / (r - 2)
  have hk : 0 < k := div_pos (by norm_num) hr2
  have hk1 : k < 1 := (div_lt_iff₀ hr2).2 (by linarith)
  have hkε : 2 * k < ε := by
    have hh := (div_lt_iff₀ hε).1 hdiv
    have hs : 4 / (r - 2) < ε := (div_lt_iff₀ hr2).2 (by linarith)
    calc
      2 * k = 4 / (r - 2) := by dsimp [k]; ring
      _ < ε := hs
  have hk_mul : k * (r - 2) = 2 := div_mul_cancel₀ _ hr2.ne'
  let p : ℝ := k * r
  have hp : p ∈ Ioo 2 (2 + ε) := by
    change 2 < p ∧ p < 2 + ε
    dsimp [p]
    constructor <;> nlinarith only [hk, hkε, hk_mul]
  let A : ℝ := k * (α - 1 - k) / r
  have hA : 0 < A := div_pos (mul_pos hk (by linarith)) (by linarith)
  let C : ℝ := A ^ (1 / (r - 2))
  have hC : 0 < C := Real.rpow_pos_of_pos hA _
  have hCpow : C ^ (r - 2) = A := by
    dsimp [C]
    rw [← Real.rpow_mul hA.le, div_mul_cancel₀ _ hr2.ne', Real.rpow_one]
  let x (t : ℝ) := C * t ^ (-k)
  let dx (t : ℝ) := (C * (-k)) * t ^ (-k - 1)
  let ddx (t : ℝ) := (C * (-k) * (-k - 1)) * t ^ (-k - 2)
  let grad (z : ℝ) := 2 * z * (r / 2) * (z ^ 2) ^ (r / 2 - 1)
  have hsq (z : ℝ) (u : ℝ) : (z ^ 2) ^ u = |z| ^ (2 * u) := by
    rw [← sq_abs z, ← Real.rpow_ofNat, ← Real.rpow_mul (abs_nonneg z)]
  have hgrad (z : ℝ) : HasGradientAt (fun z : ℝ => ‖z‖ ^ r) (grad z) z := by
    have hd := (hasDerivAt_pow 2 z).rpow_const (p := r / 2) (Or.inr (by linarith))
    apply HasDerivAt.hasGradientAt'
    convert hd using 1
    · funext w
      rw [Real.norm_eq_abs, hsq]
      congr 1
      ring
    · simp [grad]
  have hx_pos (t : ℝ) (ht : 0 < t) : 0 < x t := mul_pos hC (Real.rpow_pos_of_pos ht _)
  have hobj (t : ℝ) (ht : 0 < t) : ‖x t‖ ^ r = C ^ r * t ^ (-p) := by
    rw [Real.norm_eq_abs, abs_of_pos (hx_pos t ht)]
    dsimp [x, p]
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le]
    congr 2
    ring
  refine ⟨r, max_lt hR (by linarith), p, hp, 1, zero_lt_one, x, ?_, ?_, ?_⟩
  · refine ⟨grad, dx, ddx, hgrad, ?_⟩
    intro t ht
    have ht1 : 1 ≤ t := ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    have hxd : HasDerivAt x (dx t) t := by
      simpa [x, dx, mul_assoc] using
        (Real.hasDerivAt_rpow_const (p := -k) (Or.inl ht0.ne')).const_mul C
    have hdd : HasDerivAt dx (ddx t) t := by
      have ex : -k - 1 - 1 = -k - 2 := by ring
      simpa [dx, ddx, ex, mul_assoc] using
        (Real.hasDerivAt_rpow_const (p := -k - 1) (Or.inl ht0.ne')).const_mul (C * (-k))
    refine ⟨hxd.hasDerivWithinAt, hdd.hasDerivWithinAt, ?_⟩
    have hgradx : grad (x t) = r * (x t) ^ (r - 1) := by
      have hx := hx_pos t ht0
      dsimp only [grad]
      rw [hsq, abs_of_pos hx, show 2 * (r / 2 - 1) = r - 2 by ring,
        show r - 1 = (r - 2) + 1 by ring, Real.rpow_add_one hx.ne']
      ring
    have hpow : (x t) ^ (r - 1) = (A * C) * t ^ (-k - 2) := by
      dsimp [x]
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg ht0.le _), ← Real.rpow_mul ht0.le,
        show (-k) * (r - 1) = -k - 2 by nlinarith only [hk_mul],
        show r - 1 = (r - 2) + 1 by ring, Real.rpow_add_one hC.ne', hCpow]
    have htime : t ^ (-k - 1) = t ^ (-k - 2) * t := by
      rw [← Real.rpow_add_one ht0.ne']
      congr 1
      ring
    change ddx t + (α / t) * dx t + grad (x t) = 0
    rw [hgradx, hpow]
    dsimp [dx, ddx]
    rw [htime]
    dsimp [A]
    field_simp [ht0.ne', (show r ≠ 0 by linarith)]
    ring
  · refine ⟨C ^ r, (Real.rpow_pos_of_pos hC _).le, 1, le_rfl, fun t ht => ?_⟩
    change |‖x t‖ ^ r| ≤ C ^ r * t ^ (-p)
    rw [hobj t (zero_lt_one.trans_le ht)]
    exact le_of_eq (abs_of_nonneg (by positivity))
  · refine ⟨C ^ r, Real.rpow_pos_of_pos hC _, fun T => ?_⟩
    let t := max T 1
    have ht : 0 < t := zero_lt_one.trans_le (le_max_right T 1)
    refine ⟨t, le_max_left T 1, ht, ?_⟩
    change C ^ r * t ^ (-p) ≤ |‖x t‖ ^ r|
    rw [hobj t ht, abs_of_nonneg (by positivity)]

/-- The subcritical upper bound follows from a nonincreasing weighted energy. -/
theorem remark_3_3_subcritical_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (t₀ α : ℝ) (f : H → ℝ) (x : ℝ → H)
    (ht₀ : 0 < t₀) (hα : 0 < α) (hα3 : α ≤ 3) (hf : ConvexOn ℝ univ f)
    (hmin : ∃ z, ∀ w, f z ≤ f w) (hpath : IsUnperturbedInertialTrajectory f α t₀ x) :
    HasObjectiveUpperRate (fun t => f (x t) - sInf (range f)) (2 * α / 3) t₀ := by
  obtain ⟨z, hz⟩ := hmin
  obtain ⟨grad, dx, ddx, hgrad, htraj⟩ := hpath
  have hzval : f z = sInf (range f) :=
    le_antisymm (le_csInf (range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact hz w))
      (csInf_le ⟨f z, by rintro _ ⟨w, rfl⟩; exact hz w⟩ (mem_range_self _))
  let q : ℝ := α / 3
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  let r (t : ℝ) := x t - z
  let W (t : ℝ) := (2 * q) • r t + t • dx t
  let gap (t : ℝ) := f (x t) - f z
  let N (t : ℝ) := ‖W t‖ ^ 2 / 2 + (q * (1 - q)) * ‖r t‖ ^ 2
  let E (t : ℝ) := t ^ (2 * q) * gap t + t ^ (2 * q - 2) * N t
  have hgap t : 0 ≤ gap t := sub_nonneg.mpr (hz (x t))
  have hsupp t : gap t ≤ inner ℝ (grad (x t)) (r t) := by
    let l : ℝ →ᵃ[ℝ] H := AffineMap.lineMap (x t) z
    have hc : ConvexOn ℝ univ (fun s : ℝ => f (x t + s • (z - x t))) := by
      simpa [l, Function.comp_def, AffineMap.lineMap_apply_module, sub_eq_add_neg,
        add_smul, one_smul, add_assoc, add_left_comm, add_comm] using hf.comp_affineMap l
    have hd : HasDerivAt (fun s : ℝ => f (x t + s • (z - x t)))
        (inner ℝ (grad (x t)) (z - x t)) 0 := by
      have hl := (hasDerivAt_const (x := (0 : ℝ)) (c := x t)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (z - x t))
      simpa [InnerProductSpace.toDual_apply_apply] using
        HasFDerivAt.comp_hasDerivAt 0 (hgrad (x t + (0 : ℝ) • (z - x t))).hasFDerivAt hl
    have hs := hc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) zero_lt_one hd
    rw [slope] at hs
    norm_num [vsub_eq_sub, inner_sub_right] at hs
    dsimp [gap, r]
    rw [inner_sub_right]
    linarith
  have hEcont : ContinuousOn E (Ici t₀) := by
    have hx : ContinuousOn x (Ici t₀) := fun t ht => (htraj t ht).1.continuousWithinAt
    have hdx : ContinuousOn dx (Ici t₀) := fun t ht => (htraj t ht).2.1.continuousWithinAt
    have hr : ContinuousOn r (Ici t₀) := hx.sub continuousOn_const
    have hW : ContinuousOn W (Ici t₀) :=
      (continuousOn_const.smul hr).add (continuousOn_id.smul hdx)
    have hN : ContinuousOn N (Ici t₀) :=
      (hW.norm.pow 2 |>.div_const 2).add (continuousOn_const.mul (hr.norm.pow 2))
    have hpow (u : ℝ) : ContinuousOn (fun t : ℝ => t ^ u) (Ici t₀) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        (Real.hasDerivAt_rpow_const (p := u) (Or.inl (ht₀.trans_le ht).ne')).continuousAt
    have hgc : ContinuousOn gap (Ici t₀) :=
      (show Continuous f from continuous_iff_continuousAt.mpr
        fun w => (hgrad w).hasFDerivAt.continuousAt).comp_continuousOn hx |>.sub
          continuousOn_const
    exact ((hpow (2 * q)).mul hgc).add ((hpow (2 * q - 2)).mul hN)
  have hEderiv t (ht : t₀ < t) : HasDerivAt E
      (t ^ (2 * q - 3) * ((2 * q * t ^ 2) * (gap t - inner ℝ (grad (x t)) (r t)) +
        ((2 * q - 2) * q * (q + 1)) * ‖r t‖ ^ 2)) t := by
    have htpos := ht₀.trans ht
    have hx := (htraj t ht.le).1.hasDerivAt (Ici_mem_nhds ht)
    have hdx := (htraj t ht.le).2.1.hasDerivAt (Ici_mem_nhds ht)
    have hr : HasDerivAt r (dx t) t := hx.sub_const z
    have hW : HasDerivAt W ((1 - q) • dx t - t • grad (x t)) t := by
      convert (hr.const_smul (2 * q)).add ((hasDerivAt_id t).smul hdx) using 1
      have hd := congrArg (fun v : H => t • v) (htraj t ht.le).2.2
      simp only [smul_add, smul_smul, smul_zero] at hd
      have hc : t * (α / t) = 3 * q := by dsimp [q]; field_simp [htpos.ne']
      rw [hc] at hd
      have hh : t • ddx t = -(3 * q) • dx t - t • grad (x t) := by
        calc
          t • ddx t = (t • ddx t + (3 * q) • dx t + t • grad (x t)) -
              ((3 * q) • dx t + t • grad (x t)) := by abel
          _ = _ := by rw [hd]; module
      simp only [id_eq, one_smul, hh]
      module
    have hobj : HasDerivAt gap (inner ℝ (grad (x t)) (dx t)) t := by
      simpa [gap, InnerProductSpace.toDual_apply_apply] using
        (HasFDerivAt.comp_hasDerivAt t (hgrad (x t)).hasFDerivAt hx).sub_const (f z)
    have hN := (hW.norm_sq.div_const 2).add (hr.norm_sq.const_mul (q * (1 - q)))
    convert ((Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl htpos.ne')).mul hobj).add
      ((Real.hasDerivAt_rpow_const (p := 2 * q - 2) (Or.inl htpos.ne')).mul hN) using 1
    have hshift (u : ℝ) : t ^ (u + 1) = t ^ u * t := Real.rpow_add_one htpos.ne' u
    have hshift₁ : t ^ (2 * q - 2) = t ^ (2 * q - 3) * t := by
      rw [show 2 * q - 2 = (2 * q - 3) + 1 by ring, hshift (2 * q - 3)]
    have hshift₂ : t ^ (2 * q - 1) = t ^ (2 * q - 3) * t ^ 2 := by
      rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, hshift (2 * q - 2), hshift₁]
      ring
    have hshift₃ : t ^ (2 * q) = t ^ (2 * q - 3) * t ^ 3 := by
      conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by ring]
      rw [hshift (2 * q - 1), hshift₂]
      ring
    simp only [show 2 * q - 2 - 1 = 2 * q - 3 by ring, hshift₁, hshift₂, hshift₃]
    simp only [Pi.add_apply]
    rw [← real_inner_self_eq_norm_sq (W t)]
    simp only [W, inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (r t) (dx t),
      real_inner_comm (r t) (grad (x t)), real_inner_comm (dx t) (grad (x t))]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 2 * q by positivity),
      abs_of_pos htpos, mul_pow]
    ring
  have hanti : AntitoneOn E (Ici t₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t₀) hEcont
    · intro t ht
      rw [interior_Ici] at ht
      exact (hEderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hEderiv t ht).deriv]
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * q * t ^ 2 by positivity) (sub_nonpos.mpr (hsupp t))
      have h2 := mul_nonpos_of_nonpos_of_nonneg
        (show 2 * q - 2 ≤ 0 by linarith) (show 0 ≤ q * (q + 1) * ‖r t‖ ^ 2 by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ht₀.trans ht).le _)
      linarith only [h1, h2]
  have hEbound t (ht : t₀ ≤ t) : t ^ (2 * q) * gap t ≤ E t := by
    have hN0 : 0 ≤ N t := by
      dsimp [N]
      exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hq1))
        (sq_nonneg _))
    exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (ht₀.le.trans ht) _) hN0)
  refine ⟨E t₀, (mul_nonneg (Real.rpow_nonneg ht₀.le _) (hgap t₀)).trans (hEbound t₀ le_rfl),
    t₀, le_rfl, fun t ht => ?_⟩
  have hp : 2 * α / 3 = 2 * q := by dsimp [q]; ring
  change |f (x t) - sInf (range f)| ≤ _
  rw [← hzval, abs_of_nonneg (hgap t), hp, Real.rpow_neg (ht₀.le.trans ht), ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (ht₀.trans_le ht) _)).mpr
    (by rw [mul_comm]; exact (hEbound t ht).trans (hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht))

private noncomputable def normInertialEnergy (q : ℝ) (x v : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (2 * q) * |x t| + t ^ (2 * q - 2) *
    ((2 * q * x t + t * v t) ^ 2 / 2 + q * (1 - q) * (x t) ^ 2)

private theorem abs_mul_eq_of_subgradient {x ξ : ℝ}
    (hξ : ∀ y : ℝ, |x| + ξ * (y - x) ≤ |y|) : ξ * x = |x| := by
  have h₀ := hξ 0
  have h₂ := hξ (2 * x)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₂
  simp only [abs_zero] at h₀
  nlinarith

private theorem hasDerivAt_abs_comp_of_subgradient {x : ℝ → ℝ} {t v ξ : ℝ}
    (hx : HasDerivAt x v t) (ha : DifferentiableAt ℝ (fun s => |x s|) t)
    (hξ : ∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) :
    HasDerivAt (fun s => |x s|) (ξ * v) t := by
  have hd := ha.hasDerivAt.sub ((hx.sub_const (x t)).const_mul ξ)
  have hmin : IsLocalMin (fun s => |x s| - ξ * (x s - x t)) t :=
    (show IsMinOn (fun s => |x s| - ξ * (x s - x t)) univ t from by
      intro s _
      have hs := hξ (x s)
      dsimp
      rw [sub_self, mul_zero, sub_zero]
      linarith).isLocalMin (by simp)
  have heq := hmin.hasDerivAt_eq_zero hd
  rw [← sub_eq_zero.mp heq]
  exact ha.hasDerivAt

private theorem normInertialEnergy_hasDerivAt {q t : ℝ} {x v : ℝ → ℝ} {a ξ : ℝ}
    (ht : 0 < t) (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v a t)
    (habs : HasDerivAt (fun s => |x s|) (ξ * v t) t)
    (hξ : ξ * x t = |x t|) (hode : a + (3 * q / t) * v t + ξ = 0) :
    HasDerivAt (normInertialEnergy q x v)
      (t ^ (2 * q - 3) * ((2 * q - 2) * q * (q + 1)) * (x t) ^ 2) t := by
  have hw : HasDerivAt (fun s => 2 * q * x s + s * v s)
      ((1 - q) * v t - t * ξ) t := by
    convert (hx.const_mul (2 * q)).add ((hasDerivAt_id t).mul hv) using 1
    have htode := congrArg (fun z : ℝ => t * z) hode
    field_simp [ht.ne'] at htode
    dsimp
    nlinarith
  have hn := ((hw.pow 2).div_const 2).add ((hx.pow 2).const_mul (q * (1 - q)))
  unfold normInertialEnergy
  convert ((Real.hasDerivAt_rpow_const (p := 2 * q) (Or.inl ht.ne')).mul habs).add
    ((Real.hasDerivAt_rpow_const (p := 2 * q - 2) (Or.inl ht.ne')).mul hn) using 1
  have hshift (r : ℝ) : t ^ (r + 1) = t ^ r * t := Real.rpow_add_one ht.ne' r
  have h₂ : t ^ (2 * q - 2) = t ^ (2 * q - 3) * t := by
    rw [show 2 * q - 2 = (2 * q - 3) + 1 by ring, hshift]
  have h₁ : t ^ (2 * q - 1) = t ^ (2 * q - 3) * t ^ 2 := by
    rw [show 2 * q - 1 = (2 * q - 2) + 1 by ring, hshift, h₂]
    ring
  have h₀ : t ^ (2 * q) = t ^ (2 * q - 3) * t ^ 3 := by
    conv_lhs => rw [show 2 * q = (2 * q - 1) + 1 by ring]
    rw [hshift, h₁]
    ring
  simp only [show 2 * q - 2 - 1 = 2 * q - 3 by ring, h₂, h₁, h₀, Pi.add_apply,
    Pi.pow_apply, ← hξ]
  ring

private theorem normInertialEnergy_regular {α t₀ T : ℝ} {x v a : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hT : t₀ < T)
    (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t)
    (hv : AbsolutelyContinuousOnInterval v t₀ T)
    (hode : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt v (a t) t ∧
      ∃ ξ : ℝ, (∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) ∧
        a t + (α / t) * v t + ξ = 0) :
    let q := α / 3
    AbsolutelyContinuousOnInterval (normInertialEnergy q x v) t₀ T ∧
      ∀ᵐ t ∂volume.restrict (Ioc t₀ T),
        HasDerivAt (normInertialEnergy q x v)
          (t ^ (2 * q - 3) * ((2 * q - 2) * q * (q + 1)) * (x t) ^ 2) t := by
  intro q
  have hinterval : uIcc t₀ T = Icc t₀ T := uIcc_of_le hT.le
  have hsub : uIcc t₀ T ⊆ Ici t₀ := by rw [hinterval]; exact Icc_subset_Ici_self
  have hxC : ContDiffOn ℝ 1 x (uIcc t₀ T) := by
    have hu : UniqueDiffOn ℝ (uIcc t₀ T) := hinterval.symm ▸ uniqueDiffOn_Icc hT
    rw [contDiffOn_one_iff_derivWithin hu]
    refine ⟨?_, ?_⟩
    · exact fun t ht => ((hx t (hsub ht)).mono hsub).differentiableWithinAt
    · apply hv.continuousOn.congr
      intro t ht
      exact ((hx t (hsub ht)).mono hsub).derivWithin (hu t ht)
  have habs : AbsolutelyContinuousOnInterval (fun t => |x t|) t₀ T := by
    have hAC := hxC.absolutelyContinuousOnInterval
    rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := hAC ε hε
    refine ⟨δ, hδ, fun S hS hlen => lt_of_le_of_lt ?_ (hsmall S hS hlen)⟩
    exact Finset.sum_le_sum fun _ _ => by
      simpa only [Real.norm_eq_abs] using dist_norm_norm_le (x _) (x _)
  have hpow (r : ℝ) : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ r) t₀ T :=
    (contDiffOn_id.rpow_const_of_ne fun t ht =>
      (ht₀.trans_le (hsub ht)).ne').absolutelyContinuousOnInterval
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ => t) t₀ T :=
    contDiff_id.contDiffOn.absolutelyContinuousOnInterval
  have hxAC := hxC.absolutelyContinuousOnInterval
  have hw := (hxAC.const_mul (2 * q)).add (hid.mul hv)
  constructor
  · convert ((hpow (2 * q)).mul habs).add ((hpow (2 * q - 2)).mul
      (((hw.mul hw).const_mul (2 : ℝ)⁻¹).add
        ((hxAC.mul hxAC).const_mul (q * (1 - q))))) using 1
    funext t
    simp only [normInertialEnergy, Pi.add_apply, Pi.mul_apply]
    ring
  · have hdiff := ae_restrict_of_ae habs.ae_differentiableAt (s := Ioc t₀ T)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hdiff,
      ae_restrict_of_ae_restrict_of_subset (fun _ ht => ht.1) hode] with t ht hd hsol
    obtain ⟨hvt, ξ, hξ, hEq⟩ := hsol
    have hxt := (hx t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
    have hAbsDeriv := hasDerivAt_abs_comp_of_subgradient hxt
      (hd (hinterval.symm ▸ ⟨ht.1.le, ht.2⟩)) hξ
    have hαq : 3 * q = α := by dsimp [q]; ring
    exact normInertialEnergy_hasDerivAt (q := q) (ht₀.trans ht.1) hxt hvt hAbsDeriv
      (abs_mul_eq_of_subgradient hξ) (by rwa [hαq])

private theorem normInertialEnergy_bounds {α t₀ : ℝ} {x v a : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hα : 0 ≤ α) (hα3 : α ≤ 3)
    (hx : ∀ t ∈ Ici t₀, HasDerivWithinAt x (v t) (Ici t₀) t)
    (hv : ∀ T > t₀, AbsolutelyContinuousOnInterval v t₀ T)
    (hode : ∀ᵐ t ∂volume.restrict (Ioi t₀), HasDerivAt v (a t) t ∧
      ∃ ξ : ℝ, (∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) ∧
        a t + (α / t) * v t + ξ = 0) :
    ∀ t ≥ t₀, t ^ (2 * (α / 3)) * |x t| ≤ normInertialEnergy (α / 3) x v t ∧
      normInertialEnergy (α / 3) x v t ≤ normInertialEnergy (α / 3) x v t₀ := by
  let q := α / 3
  let E := normInertialEnergy q x v
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  have hbound (t : ℝ) (ht : t₀ ≤ t) : t ^ (2 * q) * |x t| ≤ E t := by
    apply le_add_of_nonneg_right
    exact mul_nonneg (Real.rpow_nonneg (ht₀.le.trans ht) _)
      (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg hq₀ (sub_nonneg.mpr hq₁)) (sq_nonneg _)))
  have henergy (T : ℝ) (hT : t₀ < T) : E T ≤ E t₀ := by
    obtain ⟨hEAC, hderiv⟩ := normInertialEnergy_regular ht₀ hT hx (hv T hT) hode
    have hsign : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), deriv E t ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hderiv] with t ht h
      rw [show deriv E t = _ from h.deriv]
      have hcoef : (2 * q - 2) * q * (q + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq₀) (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (ht₀.trans ht.1).le _) hcoef)
        (sq_nonneg _)
    have hint : (∫ t in t₀..T, deriv E t) ≤ 0 := by
      rw [intervalIntegral.integral_of_le hT.le]
      exact integral_nonpos_of_ae hsign
    rwa [hEAC.integral_deriv_eq_sub, sub_nonpos] at hint
  intro t ht
  exact ⟨hbound t ht, ht.eq_or_lt.elim (fun h => by rw [← h]) (henergy t)⟩

private theorem normInertialEnergy_lower {α : ℝ} {x v a : ℝ → ℝ}
    (hα : 0 ≤ α) (hα3 : α ≤ 3)
    (hx : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (v t) (Ici 1) t)
    (hv : ∀ T > (1 : ℝ), AbsolutelyContinuousOnInterval v 1 T)
    (hode : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), HasDerivAt v (a t) t ∧
      ∃ ξ : ℝ, (∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) ∧
        a t + (α / t) * v t + ξ = 0) :
    let q := α / 3
    let E := normInertialEnergy q x v
    ∀ t ≥ 1, E 1 - q * (q + 1) * (E 1) ^ 2 ≤ E t := by
  intro q E T hT
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  let K := q * (q + 1) * (E 1) ^ 2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  rcases hT.eq_or_lt with rfl | hT
  · exact sub_le_self _ hK
  obtain ⟨hAC, hderiv⟩ := normInertialEnergy_regular one_pos hT hx (hv T hT) hode
  have hinterval : uIcc (1 : ℝ) T = Icc 1 T := uIcc_of_le hT.le
  have hpow : AbsolutelyContinuousOnInterval (fun t : ℝ => t ^ (2 * q - 2)) 1 T :=
    (contDiffOn_id.rpow_const_of_ne fun t ht =>
      (one_pos.trans_le ((hinterval ▸ ht : t ∈ Icc 1 T).1)).ne').absolutelyContinuousOnInterval
  let F := fun t : ℝ => E t - K * t ^ (2 * q - 2)
  have hFAC : AbsolutelyContinuousOnInterval F 1 T := hAC.sub (hpow.const_mul K)
  have hsign : ∀ᵐ t ∂volume.restrict (Ioc (1 : ℝ) T), 0 ≤ deriv F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hderiv] with t ht hd
    have ht₀ : 0 < t := one_pos.trans ht.1
    have hb := normInertialEnergy_bounds one_pos hα hα3 hx hv hode t ht.1.le
    have hxt : |x t| ≤ E 1 := by
      calc
        |x t| ≤ t ^ (2 * q) * |x t| :=
          le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow ht.1.le (by positivity))
        _ ≤ E 1 := hb.1.trans hb.2
    have hsq : (x t) ^ 2 ≤ (E 1) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hxt 2
    have hF : HasDerivAt F
        (t ^ (2 * q - 3) * ((2 * q - 2) * q * (q + 1)) * (x t) ^ 2 -
          K * ((2 * q - 2) * t ^ (2 * q - 2 - 1))) t :=
      hd.sub ((Real.hasDerivAt_rpow_const (p := 2 * q - 2)
        (Or.inl ht₀.ne')).const_mul K)
    rw [hF.deriv, show 2 * q - 2 - 1 = 2 * q - 3 by ring]
    change 0 ≤ t ^ (2 * q - 3) * ((2 * q - 2) * q * (q + 1)) * (x t) ^ 2 -
      K * ((2 * q - 2) * t ^ (2 * q - 3))
    have hproduct : 0 ≤
        t ^ (2 * q - 3) * ((2 - 2 * q) * q * (q + 1)) * ((E 1) ^ 2 - (x t) ^ 2) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht₀.le _)
        (mul_nonneg (mul_nonneg (by linarith) hq₀) (by positivity))) (sub_nonneg.mpr hsq)
    dsimp only [K]
    linarith only [show
      t ^ (2 * q - 3) * ((2 * q - 2) * q * (q + 1)) * (x t) ^ 2 -
        q * (q + 1) * (E 1) ^ 2 * ((2 * q - 2) * t ^ (2 * q - 3)) =
      t ^ (2 * q - 3) * ((2 - 2 * q) * q * (q + 1)) * ((E 1) ^ 2 - (x t) ^ 2) by ring,
      hproduct]
  have hint : 0 ≤ ∫ t in (1 : ℝ)..T, deriv F t := by
    rw [intervalIntegral.integral_of_le hT.le]
    exact integral_nonneg_of_ae hsign
  rw [hFAC.integral_deriv_eq_sub, sub_nonneg] at hint
  calc
    E 1 - K = F 1 := by simp [F]
    _ ≤ F T := hint
    _ ≤ E T := sub_le_self _ (mul_nonneg hK (Real.rpow_nonneg (one_pos.trans hT).le _))

/-- Every scalar norm trajectory obeys the subcritical upper rate. -/
theorem remark_3_3_norm_upper_rate {α t₀ : ℝ} {x : ℝ → ℝ}
    (ht₀ : 0 < t₀) (hα : 0 < α) (hα3 : α ≤ 3)
    (hpath : IsNormInertialTrajectory α t₀ x) :
    HasObjectiveUpperRate (fun t => |x t|) (2 * α / 3) t₀ := by
  obtain ⟨v, a, hx, hv, hode⟩ := hpath
  let q := α / 3
  let E := normInertialEnergy q x v
  have hbound := normInertialEnergy_bounds ht₀ hα.le hα3 hx hv hode
  refine ⟨E t₀, (by positivity : 0 ≤ t₀ ^ (2 * q) * |x t₀|).trans (hbound t₀ le_rfl).1,
    t₀, le_rfl, fun t ht => ?_⟩
  have hp : 2 * α / 3 = 2 * q := by dsimp [q]; ring
  rw [abs_abs, hp, Real.rpow_neg (ht₀.le.trans ht), ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (ht₀.trans_le ht) _)).mpr
    (by rw [mul_comm]; exact (hbound t ht).1.trans (hbound t ht).2)

private theorem hasObjectiveLowerRate_of_normInertialEnergy {q : ℝ} {x v : ℝ → ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hx : ∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (v t) (Ici 1) t)
    {B : ℝ} (hB : 0 < B) (henergy : ∀ t ≥ 1, B ≤ normInertialEnergy q x v t) :
    HasObjectiveLowerRate (fun t => |x t|) (2 * q) := by
  let c := min 1 B / 100
  have hc : 0 < c := div_pos (lt_min one_pos hB) (by norm_num)
  have hc₁ : c ≤ 1 / 100 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hcB : 100 * c ≤ B := by
    dsimp only [c]
    linarith [min_le_right (1 : ℝ) B]
  refine ⟨c, hc, fun T => ?_⟩
  by_contra! h
  let s := max 1 T
  have hs : 1 ≤ s := le_max_left _ _
  have hsT : T ≤ s := le_max_right _ _
  have hs₀ : 0 < s := one_pos.trans_le hs
  have small (t : ℝ) (ht : s ≤ t) : |x t| ≤ c * t ^ (-(2 * q)) := by
    simpa only [abs_abs] using (h t (hsT.trans ht) (hs₀.trans_le ht)).le
  have hdiff (t : ℝ) (ht : 1 < t) : HasDerivAt x (v t) t :=
    (hx t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hs₁ : s < s + 1 := by linarith
  have hcont : ContinuousOn x (Icc s (s + 1)) := fun t ht =>
    (hx t (hs.trans ht.1)).continuousWithinAt.mono (fun _ hu => hs.trans hu.1)
  obtain ⟨t, ht, hvel⟩ := exists_hasDerivAt_eq_slope x v hs₁ hcont
    (fun t ht => hdiff t (hs.trans_lt ht.1))
  have ht₁ : 1 ≤ t := hs.trans ht.1.le
  have ht₀ : 0 < t := one_pos.trans_le ht₁
  have hv : |v t| ≤ 2 * (c * s ^ (- (2 * q))) := by
    have hright : |x (s + 1)| ≤ c * s ^ (- (2 * q)) := (small _ hs₁.le).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs₀ hs₁.le (by linarith)) hc.le)
    rw [hvel, show s + 1 - s = 1 from by ring, div_one]
    linarith [abs_sub (x (s + 1)) (x s), small s le_rfl]
  have hxp : t ^ (2 * q) * |x t| ≤ c := by
    calc
      _ ≤ t ^ (2 * q) * (c * t ^ (-(2 * q))) :=
        mul_le_mul_of_nonneg_left (small t ht.1.le) (by positivity)
      _ = c := by rw [mul_left_comm, ← Real.rpow_add ht₀, add_neg_cancel, Real.rpow_zero, mul_one]
  have hxt : |x t| ≤ c :=
    (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow ht₁ (by positivity))).trans hxp
  have htp : t ^ q ≤ 2 * s ^ q := by
    calc
      _ ≤ (2 * s) ^ q := Real.rpow_le_rpow ht₀.le (by linarith [ht.2]) hq₀
      _ = (2 : ℝ) ^ q * s ^ q := Real.mul_rpow (by norm_num) hs₀.le
      _ ≤ 2 * s ^ q := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq₁)
        (by positivity)
  have hvp : t ^ q * |v t| ≤ 4 * c := by
    calc
      _ ≤ (2 * s ^ q) * (2 * (c * s ^ (-(2 * q)))) :=
        mul_le_mul htp hv (abs_nonneg _) (by positivity)
      _ = 4 * c * s ^ (-q) := by
        have hsadd : s ^ q * s ^ (-(2 * q)) = s ^ (-q) := by
          rw [← Real.rpow_add hs₀]
          congr 1
          ring
        rw [← hsadd]
        ring
      _ ≤ 4 * c := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr hq₀))
  let y := t ^ (q - 1) * x t
  let w := t ^ q * v t
  have hy : |y| ≤ c := by
    rw [show |y| = t ^ (q - 1) * |x t| from abs_mul _ _ |>.trans
      (by rw [abs_of_nonneg (Real.rpow_nonneg ht₀.le _)])]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht₁ (sub_nonpos.mpr hq₁))).trans hxt
  have hw : |w| ≤ 4 * c := by
    dsimp only [w]
    rwa [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht₀.le _)]
  have hEy : normInertialEnergy q x v t =
      t ^ (2 * q) * |x t| + (2 * q * y + w) ^ 2 / 2 + q * (1 - q) * y ^ 2 := by
    have hshift : t ^ (q - 1) * t = t ^ q := by
      rw [← Real.rpow_add_one ht₀.ne', show q - 1 + 1 = q by ring]
    have hsquare : t ^ (2 * q - 2) = (t ^ (q - 1)) ^ 2 := by
      rw [pow_two, ← Real.rpow_add ht₀, show q - 1 + (q - 1) = 2 * q - 2 by ring]
    dsimp only [normInertialEnergy, y, w]
    rw [hsquare, ← hshift]
    ring
  have hz : |2 * q * y + w| ≤ 6 * c := by
    calc
      _ ≤ |2 * q * y| + |w| := abs_add_le _ _
      _ = 2 * q * |y| + |w| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * q)]
      _ ≤ 2 * c + 4 * c :=
        add_le_add ((mul_le_mul_of_nonneg_left hy (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hc.le)) hw
      _ = _ := by ring
  have hzsq : (2 * q * y + w) ^ 2 ≤ (6 * c) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hysq : y ^ 2 ≤ c ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hcoef : q * (1 - q) ≤ 1 :=
    (mul_le_of_le_one_right hq₀ (by linarith)).trans hq₁
  have hlast : q * (1 - q) * y ^ 2 ≤ c ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hcoef).trans hysq
  have hsmallE : normInertialEnergy q x v t ≤ c + 19 * c ^ 2 := by
    rw [hEy]
    nlinarith only [hxp, hzsq, hlast]
  have hcsq : c ^ 2 ≤ c := by nlinarith [mul_nonneg hc.le (show 0 ≤ 1 - c by linarith)]
  linarith [henergy t ht₁]

private structure NormPositiveArc (α s u w : ℝ) where
  stop : ℝ
  start_lt_stop : s < stop
  pos : ℝ → ℝ
  vel : ℝ → ℝ
  pos_start : pos s = u
  vel_start : vel s = w
  pos_stop : pos stop = 0
  vel_stop_neg : vel stop < 0
  pos_pos : ∀ t ∈ Ioo s stop, 0 < pos t
  pos_deriv : ∀ t ∈ Icc s stop, HasDerivAt pos (vel t) t
  vel_deriv : ∀ t ∈ Icc s stop, HasDerivAt vel (-(α / t) * vel t - 1) t

private theorem normPositiveArc_nonempty {α s u w : ℝ} (hα : 0 < α)
    (hs : 1 ≤ s) (hu : 0 ≤ u) (hw : 0 ≤ w) (hstart : 0 < u ∨ 0 < w) :
    Nonempty (NormPositiveArc α s u w) := by
  have hs₀ : 0 < s := one_pos.trans_le hs
  let C := s ^ α * w + s ^ (α + 1) / (α + 1)
  let V := fun t : ℝ => C * t ^ (-α) - t / (α + 1)
  let X := fun t : ℝ => u + ∫ τ in s..t, V τ
  have hα₁ : 0 < α + 1 := by linarith
  have hC : 0 < C := add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hvel0 : V s = w := by
    dsimp only [V, C]
    rw [Real.rpow_add_one hs₀.ne', Real.rpow_neg hs₀.le]
    field_simp [hs₀.ne', (Real.rpow_pos_of_pos hs₀ α).ne', hα₁.ne']
    ring
  have hvel (t : ℝ) (ht : 0 < t) : HasDerivAt V (-(α / t) * V t - 1) t := by
    have hd : HasDerivAt V (C * ((-α) * t ^ (-α - 1)) - 1 / (α + 1)) t :=
      ((Real.hasDerivAt_rpow_const (p := -α) (Or.inl ht.ne')).const_mul C).sub
        ((hasDerivAt_id t).div_const (α + 1))
    convert hd using 1
    have hpow : t ^ (-α - 1) = t ^ (-α) / t := by
      apply (eq_div_iff ht.ne').mpr
      rw [← Real.rpow_add_one ht.ne', show -α - 1 + 1 = -α by ring]
    rw [hpow]
    dsimp only [V]
    field_simp [ht.ne', hα₁.ne']
    ring
  have hVcont : ContinuousOn V (Ioi 0) := fun t ht =>
    (hvel t ht).continuousAt.continuousWithinAt
  have hpos (t : ℝ) (ht : 0 < t) : HasDerivAt X (V t) t := by
    have hsub : uIcc s t ⊆ Ioi 0 := fun r hr =>
      (lt_min hs₀ ht).trans_le hr.1
    have hint : IntervalIntegrable V volume s t :=
      (hVcont.mono hsub).intervalIntegrable
    have hcont := (hvel t ht).continuousAt
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hVcont t ht) hcont).const_add u
  have hpos0 : X s = u := by simp [X]
  have hXcont : ContinuousOn X (Ici s) := fun t ht =>
    (hpos t (hs₀.trans_le ht)).continuousAt.continuousWithinAt
  have hvanti : StrictAntiOn V (Ici s) := by
    intro t ht r hr htr
    have hpow := Real.rpow_le_rpow_of_nonpos (hs₀.trans_le ht) htr.le (neg_nonpos.mpr hα.le)
    have hmul := mul_le_mul_of_nonneg_left hpow hC.le
    have hdiv := div_lt_div_of_pos_right htr hα₁
    change C * r ^ (-α) - r / (α + 1) < C * t ^ (-α) - t / (α + 1)
    linarith
  have hlocal : ∃ d > s, ∀ t ∈ Ioc s d, 0 < X t := by
    have hextract {P : ℝ → Prop} (h : ∀ᶠ t in nhds s, P t) :
        ∃ d > s, ∀ t ∈ Icc s d, P t := by
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h
      refine ⟨s + ε / 2, by linarith, fun t ht => hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    rcases hstart with hu' | hw'
    · obtain ⟨d, hd, hX⟩ := hextract
        ((hpos s hs₀).continuousAt.eventually (lt_mem_nhds (hpos0 ▸ hu')))
      exact ⟨d, hd, fun t ht => hX t ⟨ht.1.le, ht.2⟩⟩
    · obtain ⟨d, hd, hV⟩ := hextract
        ((hvel s hs₀).continuousAt.eventually (lt_mem_nhds (hvel0 ▸ hw')))
      refine ⟨d, hd, fun t ht => ?_⟩
      obtain ⟨r, hr, hratio⟩ := exists_hasDerivAt_eq_slope X V ht.1
        (hXcont.mono Icc_subset_Ici_self) fun r hr => hpos r (hs₀.trans hr.1)
      have hvr := hV r ⟨hr.1.le, hr.2.le.trans ht.2⟩
      rw [hratio, div_pos_iff_of_pos_right (sub_pos.mpr ht.1), hpos0] at hvr
      linarith
  obtain ⟨d, hd, hpositive⟩ := hlocal
  have hneg : ∃ t ≥ d, X t ≤ 0 := by
    let L := max d ((C + 1) * (α + 1))
    have hLd : d ≤ L := le_max_left _ _
    have hLs : s ≤ L := hd.le.trans hLd
    have hvneg : ∀ t ≥ L, V t ≤ -1 := by
      intro t ht
      have ht₁ : 1 ≤ t := hs.trans (hLs.trans ht)
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos ht₁ (neg_nonpos.mpr hα.le)
      have hCbound := mul_le_of_le_one_right hC.le hpow
      have hquot := (le_div_iff₀ hα₁).mpr ((le_max_right d _).trans ht)
      change C * t ^ (-α) - t / (α + 1) ≤ -1
      linarith
    let t := L + (max (X L) 0 + 1)
    have hLt : L < t := by dsimp only [t]; linarith [le_max_right (X L) (0 : ℝ)]
    refine ⟨t, hLd.trans hLt.le, ?_⟩
    obtain ⟨r, hr, hratio⟩ := exists_hasDerivAt_eq_slope X V hLt
      (hXcont.mono fun z hz => hLs.trans hz.1) fun z hz => hpos z (hs₀.trans_le (hLs.trans hz.1.le))
    have hrv := hvneg r hr.1.le
    rw [hratio, div_le_iff₀ (sub_pos.mpr hLt)] at hrv
    dsimp only [t] at hrv ⊢
    linarith [le_max_left (X L) (0 : ℝ)]
  let S := {t ∈ Ici d | X t ≤ 0}
  have hSne : S.Nonempty := hneg
  have hSb : BddBelow S := ⟨d, fun _ ht => ht.1⟩
  have hSc : IsClosed S := by
    have hXd := (hXcont.mono (Ici_subset_Ici.mpr hd.le)).restrict
    apply (isClosed_Ici (a := d)).inter_preimage_val_iff.mp
    exact isClosed_Iic.preimage hXd
  let r := sInf S
  have hr : r ∈ S := hSc.csInf_mem hSne hSb
  have hsr : s < r := hd.trans_le hr.1
  have hXp : ∀ t ∈ Ioo s r, 0 < X t := by
    intro t ht
    by_cases htd : t ≤ d
    · exact hpositive t ⟨ht.1, htd⟩
    · exact lt_of_not_ge fun hXt => (not_le_of_gt ht.2) (csInf_le hSb ⟨le_of_not_ge htd, hXt⟩)
  have hXr : X r = 0 := by
    refine le_antisymm hr.2 (le_of_not_gt fun hXr => ?_)
    have hnear := (hpos r (hs₀.trans hsr)).continuousAt.eventually (gt_mem_nhds hXr)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
    let t := r - min ((r - s) / 2) (ε / 2)
    have hδ : 0 < min ((r - s) / 2) (ε / 2) :=
      lt_min (by linarith) (by linarith)
    have hts : s < t := by dsimp only [t]; linarith [min_le_left ((r - s) / 2) (ε / 2)]
    have htr : t < r := by dsimp only [t]; linarith
    have htd : t ∈ Metric.ball r ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr htr)]
      dsimp only [t]
      linarith [min_le_right ((r - s) / 2) (ε / 2)]
    exact (not_lt_of_gt (hXp t ⟨hts, htr⟩)) (hball htd)
  have hVr : V r < 0 := by
    obtain ⟨t, ht, hratio⟩ := exists_hasDerivAt_eq_slope X V hsr
      (hXcont.mono Icc_subset_Ici_self) fun t ht => hpos t (hs₀.trans ht.1)
    have hVt : V t ≤ 0 := by
      rw [hratio, hXr, hpos0]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    exact (hvanti ht.1.le hsr.le ht.2).trans_le hVt
  exact ⟨⟨r, hsr, X, V, hpos0, hvel0, hXr, hVr, hXp,
    fun t ht => hpos t (hs₀.trans_le ht.1), fun t ht => hvel t (hs₀.trans_le ht.1)⟩⟩

private theorem NormPositiveArc.energy_bounds {α s w : ℝ}
    (A : NormPositiveArc α s 0 w) (hα : 0 ≤ α) (hs : 1 ≤ s) :
    (∀ t ∈ Icc s A.stop, |A.vel t| ≤ |w|) ∧
    s ^ (2 * α) * w ^ 2 ≤ A.stop ^ (2 * α) * (A.vel A.stop) ^ 2 := by
  let E := fun t : ℝ => A.pos t + (A.vel t) ^ 2 / 2
  have hs₀ : 0 < s := one_pos.trans_le hs
  have hE (t : ℝ) (ht : t ∈ Icc s A.stop) :
      HasDerivAt E (-(α / t) * (A.vel t) ^ 2) t := by
    convert (A.pos_deriv t ht).add (((A.vel_deriv t ht).pow 2).div_const 2) using 1
    ring
  have hEp (t : ℝ) (ht : t ∈ Icc s A.stop) :
      HasDerivAt (fun r => r ^ (2 * α) * E r)
        ((2 * α) * t ^ (2 * α - 1) * A.pos t) t := by
    have ht₀ := (hs₀.trans_le ht.1).ne'
    convert (Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl ht₀)).mul (hE t ht) using 1
    have hpow : t ^ (2 * α) = t ^ (2 * α - 1) * t := by
      rw [← Real.rpow_add_one ht₀, show 2 * α - 1 + 1 = 2 * α by ring]
    rw [hpow]
    dsimp only [E]
    field_simp [ht₀]
    ring
  have hpos : ∀ t ∈ Icc s A.stop, 0 ≤ A.pos t := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, A.pos_start]
    rcases ht.2.eq_or_lt with h' | h'
    · rw [h', A.pos_stop]
    exact (A.pos_pos t ⟨h, h'⟩).le
  have hanti : AntitoneOn E (Icc s A.stop) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hE t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg hα (hs₀.trans_le (interior_subset ht).1).le)) (sq_nonneg _)
  have hmono : MonotoneOn (fun t => t ^ (2 * α) * E t) (Icc s A.stop) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (hEp t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hEp t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hs₀.trans_le ht'.1).le _))
      (hpos t ht')
  have hstart : s ∈ Icc s A.stop := ⟨le_rfl, A.start_lt_stop.le⟩
  have hstop : A.stop ∈ Icc s A.stop := ⟨A.start_lt_stop.le, le_rfl⟩
  constructor
  · intro t ht
    have hb := hanti hstart ht ht.1
    dsimp only [E] at hb
    rw [A.pos_start, A.vel_start] at hb
    have hsq : (A.vel t) ^ 2 ≤ w ^ 2 := by linarith [hpos t ht]
    exact sq_le_sq.mp hsq
  · have hb := hmono hstart hstop A.start_lt_stop.le
    dsimp only [E] at hb
    rw [A.pos_start, A.vel_start, A.pos_stop, zero_add, zero_add] at hb
    linarith only [show s ^ (2 * α) * (w ^ 2 / 2) = s ^ (2 * α) * w ^ 2 / 2 by ring,
      show A.stop ^ (2 * α) * ((A.vel A.stop) ^ 2 / 2) =
        A.stop ^ (2 * α) * (A.vel A.stop) ^ 2 / 2 by ring, hb]

private theorem NormPositiveArc.vel_lipschitz {α s w : ℝ}
    (A : NormPositiveArc α s 0 w) (hα : 0 ≤ α) (hs : 1 ≤ s) {W : ℝ}
    (hW : |w| ≤ W) :
    ∀ t ∈ Icc s A.stop, ∀ r ∈ Icc s A.stop,
      |A.vel r - A.vel t| ≤ (α * W + 1) * |r - t| := by
  have hb := (A.energy_bounds hα hs).1
  have hW₀ := (abs_nonneg w).trans hW
  suffices hle : ∀ t ∈ Icc s A.stop, ∀ r ∈ Icc s A.stop, t ≤ r →
      |A.vel r - A.vel t| ≤ (α * W + 1) * |r - t| by
    intro t ht r hr
    rcases le_total t r with h | h
    · exact hle t ht r hr h
    · simpa only [abs_sub_comm] using hle r hr t ht h
  intro t ht r hr htr
  rcases htr.eq_or_lt with rfl | htr
  · simp
  obtain ⟨z, hz, heq⟩ := exists_hasDerivAt_eq_slope A.vel
    (fun x => -(α / x) * A.vel x - 1) htr
    (fun z hz => (A.vel_deriv z ⟨ht.1.trans hz.1, hz.2.trans hr.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => A.vel_deriv z ⟨ht.1.trans hz.1.le, hz.2.le.trans hr.2⟩)
  have hz' : z ∈ Icc s A.stop := ⟨ht.1.trans hz.1.le, hz.2.le.trans hr.2⟩
  have hz₁ := hs.trans hz'.1
  have hz₀ := one_pos.trans_le hz₁
  have hd : α / z ≤ α := (div_le_iff₀ hz₀).mpr (le_mul_of_one_le_right hα hz₁)
  have hderiv : |-(α / z) * A.vel z - 1| ≤ α * W + 1 := by
    calc
      _ ≤ |-(α / z) * A.vel z| + |(1 : ℝ)| := abs_sub _ _
      _ = (α / z) * |A.vel z| + 1 :=
        by rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hα hz₀.le), abs_one]
      _ ≤ _ := add_le_add_left (mul_le_mul hd ((hb z hz').trans hW) (abs_nonneg _) hα) _
  rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr htr.ne'))] at hderiv
  exact hderiv

private structure NormArcStart where
  time : ℝ
  speed : ℝ
  time_ge_one : 1 ≤ time
  speed_pos : 0 < speed

private noncomputable def NormArcStart.arc {α : ℝ} (hα : 0 < α) (s : NormArcStart) :
    NormPositiveArc α s.time 0 s.speed :=
  Classical.choice (normPositiveArc_nonempty hα s.time_ge_one le_rfl s.speed_pos.le
    (Or.inr s.speed_pos))

private noncomputable def NormArcStart.next {α : ℝ} (hα : 0 < α) (s : NormArcStart) :
    NormArcStart :=
  let A := s.arc hα
  ⟨A.stop, -A.vel A.stop, s.time_ge_one.trans A.start_lt_stop.le, neg_pos.mpr A.vel_stop_neg⟩

private theorem normArcTimes_unbounded {α : ℝ} (hα : 0 < α) (R : ℕ → NormArcStart)
    (hstart : (R 0).time = 1) (hnext : ∀ n, R (n + 1) = (R n).next hα) :
    ∀ T : ℝ, ∃ n, T < (R n).time := by
  let s := fun n => (R n).time
  let w := fun n => (R n).speed
  let A := fun n => (R n).arc hα
  have hstop (n : ℕ) : (A n).stop = s (n + 1) := by
    change _ = (R (n + 1)).time
    rw [hnext]
    rfl
  have hvel (n : ℕ) : (A n).vel (A n).stop = -w (n + 1) := by
    change _ = -(R (n + 1)).speed
    rw [hnext]
    exact (neg_neg _).symm
  have hinc (n : ℕ) : s n < s (n + 1) := hstop n ▸ (A n).start_lt_stop
  have hsup (n : ℕ) : w n ≤ w 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := ((A n).energy_bounds hα.le (R n).time_ge_one).1
        (A n).stop ⟨(A n).start_lt_stop.le, le_rfl⟩
      change |(A n).vel (A n).stop| ≤ |w n| at h
      rw [hvel, abs_neg, abs_of_pos (R (n + 1)).speed_pos, abs_of_pos (R n).speed_pos] at h
      exact h.trans ih
  have hweight (n : ℕ) : (w 0) ^ 2 ≤ (s n) ^ (2 * α) * (w n) ^ 2 := by
    induction n with
    | zero => simp [s, hstart]
    | succ n ih =>
      have h := ((A n).energy_bounds hα.le (R n).time_ge_one).2
      change (s n) ^ (2 * α) * (w n) ^ 2 ≤ (A n).stop ^ (2 * α) * ((A n).vel (A n).stop) ^ 2 at h
      rw [hvel, hstop, neg_sq] at h
      exact ih.trans h
  intro T
  by_contra! hT
  have hT₁ : 1 ≤ T := by simpa [s, hstart] using hT 0
  have hT₀ : 0 < T := one_pos.trans_le hT₁
  let δ := (w 0) ^ 2 / (T ^ (2 * α) * w 0)
  have hden : 0 < T ^ (2 * α) * w 0 :=
    mul_pos (Real.rpow_pos_of_pos hT₀ _) (R 0).speed_pos
  have hδ : 0 < δ := div_pos (pow_pos (R 0).speed_pos _) hden
  have hlower (n : ℕ) : δ ≤ w n := by
    apply (div_le_iff₀ hden).mpr
    calc
      (w 0) ^ 2 ≤ (s n) ^ (2 * α) * (w n) ^ 2 := hweight n
      _ ≤ T ^ (2 * α) * (w n) ^ 2 := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (one_pos.trans_le (R n).time_ge_one).le (hT n) (by positivity)) (sq_nonneg _)
      _ ≤ T ^ (2 * α) * (w n * w 0) := mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_mul_of_nonneg_left (hsup n) (R n).speed_pos.le)
        (Real.rpow_nonneg hT₀.le _)
      _ = _ := by ring
  let K := α * w 0 + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hα.le (R 0).speed_pos.le) one_pos
  have hstep (n : ℕ) : δ / K ≤ s (n + 1) - s n := by
    have hW : |(R n).speed| ≤ w 0 := by rw [abs_of_pos (R n).speed_pos]; exact hsup n
    have h := (A n).vel_lipschitz hα.le (R n).time_ge_one hW
      (s n) ⟨le_rfl, (A n).start_lt_stop.le⟩ (A n).stop ⟨(A n).start_lt_stop.le, le_rfl⟩
    change |(A n).vel (A n).stop - (A n).vel (s n)| ≤ K * |(A n).stop - s n| at h
    rw [hvel, (A n).vel_start, hstop, abs_of_nonneg (sub_nonneg.mpr (hinc n).le),
      abs_of_nonpos (by linarith [(R (n + 1)).speed_pos, (R n).speed_pos])] at h
    exact (div_le_iff₀ hK).mpr (by linarith [hlower n, (R (n + 1)).speed_pos])
  have hlin (n : ℕ) : (n : ℝ) * (δ / K) + 1 ≤ s n := by
    induction n with
    | zero => simp [s, hstart]
    | succ n ih => rw [Nat.cast_succ]; linarith [hstep n]
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (δ / K))
  have hn' := (div_lt_iff₀ (div_pos hδ hK)).mp hn
  linarith [hlin n, hT n]

private theorem normInertialTrajectory_exists {α : ℝ} (hα : 0 < α) :
    ∃ x v a : ℝ → ℝ, x 1 = 0 ∧ v 1 = 1 / 2 ∧
      (∀ t ∈ Ici (1 : ℝ), HasDerivWithinAt x (v t) (Ici 1) t) ∧
      (∀ T > (1 : ℝ), AbsolutelyContinuousOnInterval v 1 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), HasDerivAt v (a t) t ∧
        ∃ ξ : ℝ, (∀ y : ℝ, |x t| + ξ * (y - x t) ≤ |y|) ∧ a t + (α / t) * v t + ξ = 0 := by
  classical
  let R : ℕ → NormArcStart := Nat.rec ⟨1, 1 / 2, le_rfl, by norm_num⟩
    (fun _ r => r.next hα)
  let s := fun n => (R n).time
  let w := fun n => (R n).speed
  let A := fun n => (R n).arc hα
  let σ := fun n : ℕ => (-1 : ℝ) ^ n
  have hs₀ : s 0 = 1 := rfl
  have hw₀ : w 0 = 1 / 2 := rfl
  have hstop (n : ℕ) : (A n).stop = s (n + 1) := rfl
  have hvel (n : ℕ) : (A n).vel (A n).stop = -w (n + 1) := (neg_neg _).symm
  have hstep (n : ℕ) : s n < s (n + 1) := hstop n ▸ (A n).start_lt_stop
  have hmono : StrictMono s := strictMono_nat_of_lt_succ hstep
  have hσ (n : ℕ) : |σ n| = 1 := by simp [σ, abs_pow]
  have hσsq (n : ℕ) : (σ n) ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hσsucc (n : ℕ) : σ (n + 1) = -σ n := by simp [σ, pow_succ]
  have hreach (t : ℝ) : ∃ n, t < s (n + 1) := by
    obtain ⟨n, hn⟩ := normArcTimes_unbounded hα R hs₀ (fun _ => rfl) t
    exact ⟨n, hn.trans (hstep n)⟩
  let index := fun t : ℝ => Nat.find (hreach t)
  let v₀ := fun t : ℝ => σ (index t) * (A (index t)).vel t
  have hindex (n : ℕ) {t : ℝ} (ht : t ∈ Ico (s n) (s (n + 1))) : index t = n := by
    exact (Nat.find_eq_iff (hreach t)).mpr
      ⟨ht.2, fun m hm => not_lt_of_ge ((hmono.monotone (by omega : m + 1 ≤ n)).trans ht.1)⟩
  have hv₀Arc (n : ℕ) (t : ℝ) (ht : t ∈ Icc (s n) (s (n + 1))) :
      v₀ t = σ n * (A n).vel t := by
    rcases ht.2.eq_or_lt with h | h
    · subst t
      have hi := hindex (n + 1) (t := s (n + 1)) ⟨le_rfl, hstep (n + 1)⟩
      rw [show v₀ (s (n + 1)) = σ (index (s (n + 1))) *
        (A (index (s (n + 1)))).vel (s (n + 1)) from rfl, hi, (A (n + 1)).vel_start,
        ← hstop n, hvel, hσsucc]
      ring
    · exact congrArg (fun m => σ m * (A m).vel t) (hindex n ⟨ht.1, h⟩)
  have hsup (n : ℕ) : w n ≤ 1 / 2 := by
    induction n with
    | zero => exact hw₀.le
    | succ n ih =>
      have h := ((A n).energy_bounds hα.le (R n).time_ge_one).1
        (A n).stop ⟨(A n).start_lt_stop.le, le_rfl⟩
      change |(A n).vel (A n).stop| ≤ |w n| at h
      rw [hvel, abs_neg, abs_of_pos (R (n + 1)).speed_pos, abs_of_pos (R n).speed_pos] at h
      exact h.trans ih
  let K : NNReal := ⟨α * (1 / 2) + 1, by positivity⟩
  have hlocal (n : ℕ) {t r : ℝ} (ht : t ∈ Icc (s n) (s (n + 1)))
      (hr : r ∈ Icc (s n) (s (n + 1))) :
      |v₀ r - v₀ t| ≤ (K : ℝ) * |r - t| := by
    rw [hv₀Arc n r hr, hv₀Arc n t ht, ← mul_sub, abs_mul, hσ, one_mul]
    have hW : |(R n).speed| ≤ 1 / 2 := by rw [abs_of_pos (R n).speed_pos]; exact hsup n
    exact (A n).vel_lipschitz hα.le (R n).time_ge_one hW t (by simpa only [hstop] using ht)
      r (by simpa only [hstop] using hr)
  have hfinite (n : ℕ) {t r : ℝ} (ht : 1 ≤ t) (htr : t ≤ r) (hr : r ≤ s (n + 1)) :
      |v₀ r - v₀ t| ≤ (K : ℝ) * (r - t) := by
    induction n generalizing t r with
    | zero =>
      rw [← abs_of_nonneg (sub_nonneg.mpr htr)]
      exact hlocal 0 ⟨hs₀.trans_le ht, htr.trans hr⟩ ⟨hs₀.trans_le (ht.trans htr), hr⟩
    | succ n ih =>
      by_cases hlast : s (n + 1) ≤ t
      · rw [← abs_of_nonneg (sub_nonneg.mpr htr)]
        exact hlocal (n + 1) ⟨hlast, htr.trans hr⟩ ⟨hlast.trans htr, hr⟩
      by_cases hfirst : r ≤ s (n + 1)
      · exact ih ht htr hfirst
      have hts := le_of_not_ge hlast
      have hsr := le_of_not_ge hfirst
      have hl := ih ht hts le_rfl
      have hr' := hlocal (n + 1) ⟨le_rfl, (hstep (n + 1)).le⟩ ⟨hsr, hr⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hsr)] at hr'
      calc
        |v₀ r - v₀ t| ≤ |v₀ r - v₀ (s (n + 1))| + |v₀ (s (n + 1)) - v₀ t| := abs_sub_le _ _ _
        _ ≤ (K : ℝ) * (r - s (n + 1)) + (K : ℝ) * (s (n + 1) - t) := add_le_add hr' hl
        _ = _ := by ring
  have hlip : LipschitzOnWith K v₀ (Ici 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro t ht r hr
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t r with h | h
    · obtain ⟨n, hn⟩ := hreach r
      rw [abs_sub_comm (v₀ t), abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hfinite n ht h hn.le
    · obtain ⟨n, hn⟩ := hreach t
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hfinite n hr h hn.le
  let v := fun t : ℝ => v₀ (max t 1)
  have hv_eq (t : ℝ) (ht : 1 ≤ t) : v t = v₀ t := by simp only [v, max_eq_left ht]
  have hvLip : LipschitzWith K v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro t r
    have hclip := (LipschitzWith.id.max_const (1 : ℝ)).dist_le_mul t r
    rw [NNReal.coe_one, one_mul] at hclip
    exact (hlip.dist_le_mul (max t 1) (le_max_right t 1) (max r 1) (le_max_right r 1)).trans
      (mul_le_mul_of_nonneg_left hclip K.coe_nonneg)
  have hvArc (n : ℕ) (t : ℝ) (ht : t ∈ Icc (s n) (s (n + 1))) :
      v t = σ n * (A n).vel t :=
    (hv_eq t ((R n).time_ge_one.trans ht.1)).trans (hv₀Arc n t ht)
  let x := fun t : ℝ => ∫ τ in (1 : ℝ)..t, v τ
  have hvC := hvLip.continuous
  have hxderiv (t : ℝ) : HasDerivAt x (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hvC.intervalIntegrable _ _)
      (hvC.stronglyMeasurableAtFilter volume (nhds t)) hvC.continuousAt
  have hxArcDiff (n : ℕ) (t : ℝ) (ht : t ∈ Icc (s n) (s (n + 1))) :
      x t - x (s n) = σ n * (A n).pos t := by
    have hpos' (r : ℝ) (hr : r ∈ uIcc (s n) t) :
        HasDerivAt (fun y => σ n * (A n).pos y) (v r) r := by
      have hr' : r ∈ Icc (s n) (s (n + 1)) := by
        rw [uIcc_of_le ht.1] at hr
        exact ⟨hr.1, hr.2.trans ht.2⟩
      rw [hvArc n r hr']
      exact ((A n).pos_deriv r (by simpa only [hstop] using hr')).const_mul (σ n)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hpos' r hr) (hvC.intervalIntegrable (s n) t)
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hxderiv r) (hvC.intervalIntegrable (s n) t)
    rw [(A n).pos_start, mul_zero, sub_zero] at h1
    exact h2.symm.trans h1
  have hzero (n : ℕ) : x (s n) = 0 := by
    induction n with
    | zero => simp [x, hs₀]
    | succ n ih =>
      have h := hxArcDiff n _ ⟨(hstep n).le, le_rfl⟩
      rw [ih, sub_zero, ← hstop n, (A n).pos_stop, mul_zero] at h
      simpa only [hstop] using h
  refine ⟨x, v, deriv v, by simp [x], ?_, fun t _ => (hxderiv t).hasDerivWithinAt,
    fun T _ => hvLip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  · have h := hvArc 0 (s 0) ⟨le_rfl, (hstep 0).le⟩
    rw [show (A 0).vel (s 0) = w 0 from (A 0).vel_start, hw₀, hs₀] at h
    simpa [σ] using h
  have hnoend : ∀ᵐ t ∂volume, t ∉ range s := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using (countable_range s).measure_zero volume
  filter_upwards [ae_restrict_of_ae hnoend (s := Ioi (1 : ℝ)),
    ae_restrict_mem measurableSet_Ioi] with t hne ht₀
  let n := index t
  have hnright : t < s (n + 1) := Nat.find_spec (hreach t)
  have hnleft : s n < t := by
    refine lt_of_le_of_ne (show s (index t) ≤ t from ?_) (fun h => hne ⟨n, h⟩)
    cases he : index t with
    | zero => exact hs₀.trans_le ht₀.le
    | succ m =>
      have hm : m < index t := by rw [he]; exact Nat.lt_succ_self m
      exact le_of_not_gt (Nat.find_min (hreach t) hm)
  have ht : t ∈ Ioo (s n) (s (n + 1)) := ⟨hnleft, hnright⟩
  have ht' : t ∈ Icc (s n) (s (n + 1)) := ⟨hnleft.le, hnright.le⟩
  have hvd := ((A n).vel_deriv t (by simpa only [hstop] using ht')).const_mul (σ n)
  have hvd' := hvd.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hnleft hnright] with r hr
    exact hvArc n r ⟨hr.1.le, hr.2.le⟩)
  refine ⟨hvd'.deriv.symm ▸ hvd', σ n, ?_, ?_⟩
  · have hpos := (A n).pos_pos t (by simpa only [hstop] using ht)
    have hxeq : x t = σ n * (A n).pos t := by simpa only [hzero, sub_zero] using hxArcDiff n t ht'
    rw [hxeq, abs_mul, hσ, one_mul, abs_of_pos hpos]
    intro y
    have hbound : σ n * y ≤ |y| := by
      calc
        _ ≤ |σ n * y| := le_abs_self _
        _ = |y| := by rw [abs_mul, hσ, one_mul]
    linarith only [show (A n).pos t + σ n * (y - σ n * (A n).pos t) = σ n * y from by
      linear_combination - (A n).pos t * (hσsq n), hbound]
  · rw [hvd'.deriv, hvArc n t ht']
    ring

/-- The scalar norm attains the subcritical objective exponent at arbitrarily late times. -/
theorem remark_3_3_norm_rate (α : ℝ) (hα : 0 < α) (hα3 : α < 3) :
    ∃ t₀ > 0, ∃ x : ℝ → ℝ,
      IsNormInertialTrajectory α t₀ x ∧
      HasObjectiveUpperRate (fun t => |x t|) (2 * α / 3) t₀ ∧
      HasObjectiveLowerRate (fun t => |x t|) (2 * α / 3) := by
  obtain ⟨x, v, a, hx₀, hv₀, hx, hv, hode⟩ := normInertialTrajectory_exists hα
  have hpath : IsNormInertialTrajectory α 1 x := ⟨v, a, hx, hv, hode⟩
  refine ⟨1, one_pos, x, hpath, remark_3_3_norm_upper_rate one_pos hα hα3.le hpath, ?_⟩
  let q := α / 3
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 1 := by dsimp [q]; linarith
  have hE₀ : normInertialEnergy q x v 1 = 1 / 8 := by
    unfold normInertialEnergy
    rw [hx₀, hv₀]
    norm_num
  have hcoef : q * (q + 1) ≤ 2 := by
    calc
      _ ≤ 1 * 2 := mul_le_mul hq₁ (by linarith) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hB : ∀ t ≥ 1, (1 : ℝ) / 16 ≤ normInertialEnergy q x v t := by
    intro t ht
    have hb := normInertialEnergy_lower hα.le hα3.le hx hv hode
    change ∀ t ≥ 1, normInertialEnergy q x v 1 -
      q * (q + 1) * (normInertialEnergy q x v 1) ^ 2 ≤ normInertialEnergy q x v t at hb
    have h := hb t ht
    rw [hE₀] at h
    linarith only [h, hcoef]
  rw [show 2 * α / 3 = 2 * q by dsimp [q]; ring]
  exact hasObjectiveLowerRate_of_normInertialEnergy hq₀ hq₁ hx (by norm_num) hB

/-- Remark 3.3 records the objective upper bounds and sharpness examples. -/
def remark_3_3 (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Prop :=
  (∀ (t₀ α : ℝ) (f : H → ℝ) (x : ℝ → H), 0 < t₀ → 0 < α → α ≤ 3 →
    ConvexOn ℝ univ f → ContDiff ℝ 2 f → (∃ z, ∀ w, f z ≤ f w) →
    IsUnperturbedInertialTrajectory f α t₀ x →
    HasObjectiveUpperRate (fun t => f (x t) - sInf (range f)) (2 * α / 3) t₀) ∧
  (∀ α : ℝ, 0 < α → α < 3 → ∃ t₀ > 0, ∃ x : ℝ → ℝ,
    IsNormInertialTrajectory α t₀ x ∧ HasObjectiveUpperRate (fun t => |x t|) (2 * α / 3) t₀ ∧
    HasObjectiveLowerRate (fun t => |x t|) (2 * α / 3)) ∧
  (∀ α : ℝ, 3 ≤ α → ∀ R ε : ℝ, 0 < ε →
    ∃ r > max R 2, ∃ p ∈ Ioo 2 (2 + ε), ∃ t₀ > 0, ∃ x : ℝ → ℝ,
      IsUnperturbedInertialTrajectory (fun z => ‖z‖ ^ r) α t₀ x ∧
      HasObjectiveUpperRate (fun t => ‖x t‖ ^ r) p t₀ ∧
      HasObjectiveLowerRate (fun t => ‖x t‖ ^ r) p) ∧
  Remark33PerturbedRate H

theorem remark_3_3_holds (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : remark_3_3 H := by
  refine ⟨?_, remark_3_3_norm_rate, remark_3_3_power_rate, remark_3_3_perturbed_rate H⟩
  intro t₀ α f x ht₀ hα hα3 hf _ hmin hpath
  exact remark_3_3_subcritical_rate t₀ α f x ht₀ hα hα3 hf hmin hpath

end AttouchFadiliKungurtsevHessianDamping2023
