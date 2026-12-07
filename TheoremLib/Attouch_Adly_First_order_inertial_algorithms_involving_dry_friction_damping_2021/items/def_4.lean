import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.ext_def_2

open ERealFunction

/-- The rescaled auxiliary function used by the composite scheme. -/
noncomputable def auxiliaryFunction {H : Type*} [AddCommGroup H] [Module ℝ H]
    (g : H → EReal) (xk : H) (h : ℝ) : H → EReal := fun x => (h⁻¹ : ℝ) * g (xk + h • x)

private theorem ereal_inv_scale_subgradient_iff (h r : ℝ) (hpos : 0 < h) (a b : EReal) :
    ((h⁻¹ : ℝ) * a ≥ (h⁻¹ : ℝ) * b + (r : EReal)) ↔
      a ≥ b + ((h * r : ℝ) : EReal) := by
  have hinv : 0 < h⁻¹ := inv_pos.mpr hpos
  have hreal (s t : ℝ) : h⁻¹ * s + r ≤ h⁻¹ * t ↔ s + h * r ≤ t := by
    constructor
    · intro hst
      calc
        s + h * r = h * (h⁻¹ * s + r) := by field_simp [ne_of_gt hpos]
        _ ≤ h * (h⁻¹ * t) := mul_le_mul_of_nonneg_left hst hpos.le
        _ = t := by field_simp [ne_of_gt hpos]
    · intro hst
      calc
        h⁻¹ * s + r = h⁻¹ * (s + h * r) := by field_simp [ne_of_gt hpos]
        _ ≤ h⁻¹ * t := mul_le_mul_of_nonneg_left hst hinv.le
  induction a using EReal.rec <;> induction b using EReal.rec <;>
    simp [EReal.coe_mul_top_of_pos hinv, EReal.coe_mul_bot_of_pos hinv,
      ← EReal.coe_mul]
  norm_cast
  exact hreal _ _

private theorem ereal_inv_scale_ne_top_bot_iff (h : ℝ) (hpos : 0 < h) (a : EReal) :
    (((h⁻¹ : ℝ) * a ≠ ⊤) ∧ ((h⁻¹ : ℝ) * a ≠ ⊥)) ↔ (a ≠ ⊤ ∧ a ≠ ⊥) := by
  have hinv : 0 < h⁻¹ := inv_pos.mpr hpos
  induction a using EReal.rec <;>
    simp [EReal.coe_mul_top_of_pos hinv, EReal.coe_mul_bot_of_pos hinv,
      ← EReal.coe_mul]

/-- A positive scalar keeps a non-bottom extended-real value away from `-∞`. -/
private theorem inv_mul_ne_bot_of_ne_bot (h : ℝ) (hpos : 0 < h) (a : EReal)
    (ha : a ≠ ⊥) : ((h⁻¹ : ℝ) * a) ≠ ⊥ := by
  have hinv : 0 < h⁻¹ := inv_pos.mpr hpos
  induction a using EReal.rec with
  | top => simp [EReal.coe_mul_top_of_pos hinv]
  | bot => exact False.elim (ha rfl)
  | coe r => simp [← EReal.coe_mul]

/-- A positive scalar keeps an extended-real value below `+∞` exactly when the value itself is
below `+∞`. -/
private theorem inv_mul_ne_top_iff_of_pos (h : ℝ) (hpos : 0 < h) (a : EReal) :
    ((h⁻¹ : ℝ) * a ≠ ⊤) ↔ a ≠ ⊤ := by
  have hinv : 0 < h⁻¹ := inv_pos.mpr hpos
  induction a using EReal.rec <;>
    simp [EReal.coe_mul_top_of_pos hinv, EReal.coe_mul_bot_of_pos hinv, ← EReal.coe_mul]

/-- The auxiliary function is proper exactly when the underlying function is proper. -/
private theorem isProper_auxiliaryFunction {H : Type*} [AddCommGroup H] [Module ℝ H]
    (g : H → EReal) (xk : H) (h : ℝ) (hpos : 0 < h) (hg : ERealFunction.IsProper g) :
    ERealFunction.IsProper (auxiliaryFunction g xk h) := by
  constructor
  · intro x
    rw [auxiliaryFunction]
    exact inv_mul_ne_bot_of_ne_bot h hpos (g (xk + h • x)) (hg.1 (xk + h • x))
  · rcases hg.2 with ⟨x₀, hx₀⟩
    refine ⟨h⁻¹ • (x₀ - xk), ?_⟩
    have hx₀' : g x₀ ≠ ⊤ := ((ERealFunction.mem_dom_iff g x₀).1 hx₀).ne
    have hscale : ((h⁻¹ : ℝ) * g x₀) ≠ ⊤ :=
      (inv_mul_ne_top_iff_of_pos h hpos (g x₀)).2 hx₀'
    have hshift : xk + h • (h⁻¹ • (x₀ - xk)) = x₀ := by
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      abel_nf
    rw [ERealFunction.mem_dom_iff, lt_top_iff_ne_top]
    simpa [auxiliaryFunction, hshift] using hscale

/-- A point is in the domain of the auxiliary function exactly when the corresponding shifted
point is in the domain of the underlying function. -/
private theorem mem_dom_auxiliaryFunction_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    (g : H → EReal) (xk : H) (h : ℝ) (hpos : 0 < h) (x : H) :
    x ∈ ERealFunction.dom (auxiliaryFunction g xk h) ↔ xk + h • x ∈ ERealFunction.dom g := by
  simp only [ERealFunction.dom, Set.mem_preimage, Set.mem_Iio, lt_top_iff_ne_top,
    auxiliaryFunction]
  exact ⟨fun hx => (inv_mul_ne_top_iff_of_pos h hpos (g (xk + h • x))).1 hx,
    fun hx => (inv_mul_ne_top_iff_of_pos h hpos (g (xk + h • x))).2 hx⟩

/-- The scaling rule for the auxiliary subdifferential. -/
theorem convexSubdifferential_auxiliaryFunction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → EReal) (xk x : H)
    (h : ℝ) (hpos : 0 < h) (_hproper : ERealFunction.IsProper g)
    (_hconvex : Convex ℝ (ERealFunction.epigraph g)) :
    subdifferential (auxiliaryFunction g xk h) x =
      subdifferential g (xk + h • x) := by
  ext u
  constructor <;> intro hu
  · rw [subdifferential] at hu ⊢
    intro w
    let y : H := h⁻¹ • (w - xk)
    have hne : h ≠ 0 := ne_of_gt hpos
    have haffine : xk + h • y = w := by
      dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
      abel_nf
    have hy := hu y
    change (inner ℝ (y - x) u : EReal) + (auxiliaryFunction g xk h x : EReal) ≤
      auxiliaryFunction g xk h y at hy
    simp only [auxiliaryFunction, haffine] at hy
    have hinner : h * inner ℝ u (y - x) = inner ℝ u (w - (xk + h • x)) := by
      rw [← inner_smul_right, smul_sub]
      conv_rhs => rw [← haffine]
      abel_nf
    have hmp := (ereal_inv_scale_subgradient_iff h (inner ℝ u (y - x)) hpos _ _).mp (by
      simpa [real_inner_comm, add_comm] using hy)
    rw [hinner] at hmp
    change (inner ℝ (w - (xk + h • x)) u : EReal) + (g (xk + h • x) : EReal) ≤ g w
    simpa [add_comm, real_inner_comm] using hmp
  · rw [subdifferential] at hu ⊢
    intro y
    rw [real_inner_comm, add_comm]
    apply (ereal_inv_scale_subgradient_iff h (inner ℝ u (y - x)) hpos _ _).mpr
    have hinner : h * inner ℝ u (y - x) =
        inner ℝ u ((xk + h • y) - (xk + h • x)) := by
      rw [← inner_smul_right, smul_sub]
      abel_nf
    rw [hinner]
    change (g (xk + h • x) : EReal) + (inner ℝ u ((xk + h • y) - (xk + h • x)) : EReal) ≤
      g (xk + h • y)
    have huy : (inner ℝ ((xk + h • y) - (xk + h • x)) u : EReal) + (g (xk + h • x) : EReal) ≤
        g (xk + h • y) := by
      have hy0 := hu (xk + h • y)
      change (inner ℝ ((xk + h • y) - (xk + h • x)) u : EReal) + (g (xk + h • x) : EReal) ≤
        g (xk + h • y) at hy0
      exact hy0
    simpa [add_comm, real_inner_comm] using huy
