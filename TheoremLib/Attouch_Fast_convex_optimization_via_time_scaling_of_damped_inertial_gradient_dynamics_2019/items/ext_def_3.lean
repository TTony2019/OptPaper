import Mathlib
import Foundation.SetValued.Resolvent

namespace AttouchChbaniRiahi2019

/-- The epsilon-subdifferential of a real-valued convex objective. -/
def epsilonSubdifferential {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : H → ℝ) (ε : ℝ) (x : H) : Set H :=
  {u | ∀ y, Φ y ≥ Φ x + inner ℝ u (y - x) - ε}

/-- The proximal mapping, defined by its variational characterization. -/
def proximalSet {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (Φ : H → ℝ) (β : ℝ)
    (_hlsc : LowerSemicontinuous Φ) (_hconvex : ConvexOn ℝ Set.univ Φ) (_hβ : 0 < β) (y : H) : Set H :=
  {x | ∀ z, Φ x + (1 / (2 * β)) * ‖x - y‖ ^ 2 ≤
    Φ z + (1 / (2 * β)) * ‖z - y‖ ^ 2}

section ExtendedReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The effective-domain subdifferential of an extended-real objective. -/
def epsilonSubdifferentialEReal (Φ : H → EReal) (ε : ℝ) (x : H) : Set H :=
  {u | ∃ fx : ℝ, Φ x = fx ∧
    ∀ z, (↑(fx + inner ℝ u (z - x) - ε) : EReal) ≤ Φ z}

/-- The argmin of the extended-real objective with the quadratic penalty. -/
def proximalSetEReal (Φ : H → EReal) (β : ℝ) (y : H) : Set H :=
  {x | ∀ z, Φ x + (((1 / (2 * β)) * ‖x - y‖ ^ 2 : ℝ) : EReal) ≤
    Φ z + (((1 / (2 * β)) * ‖z - y‖ ^ 2 : ℝ) : EReal)}

private theorem proximal_penalty_increment (β : ℝ) (hβ : 0 < β) (x y d : H) (t : ℝ) :
    (1 / (2 * β)) * ‖x + t • d - y‖ ^ 2 =
      (1 / (2 * β)) * ‖x - y‖ ^ 2 -
        t * inner ℝ (β⁻¹ • (y - x)) d + t ^ 2 * ((1 / (2 * β)) * ‖d‖ ^ 2) := by
  rw [show x + t • d - y = (x - y) + t • d by abel, norm_add_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The exact subgradient condition for the extended-real proximal minimizer. -/
theorem proximalSetEReal_eq_subgradient
    (Φ : H → EReal) (β : ℝ) (hβ : 0 < β) (_hlsc : LowerSemicontinuous Φ)
    (hbot : ∀ z, Φ z ≠ ⊥) (hfinite : ∃ z, Φ z ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)}) (y : H) :
    proximalSetEReal Φ β y = {x | β⁻¹ • (y - x) ∈ epsilonSubdifferentialEReal Φ 0 x} := by
  ext x
  let q : H → ℝ := fun z => (1 / (2 * β)) * ‖z - y‖ ^ 2
  let u : H := β⁻¹ • (y - x)
  change (∀ z, Φ x + (q x : EReal) ≤ Φ z + (q z : EReal)) ↔
    ∃ fx : ℝ, Φ x = fx ∧ ∀ z, (↑(fx + inner ℝ u (z - x) - 0) : EReal) ≤ Φ z
  constructor
  · intro hx
    have hx_top : Φ x ≠ ⊤ := by
      obtain ⟨z, hz⟩ := hfinite
      have hzval := EReal.coe_toReal hz (hbot z)
      have hxz := hx z
      intro hxt
      rw [hxt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← hzval, ← EReal.coe_add] at hxz
      exact EReal.coe_ne_top _ (top_unique hxz)
    let fx := (Φ x).toReal
    have hxval : Φ x = (fx : EReal) := (EReal.coe_toReal hx_top (hbot x)).symm
    refine ⟨fx, hxval, fun z => ?_⟩
    by_cases hzt : Φ z = ⊤
    · rw [hzt]
      exact le_top
    let fz := (Φ z).toReal
    have hzval : Φ z = (fz : EReal) := (EReal.coe_toReal hzt (hbot z)).symm
    rw [hzval, EReal.coe_le_coe_iff, sub_zero]
    let d := z - x
    let Q : ℝ := (1 / (2 * β)) * ‖d‖ ^ 2
    have hQ : 0 ≤ Q := by positivity
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 → fx + inner ℝ u d ≤ fz + t * Q := by
      intro t ht ht₁
      have hxepi : (x, fx) ∈ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)} := le_of_eq hxval
      have hzepi : (x, fx) + (d, fz - fx) ∈ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)} := by
        change Φ (x + (z - x)) ≤ (↑(fx + (fz - fx)) : EReal)
        rw [show x + (z - x) = z by abel, show fx + (fz - fx) = fz by ring, hzval]
      have hseg := hconv.add_smul_mem hxepi hzepi ⟨ht.le, ht₁⟩
      change Φ (x + t • d) ≤ (↑(fx + t * (fz - fx)) : EReal) at hseg
      have hcompare : (↑(fx + q x) : EReal) ≤
          (↑(fx + t * (fz - fx) + q (x + t • d)) : EReal) := by
        rw [EReal.coe_add, EReal.coe_add, ← hxval]
        exact (hx _).trans (add_le_add_left hseg _)
      rw [EReal.coe_le_coe_iff] at hcompare
      have hinc : q (x + t • d) = q x - t * inner ℝ u d + t ^ 2 * Q :=
        proximal_penalty_increment β hβ x y d t
      rw [hinc] at hcompare
      have hm : t * (fx + inner ℝ u d) ≤ t * (fz + t * Q) := by
        nlinarith only [hcompare]
      exact (mul_le_mul_iff_right₀ ht).mp hm
    by_contra! hbad
    change fz < fx + inner ℝ u d at hbad
    let g : ℝ := fx + inner ℝ u d - fz
    have hg : 0 < g := sub_pos.mpr hbad
    have hden : 0 < Q + 1 := by linarith
    let t := min 1 (g / (2 * (Q + 1)))
    have ht : 0 < t := lt_min zero_lt_one (div_pos hg (by positivity))
    have htden : t * (2 * (Q + 1)) ≤ g :=
      (le_div_iff₀ (by positivity : 0 < 2 * (Q + 1))).mp (min_le_right _ _)
    have hs := hstep t ht (min_le_left _ _)
    dsimp [g] at htden
    nlinarith only [htden, hs, ht, mul_nonneg ht.le hQ]
  · rintro ⟨fx, hxval, hsupport⟩ z
    rw [hxval]
    by_cases hzt : Φ z = ⊤
    · rw [hzt, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    let fz := (Φ z).toReal
    have hzval : Φ z = (fz : EReal) := (EReal.coe_toReal hzt (hbot z)).symm
    have hz := hsupport z
    rw [hzval, EReal.coe_le_coe_iff, sub_zero] at hz
    rw [hzval, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hinc := proximal_penalty_increment β hβ x y (z - x) 1
    have hvec : x + (z - x) = z := by abel
    simp only [one_smul, hvec, one_mul, one_pow] at hinc
    change q z = q x - inner ℝ u (z - x) + (1 / (2 * β)) * ‖z - x‖ ^ 2 at hinc
    rw [hinc]
    have hpos : 0 ≤ (1 / (2 * β)) * ‖z - x‖ ^ 2 := by positivity
    linarith

/-- The extended-real proximal argmin equals `(Id + β ∂Φ)⁻¹` at the data point. -/
theorem proximalSetEReal_eq_resolvent
    (Φ : H → EReal) (β : ℝ) (hβ : 0 < β) (hlsc : LowerSemicontinuous Φ)
    (hbot : ∀ z, Φ z ≠ ⊥) (hfinite : ∃ z, Φ z ≠ ⊤)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ (p.2 : EReal)}) (y : H) :
    proximalSetEReal Φ β y =
      SetValuedOperator.inverse
        (SetValuedOperator.identityAddScaled (epsilonSubdifferentialEReal Φ 0) β) y := by
  rw [proximalSetEReal_eq_subgradient Φ β hβ hlsc hbot hfinite hconv y]
  ext x
  rw [SetValuedOperator.mem_inverse_iff]
  change β⁻¹ • (y - x) ∈ epsilonSubdifferentialEReal Φ 0 x ↔
    ∃ u ∈ epsilonSubdifferentialEReal Φ 0 x, x + β • u = y
  constructor
  · intro hu
    refine ⟨_, hu, ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hβ.ne', add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    simpa [smul_smul, inv_mul_cancel₀ hβ.ne'] using hu

/-- The real-valued subdifferential agrees with the extended-real one after coercion. -/
theorem epsilonSubdifferentialEReal_coe (Φ : H → ℝ) (ε : ℝ) (x : H) :
    epsilonSubdifferentialEReal (fun z => (Φ z : EReal)) ε x = epsilonSubdifferential Φ ε x := by
  ext u
  change (∃ fx : ℝ, (Φ x : EReal) = fx ∧
    ∀ z, (↑(fx + inner ℝ u (z - x) - ε) : EReal) ≤ Φ z) ↔
    ∀ z, Φ x + inner ℝ u (z - x) - ε ≤ Φ z
  constructor
  · rintro ⟨fx, hfx, hs⟩ z
    have hfx' : Φ x = fx := EReal.coe_injective hfx
    simpa only [hfx', EReal.coe_le_coe_iff] using hs z
  · intro hs
    exact ⟨Φ x, rfl, fun z => EReal.coe_le_coe_iff.mpr (hs z)⟩

/-- The real-valued proximal problem agrees with the extended-real one after coercion. -/
theorem proximalSetEReal_coe (Φ : H → ℝ) (β : ℝ) (hlsc : LowerSemicontinuous Φ)
    (hconv : ConvexOn ℝ Set.univ Φ) (hβ : 0 < β) (y : H) :
    proximalSetEReal (fun z => (Φ z : EReal)) β y = proximalSet Φ β hlsc hconv hβ y := by
  ext x
  simp only [proximalSetEReal, proximalSet, Set.mem_setOf_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]

end ExtendedReal

end AttouchChbaniRiahi2019
