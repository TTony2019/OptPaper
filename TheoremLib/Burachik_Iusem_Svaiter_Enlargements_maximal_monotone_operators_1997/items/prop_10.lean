import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_10
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_3

private theorem extendedSubdifferential_isParamonotone {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)}) :
    IsParamonotone (extendedSubdifferential f hf) := by
  have finite_bounds {x y u v : EuclideanSpace ℝ (Fin n)}
      (hu : u ∈ extendedSubdifferential f hf x)
      (hv : v ∈ extendedSubdifferential f hf y) :
      ∃ a b : ℝ, (a : WithTop ℝ) = f x ∧ (b : WithTop ℝ) = f y ∧
        a + inner ℝ u (y - x) ≤ b ∧ b + inner ℝ v (x - y) ≤ a := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hu.1
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hv.1
    refine ⟨a, b, ha, hb, ?_, ?_⟩
    · simpa only [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_le_coe] using hu.2 y
    · simpa only [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_le_coe] using hv.2 x
  constructor
  · intro x y u hu v hv
    obtain ⟨a, b, _, _, huy, hvx⟩ := finite_bounds hu hv
    have hxy : x - y = -(y - x) := by module
    have hpair : inner ℝ (u - v) (x - y) =
        inner ℝ v (y - x) - inner ℝ u (y - x) := by
      rw [hxy, inner_neg_right, inner_sub_left]
      ring
    rw [hxy, inner_neg_right] at hvx
    rw [hpair]
    linarith
  · intro x y u v hu hv hzero
    obtain ⟨a, b, ha, hb, huy, hvx⟩ := finite_bounds hu hv
    have hxy : x - y = -(y - x) := by module
    have hpair : inner ℝ (u - v) (x - y) =
        inner ℝ v (y - x) - inner ℝ u (y - x) := by
      rw [hxy, inner_neg_right, inner_sub_left]
      ring
    have hpq : inner ℝ u (y - x) = inner ℝ v (y - x) := by
      rw [hpair] at hzero
      linarith
    rw [hxy, inner_neg_right] at hvx
    have hendpointU : a + inner ℝ u (y - x) = b := by linarith
    have hendpointV : b + inner ℝ v (x - y) = a := by
      rw [hxy, inner_neg_right]
      linarith
    constructor
    · refine ⟨hv.1, fun t ↦ ?_⟩
      have hut := hu.2 t
      have hdecomp : t - x = (t - y) + (y - x) := by module
      rw [← ha, hdecomp, inner_add_right, ← WithTop.coe_add, ← add_left_comm,
        hendpointU, add_comm (inner ℝ u (t - y)) b, WithTop.coe_add, hb] at hut
      exact hut
    · refine ⟨hu.1, fun t ↦ ?_⟩
      have hvt := hv.2 t
      have hdecomp : t - y = (t - x) + (x - y) := by module
      rw [← hb, hdecomp, inner_add_right, ← WithTop.coe_add, ← add_left_comm,
        hendpointV, add_comm (inner ℝ v (t - x)) a, WithTop.coe_add, ha] at hvt
      exact hvt

/-- Monotonicity and value exchange for graph pairs with base points in `C`. -/
def IsParamonotoneOn {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ ⦃x y u v⦄, x ∈ C → y ∈ C → u ∈ T x → v ∈ T y →
    0 ≤ inner ℝ (u - v) (x - y)) ∧
  (∀ ⦃x y u v⦄, x ∈ C → y ∈ C → u ∈ T x → v ∈ T y →
    inner ℝ (u - v) (x - y) = 0 → u ∈ T y ∧ v ∈ T x)

private theorem paramonotone_add {n : ℕ}
    (T₁ T₂ : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT₁ : IsParamonotone T₁) (hT₂ : IsParamonotone T₂) :
    IsParamonotone (operatorAdd T₁ T₂) := by
  constructor
  · intro x y w hw q hq
    rcases hw with ⟨a, ha, b, hb, rfl⟩
    rcases hq with ⟨c, hc, d, hd, rfl⟩
    have h1 := hT₁.1 a ha c hc
    have h2 := hT₂.1 b hb d hd
    have hexpand : inner ℝ ((a + b) - (c + d)) (x - y) =
        inner ℝ (a - c) (x - y) + inner ℝ (b - d) (x - y) := by
      rw [show (a + b) - (c + d) = (a - c) + (b - d) by module,
        inner_add_left]
    rw [hexpand]
    exact add_nonneg h1 h2
  · intro x y w q hw hq hsum
    rcases hw with ⟨a, ha, b, hb, rfl⟩
    rcases hq with ⟨c, hc, d, hd, rfl⟩
    have h1 := hT₁.1 a ha c hc
    have h2 := hT₂.1 b hb d hd
    have hexpand : inner ℝ ((a + b) - (c + d)) (x - y) =
        inner ℝ (a - c) (x - y) + inner ℝ (b - d) (x - y) := by
      rw [show (a + b) - (c + d) = (a - c) + (b - d) by module,
        inner_add_left]
    rw [hexpand] at hsum
    have hzero1 : inner ℝ (a - c) (x - y) = 0 := by linarith
    have hzero2 : inner ℝ (b - d) (x - y) = 0 := by linarith
    rcases hT₁.2 ha hc hzero1 with ⟨haY, hcX⟩
    rcases hT₂.2 hb hd hzero2 with ⟨hbY, hdX⟩
    constructor
    · exact ⟨a, haY, b, hbY, rfl⟩
    · exact ⟨c, hcX, d, hdX, rfl⟩

/-- Proposition 10: the four paramonotonicity properties stated in the paper. -/
theorem paramonotonicity_properties {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hf : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)})
    (T T₁ T₂ : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (C : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hF : Differentiable ℝ F) (hJ : ∀ x v, (EuclideanSpace.equiv (Fin n) ℝ).symm ((J x).mulVec v) =
      fderiv ℝ F x ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
    (hpsd : ∀ x v, 0 ≤ dotProduct v ((J x + (J x).transpose).mulVec v))
    (hrank : ∀ x, (J x + (J x).transpose).rank = (J x).rank) :
    IsParamonotone (extendedSubdifferential f hf) ∧
    (IsParamonotoneOn T C → ∀ z ∈ variationalInequalitySolutions T C, ∀ y ∈ C,
      (y ∈ variationalInequalitySolutions T C ↔ ∃ v ∈ T y, 0 ≤ inner ℝ v (z - y))) ∧
    IsParamonotone (fun x ↦ {F x}) ∧
    (IsParamonotone T₁ → IsParamonotone T₂ → IsParamonotone (operatorAdd T₁ T₂)) := by
  constructor
  · exact extendedSubdifferential_isParamonotone f hf
  constructor
  · intro hT z hz y hyC
    constructor
    · intro hy
      rcases hy with ⟨hyC, v, hvTy, hvVIP⟩
      exact ⟨v, hvTy, hvVIP z hz.1⟩
    · rintro ⟨v, hvTy, hvz⟩
      rcases hz with ⟨hzC, u, huTz, huVIP⟩
      have huy := huVIP y hyC
      have hmono := hT.1 hzC hyC huTz hvTy
      have hzy : y - z = -(z - y) := by module
      rw [hzy, inner_neg_right] at huy
      have huzero : inner ℝ u (z - y) = 0 := by
        have hpair : inner ℝ (u - v) (z - y) =
            inner ℝ u (z - y) - inner ℝ v (z - y) := by
          rw [inner_sub_left]
        rw [hpair] at hmono
        linarith
      have hpairzero : inner ℝ (u - v) (z - y) = 0 := by
        rw [inner_sub_left, huzero]
        have hvzero : inner ℝ v (z - y) = 0 := by
          have hpair : inner ℝ (u - v) (z - y) =
              inner ℝ u (z - y) - inner ℝ v (z - y) := by rw [inner_sub_left]
          rw [hpair] at hmono
          linarith
        rw [hvzero]
        ring
      rcases hT.2 hzC hyC huTz hvTy hpairzero with ⟨huTy, _⟩
      refine ⟨hyC, u, huTy, ?_⟩
      intro x hxC
      have hux := huVIP x hxC
      have hdecomp : x - y = (x - z) + (z - y) := by module
      rw [hdecomp, inner_add_right, huzero]
      simpa using hux
  constructor
  · exact jacobian_paramonotonicity_criterion_external F J hF hJ hpsd hrank
  · intro hT₁ hT₂
    exact paramonotone_add T₁ T₂ hT₁ hT₂
