import Mathlib
import Foundation.SetValued.Basic
import TheoremLib.Baji_Cabot_An_Inertial_Proximal_Algorithm_with_Dry_Friction_2006.items.def_3
import TheoremLib.Baji_Cabot_An_Inertial_Proximal_Algorithm_with_Dry_Friction_2006.items.ext_def_1
import TheoremLib.Baji_Cabot_An_Inertial_Proximal_Algorithm_with_Dry_Friction_2006.items.ext_def_2
import TheoremLib.Baji_Cabot_An_Inertial_Proximal_Algorithm_with_Dry_Friction_2006.items.ext_thm_1
import Mathlib.Tactic
import Foundation.SetValued.Monotone
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Foundation.SetValued.Minty

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.def_1`. -/
section
/-!
# Maximal monotone operator

A set-valued mapping `A : H → 𝒫(H)` is called a maximal monotone operator if:
1. It is monotone: `∀ v₁, v₂ ∈ H, ∀ z₁ ∈ A(v₁), ∀ z₂ ∈ A(v₂), ⟨z₁ - z₂, v₁ - v₂⟩ ≥ 0`,
2. Its graph is not properly contained in the graph of any other monotone operator.
-/

open SetValuedOperator

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator `A` is maximal monotone if it is monotone and its graph
is maximal among graphs of monotone operators (i.e., not properly contained in the
graph of any other monotone operator). -/
recall SetValuedOperator.IsMaximalMonotone
end

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.ext_def_3`. -/
section
/-!
# Inverse of a set-valued operator

For a set-valued mapping `T : H → 𝒫(H)`, the inverse `T⁻¹ : H → 𝒫(H)` is defined by:
`x ∈ T⁻¹(y) ⇔ y ∈ T(x)`, equivalently, `T⁻¹(y) := {x ∈ H : y ∈ T(x)}`.
-/

/-- The inverse of a set-valued operator. -/
recall SetValuedOperator.inverse
end

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.ext_def_4`. -/
section
/-!
# Sum and scalar multiplication of set-valued operators

For set-valued mappings `T₁, T₂ : H → 𝒫(H)`, the sum `T₁ + T₂ : H → 𝒫(H)` is defined by:
`(T₁ + T₂)(x) := {y₁ + y₂ : y₁ ∈ T₁(x), y₂ ∈ T₂(x)}`.

For a scalar `λ ∈ ℝ`, scalar multiplication is defined by:
`(λT)(x) := {λy : y ∈ T(x)}`.
-/

open SetValuedOperator
open scoped Pointwise

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sum of two set-valued operators, defined pointwise:
`(A + B)(x) = {a + b | a ∈ A(x), b ∈ B(x)}`. -/
theorem sum_apply (A B : SetValuedOperator H H) (x : H) : (A + B) x = A x + B x := rfl

/-- Membership in the sum: `w ∈ (A + B)(x) ↔ ∃ a ∈ A(x), ∃ b ∈ B(x), w = a + b`. -/
theorem mem_sum_iff (A B : SetValuedOperator H H) (x : H) (w : H) :
    w ∈ (A + B) x ↔ ∃ a ∈ A x, ∃ b ∈ B x, w = a + b := by
  simpa [sum_apply, eq_comm] using Set.mem_add

/-- Scalar multiplication of a set-valued operator, defined pointwise:
`(c • A)(x) = {c • a | a ∈ A(x)}`. -/
theorem smul_apply (A : SetValuedOperator H H) (c : ℝ) (x : H) : (c • A) x = c • A x := rfl

/-- Membership in the scalar multiple: `w ∈ (c • A)(x) ↔ ∃ a ∈ A(x), w = c • a`. -/
theorem mem_smul_iff (A : SetValuedOperator H H) (c : ℝ) (x : H) (w : H) :
    w ∈ (c • A) x ↔ ∃ a ∈ A x, w = c • a := by
  simpa [smul_apply, eq_comm] using Set.mem_smul_set
end

/- Inlined from `TheoremLib.Attouch_Inertial_Proximal_Method_2000.items.ext_thm_2`. -/
section
/-!
# Minty's theorem on resolvent existence (Minty 1962)

For a maximal monotone operator A, for each u ∈ H and c > 0, there exists a unique
z ∈ H such that u ∈ (I + cA)(z).
-/

open SetValuedOperator
open scoped InnerProductSpace Pointwise

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem minty_resolvent_existence {A : SetValuedOperator H H}
    (hA_max : IsMaximalMonotone A) (u : H) {c : ℝ} (hc : 0 < c) :
    ∃! z : H, ∃ a ∈ A z, u = z + c • a := by
  have hA_mono : IsMonotone A := hA_max.1
  -- Uniqueness: if z₁, z₂ are solutions then ‖z₁-z₂‖² ≤ 0 → z₁ = z₂
  have h_unique : ∀ z₁ z₂ : H, (∃ a₁ ∈ A z₁, u = z₁ + c • a₁) →
      (∃ a₂ ∈ A z₂, u = z₂ + c • a₂) → z₁ = z₂ := by
    intro z₁ z₂ ⟨a₁, ha₁, hz₁⟩ ⟨a₂, ha₂, hz₂⟩
    have h_eq : z₁ + c • a₁ = z₂ + c • a₂ := by
      calc
        z₁ + c • a₁ = u := Eq.symm hz₁
        _ = z₂ + c • a₂ := hz₂
    have h_diff : z₁ - z₂ = c • (a₂ - a₁) := by
      calc
        z₁ - z₂ = ((z₁ + c • a₁) - (z₂ + c • a₂)) - (c • a₁ - c • a₂) := by abel
        _ = (0 : H) - (c • a₁ - c • a₂) := by rw [h_eq, sub_self]
        _ = -(c • a₁ - c • a₂) := by simp
        _ = c • a₂ - c • a₁ := by abel
        _ = c • (a₂ - a₁) := by rw [smul_sub]
    have h_sq_nonpos : ‖z₁ - z₂‖ ^ 2 ≤ 0 := by
      calc
        ‖z₁ - z₂‖ ^ 2 = ⟪z₁ - z₂, z₁ - z₂⟫_ℝ := by simp
        _ = ⟪z₁ - z₂, c • (a₂ - a₁)⟫_ℝ := by rw [h_diff]
        _ = c * ⟪z₁ - z₂, a₂ - a₁⟫_ℝ := by rw [inner_smul_right]
        _ = c * ⟪a₂ - a₁, z₁ - z₂⟫_ℝ := by rw [real_inner_comm]
        _ = -c * ⟪a₁ - a₂, z₁ - z₂⟫_ℝ := by
          simp [inner_sub_right, inner_sub_left]; ring
        _ ≤ -c * (0 : ℝ) := by
          nlinarith [hA_mono a₁ ha₁ a₂ ha₂]
        _ = 0 := by ring
    have h_norm_eq_zero : ‖z₁ - z₂‖ = 0 := by
      nlinarith [sq_nonneg ‖z₁ - z₂‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp h_norm_eq_zero)
  have h_exists : ∃ z : H, ∃ a ∈ A z, u = z + c • a := by
    have hscaled : IsMaximalMonotone (c • A) := by
      refine ⟨?_, ?_⟩
      · intro x y w hw v hv
        rcases (mem_smul_iff A c x w).mp hw with ⟨a, ha, rfl⟩
        rcases (mem_smul_iff A c y v).mp hv with ⟨b, hb, rfl⟩
        have hmono := hA_mono a ha b hb
        rw [← smul_sub, real_inner_smul_left]
        exact mul_nonneg hc.le hmono
      · intro T hT_mono hsubset p hp
        rcases p with ⟨x, w⟩
        rw [SetValuedOperator.mem_graph_iff] at hp ⊢
        let A' : SetValuedOperator H H := fun z => {a | c • a ∈ T z}
        have hsubsetA : A.graph ⊆ A'.graph := by
          intro p hpA
          rcases p with ⟨z, a⟩
          rw [SetValuedOperator.mem_graph_iff] at hpA ⊢
          have hmemScaled : c • a ∈ (c • A) z := by
            exact (mem_smul_iff A c z (c • a)).mpr ⟨a, hpA, rfl⟩
          exact (SetValuedOperator.mem_graph_iff T z (c • a)).mp
            (hsubset ((SetValuedOperator.mem_graph_iff (c • A) z (c • a)).mpr hmemScaled))
        have hmonoA' : IsMonotone A' := by
          intro x y a ha b hb
          change c • a ∈ T x at ha
          change c • b ∈ T y at hb
          have hmonoT := hT_mono (c • a) ha (c • b) hb
          have hscaled_inner :
              inner ℝ (c • a - c • b) (x - y) =
                c * inner ℝ (a - b) (x - y) := by
            rw [← smul_sub, real_inner_smul_left]
          have hnonneg : 0 ≤ c * inner ℝ (a - b) (x - y) := by
            simpa [hscaled_inner] using hmonoT
          nlinarith [hc, hnonneg]
        have hA'subset : A'.graph ⊆ A.graph := hA_max.2 A' hmonoA' hsubsetA
        let a : H := c⁻¹ • w
        have haA' : a ∈ A' x := by
          change c • a ∈ T x
          dsimp [a]
          rw [← mul_smul]
          field_simp [hc.ne']
          simpa using hp
        have haA : a ∈ A x :=
          (SetValuedOperator.mem_graph_iff A x a).mp
            (hA'subset ((SetValuedOperator.mem_graph_iff A' x a).mpr haA'))
        refine (mem_smul_iff A c x w).mpr ⟨a, haA, ?_⟩
        dsimp [a]
        rw [← mul_smul]
        field_simp [hc.ne']
        simp
    rcases minty_surjective_of_maximal_monotone hscaled u with ⟨z, w, hw, huw⟩
    rcases (mem_smul_iff A c z w).mp hw with ⟨a, ha, rfl⟩
    exact ⟨z, a, ha, huw⟩
  rcases h_exists with ⟨z, hz⟩
  refine ⟨z, hz, ?_⟩
  intro y hy
  exact (h_unique z y hz hy).symm
end

/-!
# Proposition 2.1
Assume that $A: H \Rightarrow H$ and $B: H \Rightarrow H$ are maximal monotone operators
satisfying respectively $\operatorname{dom} A = H$ and $\operatorname{dom} B \neq \emptyset$.
Given $x_0, x_1 \in H$ and a sequence $(\lambda_n)$ of positive numbers, the sequence
$(x_n)$ is uniquely defined by the algorithm $(\mathcal{A})$ and the initial data $x_0, x_1$.
-/
open SetValuedOperator
open scoped Pointwise
variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem maximalMonotone_affine_precomp
    (B : SetValuedOperator H H) (hB : IsMaximalMonotone B) (lam : ℝ) (hlam : 0 < lam)
    (c : H) : IsMaximalMonotone (fun x : H => B (lam • x + c)) := by
  constructor
  · intro x y u hu v hv
    have hmono := hB.1 (x := lam • x + c) (y := lam • y + c) u hu v hv
    rw [show lam • x + c - (lam • y + c) = lam • (x - y) by module] at hmono
    rw [real_inner_smul_right] at hmono
    exact nonneg_of_mul_nonneg_right hmono hlam
  · intro C hC hsubset xu hxu
    let B' : SetValuedOperator H H := fun z => C (lam⁻¹ • (z - c))
    have hB'_mono : IsMonotone B' := by
      intro x y u hu v hv
      dsimp [B'] at hu hv
      have hCmono := hC u hu v hv
      rw [show lam⁻¹ • (x - c) - lam⁻¹ • (y - c) = lam⁻¹ • (x - y) by module] at hCmono
      rw [real_inner_smul_right] at hCmono
      exact nonneg_of_mul_nonneg_right hCmono (inv_pos.mpr hlam)
    have hB_subset_B' : B.graph ⊆ B'.graph := by
      intro xu hxu
      rcases xu with ⟨z, u⟩
      rw [SetValuedOperator.mem_graph_iff] at hxu ⊢
      dsimp [B']
      have hx : lam • (lam⁻¹ • (z - c)) + c = z := by
        calc
          lam • (lam⁻¹ • (z - c)) + c = (lam * lam⁻¹) • (z - c) + c := by
            rw [smul_smul]
          _ = z - c + c := by rw [mul_inv_cancel₀ (ne_of_gt hlam)]; simp
          _ = z := sub_add_cancel z c
      exact hsubset (a := (lam⁻¹ • (z - c), u)) (by
        rw [SetValuedOperator.mem_graph_iff]
        simpa [hx] using hxu)
    have hB'_subset_B : B'.graph ⊆ B.graph := hB.2 B' hB'_mono hB_subset_B'
    rcases xu with ⟨x, u⟩
    rw [SetValuedOperator.mem_graph_iff] at hxu ⊢
    have hx : lam⁻¹ • (lam • x + c - c) = x := by
      calc
        lam⁻¹ • (lam • x + c - c) = lam⁻¹ • (lam • x) := by
          rw [add_sub_cancel_right]
        _ = (lam⁻¹ * lam) • x := by rw [smul_smul]
        _ = x := by rw [inv_mul_cancel₀ (ne_of_gt hlam)]; simp
    exact hB'_subset_B (a := (lam • x + c, u)) (by
      rw [SetValuedOperator.mem_graph_iff]
      dsimp [B']
      rw [hx]
      exact hxu)

private def VelocityStep (A B : SetValuedOperator H H) (lam : ℝ) (y z v : H) : Prop :=
  (0 : H) ∈ ({lam⁻¹ • (v - lam⁻¹ • (z - y))} : Set H) + A v + B (lam • v + z)

private theorem velocityStep_exists_unique (A B : SetValuedOperator H H)
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) (hdomA : A.dom = Set.univ)
    (hdomB : B.dom.Nonempty) (lam : ℝ) (hlam : 0 < lam) (y z : H) :
    ∃! v : H, VelocityStep A B lam y z v := by
  let Baff : SetValuedOperator H H := fun v => B (lam • v + z)
  let C : SetValuedOperator H H := A + Baff
  have hBaff : IsMaximalMonotone Baff := maximalMonotone_affine_precomp B hB lam hlam z
  have hdom : (interior A.dom ∩ Baff.dom).Nonempty := by
    rcases hdomB with ⟨b, hb⟩
    refine ⟨lam⁻¹ • (b - z), ?_, ?_⟩
    · simp [hdomA]
    · simp only [SetValuedOperator.mem_dom_iff, Baff]
      have hx : lam • (lam⁻¹ • (b - z)) + z = b := by
        calc
          lam • (lam⁻¹ • (b - z)) + z = (lam * lam⁻¹) • (b - z) + z := by
            rw [smul_smul]
          _ = b - z + z := by rw [mul_inv_cancel₀ (ne_of_gt hlam)]; simp
          _ = b := sub_add_cancel b z
      simpa [hx] using hb
  have hC : IsMaximalMonotone C := sum_maximal_monotone A Baff hA hBaff hdom
  let u : H := lam⁻¹ • (z - y)
  rcases minty_resolvent_existence (A := C) hC u hlam with ⟨v, hv, hvuniq⟩
  refine ⟨v, ?_, ?_⟩
  · rcases hv with ⟨q, hq, hu⟩
    rcases hq with ⟨a, ha, b, hb, hqeq⟩
    rw [VelocityStep]
    refine ⟨lam⁻¹ • (v - u) + a, ?_, b, hb, ?_⟩
    · exact ⟨lam⁻¹ • (v - u), by simp [u], a, ha, rfl⟩
    · rw [← hqeq] at hu
      have hcalc : lam⁻¹ • (v - u) + (a + b) = 0 := by
        calc
          lam⁻¹ • (v - u) + (a + b) =
              lam⁻¹ • (v - (v + lam • (a + b))) + (a + b) := by rw [hu]
          _ = lam⁻¹ • (-(lam • (a + b))) + (a + b) := by
            rw [show v - (v + lam • (a + b)) = -(lam • (a + b)) by module]
          _ = -(lam⁻¹ • (lam • (a + b))) + (a + b) := by rw [smul_neg]
          _ = -((lam⁻¹ * lam) • (a + b)) + (a + b) := by rw [smul_smul]
          _ = 0 := by simp [inv_mul_cancel₀ (ne_of_gt hlam)]
      simpa [add_assoc] using hcalc
  · intro v' hv'
    apply hvuniq
    rw [VelocityStep] at hv'
    rcases hv' with ⟨sa, hsa, b, hb, hzero⟩
    rcases hsa with ⟨s, hs, a, ha, hsaeq⟩
    rw [Set.mem_singleton_iff] at hs
    subst s
    refine ⟨a + b, ?_, ?_⟩
    · exact ⟨a, ha, b, hb, rfl⟩
    · rw [← hsaeq] at hzero
      have hzero' : lam⁻¹ • (v' - u) + (a + b) = 0 := by
        simpa [u, add_assoc] using hzero
      have hab : a + b = -(lam⁻¹ • (v' - u)) := by
        calc
          a + b = (lam⁻¹ • (v' - u) + (a + b)) - lam⁻¹ • (v' - u) := by
            module
          _ = 0 - lam⁻¹ • (v' - u) := by rw [hzero']
          _ = -(lam⁻¹ • (v' - u)) := by simp
      calc
        u = v' + lam • (a + b) := by
          rw [hab, smul_neg, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam)]
          module

omit [CompleteSpace H] in
private theorem velocityStep_to_algorithmStep (A B : SetValuedOperator H H)
    {lam : ℝ} (hlam : 0 < lam) {y z v w : H} (hw : w = z + lam • v)
    (hv : VelocityStep A B lam y z v) :
    (0 : H) ∈ ({(lam ^ 2)⁻¹ • (w - 2 • z + y)} : Set H) +
      A (lam⁻¹ • (w - z)) + B w := by
  subst w
  have hAarg : lam⁻¹ • (lam • v) = v := by
    calc
      lam⁻¹ • (lam • v) = (lam⁻¹ * lam) • v := by rw [smul_smul]
      _ = v := by rw [inv_mul_cancel₀ (ne_of_gt hlam)]; simp
  have hvarg : lam⁻¹ • (z + lam • v - z) = v := by
    calc
      lam⁻¹ • (z + lam • v - z) = lam⁻¹ • (lam • v) := by rw [add_sub_cancel_left]
      _ = v := hAarg
  have hBarg : lam • v + z = z + lam • v := by abel
  have hinertial : (lam ^ 2)⁻¹ • (z + lam • v - 2 • z + y) =
      lam⁻¹ • (v - lam⁻¹ • (z - y)) := by
    have hsq : (lam ^ 2)⁻¹ * lam = lam⁻¹ := by
      field_simp [pow_two, ne_of_gt hlam]
    have hsqinv : (lam ^ 2)⁻¹ = lam⁻¹ * lam⁻¹ := by
      field_simp [pow_two, ne_of_gt hlam]
    calc
      (lam ^ 2)⁻¹ • (z + lam • v - 2 • z + y)
          = (lam ^ 2)⁻¹ • (lam • v - (z - y)) := by
              congr 1
              module
      _ = (lam ^ 2)⁻¹ • (lam • v) - (lam ^ 2)⁻¹ • (z - y) := by rw [smul_sub]
      _ = ((lam ^ 2)⁻¹ * lam) • v - (lam ^ 2)⁻¹ • (z - y) := by
        rw [smul_smul]
      _ = lam⁻¹ • v - (lam⁻¹ * lam⁻¹) • (z - y) := by rw [hsq, hsqinv]
      _ = lam⁻¹ • (v - lam⁻¹ • (z - y)) := by module
  simpa [VelocityStep, hvarg, hAarg, hBarg, hinertial] using hv

omit [CompleteSpace H] in
private theorem algorithmStep_to_velocityStep (A B : SetValuedOperator H H)
    {lam : ℝ} (hlam : 0 < lam) {y z w : H}
    (hstep : (0 : H) ∈ ({(lam ^ 2)⁻¹ • (w - 2 • z + y)} : Set H) +
      A (lam⁻¹ • (w - z)) + B w) :
    VelocityStep A B lam y z (lam⁻¹ • (w - z)) := by
  have hBarg : lam • (lam⁻¹ • (w - z)) + z = w := by
    calc
      lam • (lam⁻¹ • (w - z)) + z = (lam * lam⁻¹) • (w - z) + z := by
        rw [smul_smul]
      _ = w - z + z := by rw [mul_inv_cancel₀ (ne_of_gt hlam)]; simp
      _ = w := sub_add_cancel w z
  have hinertial : lam⁻¹ • (lam⁻¹ • (w - z) - lam⁻¹ • (z - y)) =
      (lam ^ 2)⁻¹ • (w - 2 • z + y) := by
    have hsqinv : (lam ^ 2)⁻¹ = lam⁻¹ * lam⁻¹ := by
      field_simp [pow_two, ne_of_gt hlam]
    calc
      lam⁻¹ • (lam⁻¹ • (w - z) - lam⁻¹ • (z - y))
          = lam⁻¹ • (lam⁻¹ • ((w - z) - (z - y))) := by
              congr 1
              rw [← smul_sub]
      _ = (lam⁻¹ * lam⁻¹) • ((w - z) - (z - y)) := by rw [smul_smul]
      _ = (lam ^ 2)⁻¹ • (w - 2 • z + y) := by
          rw [← hsqinv]
          congr 1
          module
  simpa [VelocityStep, hBarg, hinertial] using hstep

/-- Proposition 2.1: the sequence generated by Algorithm A is uniquely determined by
the initial data. -/
theorem prop_2_1 (A B : SetValuedOperator H H) (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hdomA : A.dom = Set.univ) (hdomB : B.dom.Nonempty) (x0 x1 : H) (lam : ℕ → ℝ)
    (hlam : ∀ n, lam n > 0) : ∃! x : ℕ → H, x 0 = x0 ∧ x 1 = x1 ∧ AlgorithmA A B x lam := by
  classical
  let stepEU := fun (n : ℕ) (y z : H) =>
    velocityStep_exists_unique A B hA hB hdomA hdomB (lam n) (hlam n) y z
  let nextV : ℕ → H → H → H := fun n y z => Classical.choose (stepEU n y z)
  let next : ℕ → H → H → H := fun n y z => z + lam n • nextV n y z
  let state : ℕ → H × H := Nat.rec (x0, x1) (fun n p => (p.2, next n p.1 p.2))
  let x : ℕ → H := fun n => (state n).1
  have hx0 : x 0 = x0 := rfl
  have hx1 : x 1 = x1 := rfl
  have hx_next (n : ℕ) : x (n + 2) = next n (x n) (x (n + 1)) := rfl
  refine ⟨x, ?_, ?_⟩
  · refine ⟨hx0, hx1, hlam, ?_⟩
    intro n
    have hv : VelocityStep A B (lam n) (x n) (x (n + 1)) (nextV n (x n) (x (n + 1))) :=
      (Classical.choose_spec (stepEU n (x n) (x (n + 1)))).1
    exact velocityStep_to_algorithmStep A B (hlam n) (hx_next n) hv
  · rintro y ⟨hy0, hy1, hyalg⟩
    funext m
    have hy_eq : ∀ n, y n = x n := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => simpa [hx0] using hy0
        | succ n =>
          cases n with
          | zero => simpa [hx1] using hy1
          | succ n =>
            have hyn : y n = x n := ih n (by omega)
            have hyn1 : y (n + 1) = x (n + 1) := ih (n + 1) (by omega)
            let vy : H := (lam n)⁻¹ • (y (n + 2) - y (n + 1))
            have hyvel : VelocityStep A B (lam n) (y n) (y (n + 1)) vy := by
              dsimp [vy]
              exact algorithmStep_to_velocityStep A B (hlam n) (hyalg.step n)
            have hyvelx : VelocityStep A B (lam n) (x n) (x (n + 1)) vy := by
              simpa [hyn, hyn1] using hyvel
            have hvuniq :=
              (Classical.choose_spec (stepEU n (x n) (x (n + 1)))).2 vy hyvelx
            have hrecon : y (n + 1) + lam n • vy = y (n + 2) := by
              dsimp [vy]
              calc
                y (n + 1) + lam n • ((lam n)⁻¹ • (y (n + 2) - y (n + 1)))
                    = y (n + 1) +
                        (lam n * (lam n)⁻¹) • (y (n + 2) - y (n + 1)) := by
                      rw [smul_smul]
                _ = y (n + 1) + (y (n + 2) - y (n + 1)) := by
                  rw [mul_inv_cancel₀ (ne_of_gt (hlam n))]
                  simp
                _ = y (n + 2) := by abel
            calc
              y (n + 2) = y (n + 1) + lam n • vy := hrecon.symm
              _ = x (n + 1) + lam n • nextV n (x n) (x (n + 1)) := by
                rw [hyn1, hvuniq]
              _ = x (n + 2) := by rw [hx_next n]
    exact hy_eq m
