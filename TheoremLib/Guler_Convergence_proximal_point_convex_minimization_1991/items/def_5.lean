import Mathlib.Tactic
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.Subdifferential
import Foundation.SetValued.Basic
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_4
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.algo_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

recall ERealFunction.effectiveDom
recall SetValuedOperator.dom
recall SetValuedOperator.range

namespace Guler1991

open scoped Pointwise

def proximalTime (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ρ (k + 1)
def minimizers {H : Type*} (f : H → EReal) : Set H := {x | f x = sInf (Set.range f)}
/-- Extended distance to a set, with value `⊤` on the empty set. -/
noncomputable def distanceTo {H : Type*} [PseudoMetricSpace H] (x : H) (S : Set H) : ENNReal :=
  Metric.infEDist x S

/-- The paper's residual `y_k=(x_{k-1}-x_k)/λ_k`. -/
noncomputable def proximalResidual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) (k : ℕ+) : H :=
  (ρ k)⁻¹ • (P.x (k - 1) - P.x k)

/-- A least-norm member of the value of a set-valued operator. -/
def IsLeastNormElement {H : Type*} [NormedAddCommGroup H]
    (A : SetValuedOperator H H) (x v : H) : Prop :=
  v ∈ A x ∧ ∀ w ∈ A x, ‖v‖ ≤ ‖w‖

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem subdifferential_eq_foundation
    {f : H → EReal} (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f) :
    subdifferential f hproper hconvex = ERealFunction.subdifferential f := by
  funext x
  ext a
  change (∀ z, f x + (inner ℝ a (z - x) : EReal) ≤ f z) ↔
    (∀ z, (inner ℝ (z - x) a : EReal) + f x ≤ f z)
  simp only [real_inner_comm a, add_comm (f x)]

private theorem proximalPoint_residual_mem
    {f : H → EReal} (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    {ρ : ℝ} {u v : H} (hv : IsProximalPoint f ρ u v) :
    ρ⁻¹ • (u - v) ∈ subdifferential f hproper hconvex v := by
  obtain ⟨hρ, _, hmin⟩ := hv
  have hvtop : f v ≠ ⊤ := by
    obtain ⟨w, hw⟩ := hproper.2
    have hwtop := ((ERealFunction.mem_dom_iff f w).mp hw).ne
    have hfw := EReal.coe_toReal hwtop (hproper.1 w)
    intro hvtop
    have h := hmin w
    rw [hvtop, EReal.top_add_coe, ← hfw, ← EReal.coe_add] at h
    exact EReal.coe_ne_top _ (top_le_iff.mp h)
  have hfv := EReal.coe_toReal hvtop (hproper.1 v)
  change ∀ w, f v + (inner ℝ (ρ⁻¹ • (u - v)) (w - v) : EReal) ≤ f w
  intro w
  by_cases hwtop : f w = ⊤
  · exact hwtop ▸ le_top
  have hfw := EReal.coe_toReal hwtop (hproper.1 w)
  let d := w - v
  have hden : 0 < 2 * ρ := by positivity
  have hsegment (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
      0 ≤ 2 * ρ * ((f w).toReal - (f v).toReal) +
        2 * inner ℝ (v - u) d + t * ‖d‖ ^ 2 := by
    have hpoint : (1 - t) • v + t • w = v + t • d := by
      dsimp [d]
      module
    have hJensen := hconvex v w (1 - t) t (sub_nonneg.mpr ht1) ht.le (by ring)
    rw [hpoint, ← hfv, ← hfw, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hJensen
    have hbase := hmin (v + t • d)
    rw [← hfv, ← EReal.coe_add] at hbase
    have hcomp := hbase.trans
      (add_le_add_left hJensen ((‖v + t • d - u‖ ^ 2 / (2 * ρ) : ℝ) : EReal))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hcomp
    have hshift : v + t • d - u = (v - u) + t • d := by abel
    rw [hshift, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] at hcomp
    have hcleared := (le_div_iff₀ hden).mp
      (show (f v).toReal - ((1 - t) * (f v).toReal + t * (f w).toReal) ≤
          (2 * (t * inner ℝ (v - u) d) + (t * ‖d‖) ^ 2) / (2 * ρ) by
        rw [add_div, add_div] at hcomp
        rw [add_div]
        linarith)
    apply nonneg_of_mul_nonneg_left _ ht
    nlinarith only [hcleared]
  have hlimit : 0 ≤ 2 * ρ * ((f w).toReal - (f v).toReal) +
      2 * inner ℝ (v - u) d := by
    by_contra! hneg
    obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt (neg_pos.mpr hneg) (‖d‖ ^ 2)
    have hs := hsegment (min t 1) (lt_min ht zero_lt_one) (min_le_right _ _)
    have hbound := mul_le_mul_of_nonneg_right (min_le_left t 1) (sq_nonneg ‖d‖)
    nlinarith only [hs, hsmall, hbound]
  rw [← hfv, ← hfw, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left,
    ← div_eq_inv_mul]
  have hneg : v - u = -(u - v) := by abel
  rw [hneg, inner_neg_left] at hlimit
  have hquotient : inner ℝ (u - v) d / ρ ≤ (f w).toReal - (f v).toReal := by
    apply (div_le_iff₀ hρ).2
    nlinarith only [hlimit]
  exact le_of_sub_nonneg (by linarith only [hquotient])

/-- A proximal minimizer supplies a subgradient and is the unique inverse-relation value. -/
theorem proximalPoint_subdifferential_resolvent
    {f : H → EReal} (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    {ρ : ℝ} {u v : H} (hv : IsProximalPoint f ρ u v) :
    ρ⁻¹ • (u - v) ∈ subdifferential f hproper hconvex v ∧
      ∀ z : H, (∃ a ∈ subdifferential f hproper hconvex z, u = z + ρ • a) ↔ z = v := by
  have ha := proximalPoint_residual_mem hproper hconvex hv
  have hρ := hv.1
  have hstep : u = v + ρ • (ρ⁻¹ • (u - v)) := by
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  have hrel (z : H) :
      z ∈ SetValuedOperator.resolvent (ρ • subdifferential f hproper hconvex) u ↔
        ∃ a ∈ subdifferential f hproper hconvex z, u = z + ρ • a := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    change (∃ a ∈ subdifferential f hproper hconvex z, z + ρ • a = u) ↔ _
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  have hmono : (subdifferential f hproper hconvex).IsMonotone := by
    rw [subdifferential_eq_foundation]
    exact ERealFunction.isMonotone_subdifferential f hproper
  refine ⟨ha, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    exact SetValuedOperator.resolvent_unique_of_monotone hmono hρ
      ((hrel z).2 hz) ((hrel v).2 ⟨_, ha, hstep⟩)
  · rintro rfl
    exact ⟨_, ha, hstep⟩

/-- The paper's subdifferential of a proper lsc convex function is maximal monotone. -/
theorem subdifferential_isMaximalMonotone [CompleteSpace H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) (hlsc : LowerSemicontinuous f) :
    (subdifferential f hproper hconvex).IsMaximalMonotone := by
  have hgamma := (ERealFunction.mem_gamma_iff f).2 ⟨by
    intro x y a ha0 ha1
    simpa only [EReal.coe_sub, EReal.coe_one] using
      hconvex x y a (1 - a) ha0 (sub_nonneg.mpr ha1) (by ring), hlsc⟩
  have hmax := ERealFunction.subdifferential_isMaximalMonotone_of_mem_gammaZero
    (ERealFunction.properIoi_mem_gammaZero_of_mem_gamma hproper hgamma)
  rw [subdifferential_eq_foundation]
  exact hmax

/-- For a resolvent step, the Yosida approximation is the scaled displacement. -/
theorem yosidaApproximation_of_resolvent_step [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    {ρ : ℝ} (hρ : 0 < ρ) {u v : H} (hstep : ∃ a ∈ A v, u = v + ρ • a) :
    yosidaApproximation A hA ρ hρ u = ρ⁻¹ • (u - v) := by
  rw [yosidaApproximation_apply, ← (eq_resolvent_iff A hA ρ hρ u v).2 hstep]

/-- Each positive-index minimization step is the subdifferential resolvent step. -/
theorem proximalResidual_eq_yosidaApproximation [CompleteSpace H]
    {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) (hlsc : LowerSemicontinuous f)
    {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) (n : ℕ) :
    P.x (n + 1) =
        resolvent (subdifferential f hproper hconvex)
          (subdifferential_isMaximalMonotone hproper hconvex hlsc)
          (ρ (n + 1)) (P.positive n) (P.x n) ∧
      proximalResidual P ⟨n + 1, Nat.succ_pos n⟩ =
        yosidaApproximation (subdifferential f hproper hconvex)
          (subdifferential_isMaximalMonotone hproper hconvex hlsc)
          (ρ (n + 1)) (P.positive n) (P.x n) := by
  have hstep := (proximalPoint_subdifferential_resolvent hproper hconvex (P.step n)).2
    (P.x (n + 1)) |>.2 rfl
  have hA := subdifferential_isMaximalMonotone hproper hconvex hlsc
  refine ⟨(eq_resolvent_iff _ hA _ (P.positive n) _ _).2 hstep, ?_⟩
  rw [yosidaApproximation_of_resolvent_step _ hA (P.positive n) hstep]
  rfl

private theorem mem_value_iff_monotone_pair
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (x a : H) :
    a ∈ A x ↔ ∀ y : H, ∀ b ∈ A y, 0 ≤ inner ℝ (a - b) (x - y) := by
  refine ⟨fun ha _ b hb => hA.1 a ha b hb, ?_⟩
  intro hpair
  let B : SetValuedOperator H H := fun y => A y ∪ {b | y = x ∧ b = a}
  have hB : B.IsMonotone := by
    intro y z b hb c hc
    change b ∈ A y ∨ (y = x ∧ b = a) at hb
    change c ∈ A z ∨ (z = x ∧ c = a) at hc
    rcases hb with hb | ⟨rfl, rfl⟩ <;> rcases hc with hc | ⟨rfl, rfl⟩
    · exact hA.1 b hb c hc
    · have h₁ : b - c = -(c - b) := by abel
      have h₂ : y - z = -(z - y) := by abel
      simpa only [h₁, h₂, inner_neg_left, inner_neg_right, neg_neg] using hpair y b hb
    · exact hpair z c hc
    · simp
  have hAB : A.graph ⊆ B.graph := fun _ hp => Or.inl hp
  exact hA.2 B hB hAB (show (x, a) ∈ B.graph from Or.inr ⟨rfl, rfl⟩)

/-- Every value of a maximal monotone operator is closed and convex. -/
theorem maximalMonotone_value_closed_convex
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (x : H) :
    IsClosed (A x) ∧ Convex ℝ (A x) := by
  constructor
  · have hset : A x = ⋂ (y : H) (b : A y),
        {a : H | 0 ≤ inner ℝ (a - b.val) (x - y)} := by
      ext a
      simp only [Set.mem_iInter, Set.mem_setOf_eq, mem_value_iff_monotone_pair A hA x a,
        Subtype.forall]
    rw [hset]
    refine isClosed_iInter fun y => isClosed_iInter fun b => isClosed_le continuous_const ?_
    exact continuous_inner.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
  · intro a ha b hb r s hr hs hrs
    apply (mem_value_iff_monotone_pair A hA x _).2
    intro y c hc
    have ha' := hA.1 a ha c hc
    have hb' := hA.1 b hb c hc
    have hlin : r • a + s • b - c = r • (a - c) + s • (b - c) := by
      symm
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrs, one_smul]
    rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg hr ha') (mul_nonneg hs hb')

/-- On the domain of a maximal monotone operator, the least-norm value is unique. -/
theorem existsUnique_leastNormElement [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) {x : H} (hx : x ∈ A.dom) :
    ∃! v, IsLeastNormElement A x v := by
  obtain ⟨hclosed, hconvex⟩ := maximalMonotone_value_closed_convex A hA x
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ((SetValuedOperator.mem_dom_iff A x).mp hx) hclosed.isComplete hconvex (0 : H)
  have hvmin : ∀ w ∈ A x, ‖v‖ ≤ ‖w‖ := by
    intro w hw
    have hbelow : BddBelow (Set.range fun z : A x => ‖(0 : H) - z.val‖) :=
      ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
    simpa only [zero_sub, norm_neg] using hmin.le.trans (ciInf_le hbelow ⟨w, hw⟩)
  refine ⟨v, ⟨hv, hvmin⟩, ?_⟩
  intro w hw
  have heq : ‖w‖ = ‖v‖ := le_antisymm (hw.2 v hv) (hvmin w hw.1)
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hmid := hvmin _ (hconvex hv hw.1 hhalf hhalf (by norm_num))
  rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hhalf] at hmid
  have hsum : 2 * ‖v‖ ≤ ‖v + w‖ := by linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖v‖) hsum 2
  have hpara := parallelogram_law_with_norm ℝ v w
  rw [heq] at hpara
  have hzero : ‖v - w‖ = 0 := by
    have hle : ‖v - w‖ ^ 2 ≤ 0 := by nlinarith only [hpara, hsq]
    exact le_antisymm (le_of_not_gt fun hp => (not_lt_of_ge hle) (pow_pos hp 2))
      (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

end

end Guler1991
