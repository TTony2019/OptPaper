import Foundation.SetValued.Resolvent
import Mathlib.Tactic
import Foundation.SetValued.Minty
import Foundation.FixedPoint.Nonexpansive

/-! External Yosida resolvent identities and regularity. -/

open scoped Pointwise

private theorem scale_maximal_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : SetValuedOperator H H}
    (hA : A.IsMaximalMonotone) {c : ℝ} (hc : 0 < c) :
    SetValuedOperator.IsMaximalMonotone (fun x : H => c • A x) := by
  let S : SetValuedOperator H H := fun x : H => c • A x
  have hSmono : S.IsMonotone := by
    intro x y u hu v hv
    dsimp [S] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg hc.le (hA.1 a ha b hb)
  refine ⟨hSmono, ?_⟩
  intro B hBmono hsubset p hp
  rcases p with ⟨x, u⟩
  change u ∈ B x at hp
  let C : SetValuedOperator H H := fun z => c⁻¹ • B z
  have hCmono : C.IsMonotone := by
    intro x y a ha b hb
    dsimp [C] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg (inv_pos.mpr hc).le (hBmono u hu v hv)
  have hAC : A.graph ⊆ C.graph := by
    intro p hpA
    rcases p with ⟨z, a⟩
    change a ∈ A z at hpA
    change a ∈ C z
    dsimp [C]
    refine ⟨c • a, ?_, ?_⟩
    · exact (SetValuedOperator.mem_graph_iff B z (c • a)).mp
        (hsubset ((SetValuedOperator.mem_graph_iff S z (c • a)).mpr ⟨a, hpA, rfl⟩))
    · simp [smul_smul, inv_mul_cancel₀ hc.ne']
  have hCA : C.graph ⊆ A.graph := hA.2 C hCmono hAC
  change u ∈ S x
  dsimp [S]
  refine ⟨c⁻¹ • u, ?_, ?_⟩
  · exact (SetValuedOperator.mem_graph_iff A x (c⁻¹ • u)).mp
      (hCA ((SetValuedOperator.mem_graph_iff C x (c⁻¹ • u)).mpr ⟨u, hp, rfl⟩))
  · simp [smul_smul, mul_inv_cancel₀ hc.ne']

private theorem resolvent_nonempty_of_maximal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : SetValuedOperator H H}
    (hA : A.IsMaximalMonotone) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    (((lam) • A).resolvent x).Nonempty := by
  have hscaled : SetValuedOperator.IsMaximalMonotone (fun z : H => lam • A z) :=
    scale_maximal_monotone hA hlam
  rcases minty_surjective_of_maximal_monotone hscaled x with ⟨z, u, hu, hx⟩
  rcases hu with ⟨a, ha, rfl⟩
  refine ⟨z, ?_⟩
  rw [SetValuedOperator.mem_resolvent_smul_iff]
  dsimp [SetValuedOperator.identityAddScaled]
  exact ⟨a, ha, hx.symm⟩

theorem yosida_resolvent_regularities {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (lambda mu : ℝ)
    (hlambda : 0 < lambda) (hmu : 0 < mu) :
    (∀ x, (SetValuedOperator.resolvent ((lambda) • A) x).Nonempty) ∧
    (∀ x y p q, p ∈ SetValuedOperator.resolvent ((lambda) • A) x → q ∈ SetValuedOperator.resolvent ((lambda) • A) y →
      ‖p - q‖ ≤ ‖x - y‖) ∧
    (∀ x y p q, p ∈ SetValuedOperator.resolvent ((lambda) • A) x → q ∈ SetValuedOperator.resolvent ((lambda) • A) y →
      ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (x - y)) ∧
    (∀ x y a b,
      (∃ p ∈ SetValuedOperator.resolvent ((lambda) • A) x, x - p = lambda • a) →
      (∃ q ∈ SetValuedOperator.resolvent ((lambda) • A) y, y - q = lambda • b) →
      lambda * ‖a - b‖ ^ 2 ≤ inner ℝ (a - b) (x - y)) ∧
    (∀ x y a b,
      (∃ p ∈ SetValuedOperator.resolvent ((lambda) • A) x, x - p = lambda • a) →
      (∃ q ∈ SetValuedOperator.resolvent ((lambda) • A) y, y - q = lambda • b) →
      ‖a - b‖ ≤ lambda⁻¹ * ‖x - y‖) ∧
    (∀ x a,
      (∃ b, x - b = mu • a ∧ ∃ q ∈ SetValuedOperator.resolvent ((lambda) • A) b,
        b - q = lambda • a) ↔
      ∃ r ∈ SetValuedOperator.resolvent (((lambda + mu)) • A) x,
        x - r = (lambda + mu) • a) := by
  have hfirm : ∀ x y p q, p ∈ ((lambda) • A).resolvent x → q ∈ ((lambda) • A).resolvent y →
      ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (x - y) := by
    intro x y p q hp hq
    rw [SetValuedOperator.mem_resolvent_smul_iff] at hp hq
    dsimp [SetValuedOperator.identityAddScaled] at hp hq
    rcases hp with ⟨a, ha, hx⟩
    rcases hq with ⟨b, hb, hy⟩
    have hxy : x - y = (p - q) + lambda • (a - b) := by
      calc
        x - y = (p + lambda • a) - (q + lambda • b) := by rw [hx, hy]
        _ = (p - q) + lambda • (a - b) := by rw [smul_sub]; abel
    have hmono : 0 ≤ inner ℝ (a - b) (p - q) := hA.1 a ha b hb
    rw [hxy, inner_add_right, real_inner_smul_right]
    have hself : inner ℝ (p - q) (p - q) = ‖p - q‖ ^ 2 := by simp
    rw [hself]
    have hcomm : inner ℝ (p - q) (a - b) = inner ℝ (a - b) (p - q) := real_inner_comm _ _
    rw [hcomm]
    nlinarith [mul_nonneg hlambda.le hmono]
  have hnonexp : ∀ x y p q, p ∈ ((lambda) • A).resolvent x → q ∈ ((lambda) • A).resolvent y →
      ‖p - q‖ ≤ ‖x - y‖ := by
    intro x y p q hp hq
    have hf := hfirm x y p q hp hq
    have hcs : inner ℝ (p - q) (x - y) ≤ ‖p - q‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hs : ‖p - q‖ ^ 2 ≤ ‖p - q‖ * ‖x - y‖ := hf.trans hcs
    by_cases hz : ‖p - q‖ = 0
    · rw [hz]
      exact norm_nonneg _
    · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      nlinarith
  have hcoco : ∀ x y a b,
      (∃ p ∈ ((lambda) • A).resolvent x, x - p = lambda • a) →
      (∃ q ∈ ((lambda) • A).resolvent y, y - q = lambda • b) →
      lambda * ‖a - b‖ ^ 2 ≤ inner ℝ (a - b) (x - y) := by
    intro x y a b hpa hqb
    rcases hpa with ⟨p, hp, hxp⟩
    rcases hqb with ⟨q, hq, hyq⟩
    rw [SetValuedOperator.mem_resolvent_smul_iff] at hp hq
    dsimp [SetValuedOperator.identityAddScaled] at hp hq
    rcases hp with ⟨aa, haa, hx⟩
    rcases hq with ⟨bb, hbb, hy⟩
    have haa_eq : aa = a := by
      have heq : lambda • aa = lambda • a := calc
        lambda • aa = x - p := by rw [← hx]; abel
        _ = lambda • a := hxp
      have := congrArg (fun z : H => lambda⁻¹ • z) heq
      simpa [smul_smul, inv_mul_cancel₀ hlambda.ne'] using this
    have hbb_eq : bb = b := by
      have heq : lambda • bb = lambda • b := calc
        lambda • bb = y - q := by rw [← hy]; abel
        _ = lambda • b := hyq
      have := congrArg (fun z : H => lambda⁻¹ • z) heq
      simpa [smul_smul, inv_mul_cancel₀ hlambda.ne'] using this
    subst aa
    subst bb
    have hxy : x - y = (p - q) + lambda • (a - b) := by
      calc
        x - y = (p + lambda • a) - (q + lambda • b) := by rw [hx, hy]
        _ = (p - q) + lambda • (a - b) := by rw [smul_sub]; abel
    have hmono : 0 ≤ inner ℝ (a - b) (p - q) := hA.1 a haa b hbb
    rw [hxy, inner_add_right, real_inner_smul_right]
    have hself : inner ℝ (a - b) (a - b) = ‖a - b‖ ^ 2 := by simp
    rw [hself]
    nlinarith
  have hlip : ∀ x y a b,
      (∃ p ∈ ((lambda) • A).resolvent x, x - p = lambda • a) →
      (∃ q ∈ ((lambda) • A).resolvent y, y - q = lambda • b) →
      ‖a - b‖ ≤ lambda⁻¹ * ‖x - y‖ := by
    intro x y a b hpa hqb
    have hc := hcoco x y a b hpa hqb
    have hcs : inner ℝ (a - b) (x - y) ≤ ‖a - b‖ * ‖x - y‖ := real_inner_le_norm _ _
    have hp : lambda * ‖a - b‖ ^ 2 ≤ ‖a - b‖ * ‖x - y‖ := hc.trans hcs
    by_cases hz : ‖a - b‖ = 0
    · rw [hz]
      exact mul_nonneg (inv_nonneg.mpr hlambda.le) (norm_nonneg _)
    · have hpos : 0 < ‖a - b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hmain : lambda * ‖a - b‖ ≤ ‖x - y‖ := by nlinarith
      calc
        ‖a - b‖ = lambda⁻¹ * (lambda * ‖a - b‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlambda.ne', one_mul]
        _ ≤ lambda⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hlambda.le)
  refine ⟨?_, hnonexp, hfirm, hcoco, hlip, ?_⟩
  · intro x
    exact resolvent_nonempty_of_maximal hA hlambda x
  · intro x a
    constructor
    · rintro ⟨b, hxb, q, hq, hbq⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff] at hq
      dsimp [SetValuedOperator.identityAddScaled] at hq
      rcases hq with ⟨c, hc, hb⟩
      have hca : c = a := by
        have heq : lambda • c = lambda • a := calc
          lambda • c = b - q := by rw [← hb]; abel
          _ = lambda • a := hbq
        have := congrArg (fun z : H => lambda⁻¹ • z) heq
        simpa [smul_smul, inv_mul_cancel₀ hlambda.ne'] using this
      refine ⟨q, ?_, ?_⟩
      · rw [SetValuedOperator.mem_resolvent_smul_iff]
        dsimp [SetValuedOperator.identityAddScaled]
        refine ⟨a, by simpa [hca] using hc, ?_⟩
        calc
          q + (lambda + mu) • a = b + mu • a := by rw [← hb, hca, add_smul]; abel
          _ = x := by calc
            b + mu • a = b + (x - b) := by rw [hxb]
            _ = x := by abel
      · have hxq : x = q + (lambda + mu) • a := by
          calc
            x = b + mu • a := by calc
              x = b + (x - b) := by abel
              _ = b + mu • a := by rw [hxb]
            _ = q + (lambda + mu) • a := by rw [← hb, hca, add_smul]; abel
        rw [hxq, add_smul]
        abel
    · rintro ⟨r, hr, hxr⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff] at hr
      dsimp [SetValuedOperator.identityAddScaled] at hr
      rcases hr with ⟨c, hc, hx⟩
      have hca : c = a := by
        have heq : (lambda + mu) • c = (lambda + mu) • a := calc
          (lambda + mu) • c = x - r := by rw [← hx]; abel
          _ = (lambda + mu) • a := hxr
        have := congrArg (fun z : H => (lambda + mu)⁻¹ • z) heq
        simpa [smul_smul, inv_mul_cancel₀ (add_pos hlambda hmu).ne'] using this
      let b : H := r + lambda • a
      refine ⟨b, ?_, r, ?_, ?_⟩
      · dsimp [b]
        rw [show x = r + (lambda + mu) • a by simpa [hca] using hx.symm, add_smul]
        abel
      · rw [SetValuedOperator.mem_resolvent_smul_iff]
        dsimp [SetValuedOperator.identityAddScaled]
        refine ⟨a, by simpa [hca] using hc, ?_⟩
        rfl
      · dsimp [b]
        abel
