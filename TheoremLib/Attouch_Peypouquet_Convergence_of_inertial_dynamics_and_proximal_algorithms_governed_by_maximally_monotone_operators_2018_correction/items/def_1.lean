import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_4
import Foundation.SetValued.Yosida

open scoped Pointwise

/-- The set-valued graph of the paper's Yosida regularization. -/
def paperYosidaApproximation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H)
    (lambda : ℝ) (hlambda : 0 < lambda) : SetValuedOperator H H :=
  fun x => {a | ∃ p ∈ SetValuedOperator.resolvent (lambda • A) x, x - p = lambda • a}

/-- For a maximally monotone operator, the graph is the canonical Yosida map's singleton lift. -/
theorem paperYosidaApproximation_eq_foundation {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (lambda : ℝ)
    (hlambda : 0 < lambda) :
    paperYosidaApproximation A lambda hlambda =
      (SetValuedOperator.yosidaRegularization A hA lambda hlambda).toSetValuedOperator := by
  funext x
  ext a
  change (∃ p ∈ SetValuedOperator.resolvent (lambda • A) x, x - p = lambda • a) ↔
    a ∈ (SetValuedOperator.yosidaRegularization A hA lambda hlambda).toSetValuedOperator x
  rw [SetValuedOperator.resolvent_eq_resolventMap A hA lambda hlambda]
  simp only [Function.toSetValuedOperator_apply, Set.mem_singleton_iff,
    SetValuedOperator.yosidaRegularization]
  constructor
  · rintro ⟨p, rfl, hp⟩
    rw [hp, smul_smul, inv_mul_cancel₀ hlambda.ne', one_smul]
  · intro ha
    refine ⟨_, rfl, ?_⟩
    rw [ha, smul_smul, mul_inv_cancel₀ hlambda.ne', one_smul]

theorem paperYosidaApproximation_mem_original {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (lambda : ℝ)
    (hlambda : 0 < lambda) {x a : H} (ha : a ∈ paperYosidaApproximation A lambda hlambda x) :
    a ∈ A (x - lambda • a) := by
  rw [paperYosidaApproximation_eq_foundation A hA lambda hlambda,
    Function.toSetValuedOperator_apply, Set.mem_singleton_iff] at ha
  rw [ha]
  exact (SetValuedOperator.yosidaRegularization_properties A hA lambda hlambda).2.2.1 x

theorem yosida_resolvent_nonexpansive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (lambda : ℝ)
    (hlambda : 0 < lambda) (x y : H) :
    ‖SetValuedOperator.resolventMap A hA lambda hlambda x -
      SetValuedOperator.resolventMap A hA lambda hlambda y‖ ≤ ‖x - y‖ :=
  SetValuedOperator.resolvent_selection_nonexpansive_single A hA.1 hlambda
    (SetValuedOperator.resolventMap A hA lambda hlambda)
    (SetValuedOperator.resolventMap_mem A hA lambda hlambda) x y

/-! The zero set `A⁻¹(0)`. -/
def zeroSet {H : Type*} [Zero H] (A : SetValuedOperator H H) : Set H :=
  {x | 0 ∈ A x}

theorem yosida_definition_data {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (_hA : A.IsMaximalMonotone) (lambda mu : ℝ)
    (hlambda : 0 < lambda) (_hmu : 0 < mu) :
    SetValuedOperator.resolvent ((lambda) • A) = (SetValuedOperator.identityAddScaled A lambda).inverse ∧
    ∀ x, ∀ a ∈ paperYosidaApproximation A lambda hlambda x,
      x - lambda • a ∈ SetValuedOperator.resolvent ((lambda) • A) x := by
  constructor
  · funext x
    ext y
    exact SetValuedOperator.mem_resolvent_smul_iff A lambda x y
  · intro x a ha
    rcases ha with ⟨p, hp, hxp⟩
    have hp_eq : p = x - lambda • a := by
      rw [← hxp]
      abel
    simpa [← hp_eq] using hp

/-- The paper's Yosida data: firm resolvent regularity, cocoercivity, and the common zero set. -/
theorem yosida_regularization_properties {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (lambda mu : ℝ)
    (hlambda : 0 < lambda) (hmu : 0 < mu) :
    (∀ x, (SetValuedOperator.resolvent ((lambda) • A) x).Nonempty) ∧
    (∀ x y p q, p ∈ SetValuedOperator.resolvent ((lambda) • A) x → q ∈ SetValuedOperator.resolvent ((lambda) • A) y →
      ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (x - y)) ∧
    (∀ x y a b, a ∈ paperYosidaApproximation A lambda hlambda x →
      b ∈ paperYosidaApproximation A lambda hlambda y →
      lambda * ‖a - b‖ ^ 2 ≤ inner ℝ (a - b) (x - y)) ∧
    paperYosidaApproximation (paperYosidaApproximation A lambda hlambda) mu hmu =
      paperYosidaApproximation A (lambda + mu) (by linarith) ∧
    SetValuedOperator.resolvent ((mu) • (paperYosidaApproximation A lambda hlambda)) =
      (fun x => {p | ∃ q ∈ SetValuedOperator.resolvent (((lambda + mu)) • A) x,
        p = (lambda / (lambda + mu)) • x + (mu / (lambda + mu)) • q}) ∧
    zeroSet A = {x | 0 ∈ paperYosidaApproximation A lambda hlambda x} := by
  rcases yosida_resolvent_regularities A hA lambda mu hlambda hmu with
    ⟨hnonempty, hnonexp, hfirm, hcoco, hlip, htwo⟩
  have hsum_ne : lambda + mu ≠ 0 := (add_pos hlambda hmu).ne'
  refine ⟨hnonempty, hfirm, ?_, ?_, ?_, ?_⟩
  · intro x y a b hax hby
    exact hcoco x y a b hax hby
  · funext x
    ext a
    constructor
    · rintro ⟨b, hb, hxb⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled] at hb
      rcases hb with ⟨c, hc, hbc⟩
      rcases hc with ⟨q, hq, hbq⟩
      have hca : c = a := by
        have heq : mu • c = mu • a := by
          calc
            mu • c = x - b := by rw [← hbc]; abel
            _ = mu • a := hxb
        have hi := congrArg (fun z : H => mu⁻¹ • z) heq
        simpa [smul_smul, inv_mul_cancel₀ hmu.ne'] using hi
      exact (htwo x a).mp ⟨b, hxb, q, hq, by simpa [hca] using hbq⟩
    · rintro ⟨r, hr, hxr⟩
      rcases (htwo x a).mpr ⟨r, hr, hxr⟩ with ⟨b, hxb, q, hq, hbq⟩
      refine ⟨b, ?_, hxb⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled]
      refine ⟨a, ⟨q, hq, hbq⟩, ?_⟩
      calc
        b + mu • a = b + (x - b) := by rw [hxb]
        _ = x := by abel
  · funext x
    ext p
    constructor
    · intro hp
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled] at hp
      rcases hp with ⟨a, ha, hxp⟩
      rcases ha with ⟨q, hq, hpq⟩
      have hxm : x - p = mu • a := by rw [← hxp]; abel
      rcases (htwo x a).mp ⟨p, hxm, q, hq, hpq⟩ with ⟨r, hr, hxr⟩
      refine ⟨r, hr, ?_⟩
      have hx : x = r + (lambda + mu) • a := by rw [← hxr]; abel
      have hpform : p = x - mu • a := by rw [← hxm]; abel
      have hmul : lambda / (lambda + mu) * (lambda + mu) = lambda := by
        field_simp
      have hcoeff : lambda / (lambda + mu) + mu / (lambda + mu) = 1 := by
        field_simp
      rw [hpform, hx, smul_add, smul_smul, hmul]
      calc
        r + (lambda + mu) • a - mu • a = r + lambda • a := by
          rw [add_smul]
          abel
        _ = (lambda / (lambda + mu)) • r + lambda • a + (mu / (lambda + mu)) • r := by
          calc
            r + lambda • a =
                (lambda / (lambda + mu) + mu / (lambda + mu)) • r + lambda • a := by
                  rw [hcoeff, one_smul]
            _ = (lambda / (lambda + mu)) • r + lambda • a + (mu / (lambda + mu)) • r := by
                  rw [add_smul]
                  abel
    · rintro ⟨r, hr, hp⟩
      let a : H := (lambda + mu)⁻¹ • (x - r)
      have hxr : x - r = (lambda + mu) • a := by
        dsimp [a]
        rw [smul_smul, mul_inv_cancel₀ hsum_ne, one_smul]
      rcases (htwo x a).mpr ⟨r, hr, hxr⟩ with ⟨b, hxb, q, hq, hbq⟩
      have hxb' : x = b + mu • a := by rw [← hxb]; abel
      have hbr : b = r + lambda • a := by
        calc
          b = x - mu • a := by rw [← hxb]; abel
          _ = (r + (lambda + mu) • a) - mu • a := by rw [← hxr]; abel
          _ = r + lambda • a := by rw [add_smul]; abel
      have hpb : p = b := by
        have hmul : lambda / (lambda + mu) * (lambda + mu) = lambda := by
          field_simp
        have hcoeff : lambda / (lambda + mu) + mu / (lambda + mu) = 1 := by
          field_simp
        have hx : x = r + (lambda + mu) • a := by rw [← hxr]; abel
        calc
          p = (lambda / (lambda + mu)) • x + (mu / (lambda + mu)) • r := hp
          _ = (lambda / (lambda + mu)) • (r + (lambda + mu) • a) +
              (mu / (lambda + mu)) • r := by rw [hx]
          _ = (lambda / (lambda + mu)) • r + lambda • a +
              (mu / (lambda + mu)) • r := by rw [smul_add, smul_smul, hmul]
          _ = (lambda / (lambda + mu) + mu / (lambda + mu)) • r + lambda • a := by
              rw [add_smul]
              abel
          _ = r + lambda • a := by rw [hcoeff, one_smul]
          _ = b := hbr.symm
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled]
      rw [hpb]
      exact ⟨a, ⟨q, hq, hbq⟩, hxb'.symm⟩
  · ext x
    constructor
    · intro hx
      change (0 : H) ∈ A x at hx
      refine ⟨x, ?_, by simp⟩
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled]
      exact ⟨0, hx, by simp⟩
    · rintro ⟨p, hp, hxp⟩
      have hpx : p = x := by
        have : x - p = 0 := by simpa using hxp
        exact (sub_eq_zero.mp this).symm
      rw [SetValuedOperator.mem_resolvent_smul_iff,
        SetValuedOperator.identityAddScaled] at hp
      rcases hp with ⟨a, ha, hpa⟩
      have ha0 : a = 0 := by
        have hsmul : lambda • a = 0 := by
          calc
            lambda • a = x - p := by rw [← hpa]; abel
            _ = 0 := by rw [hpx]; simp
        exact (smul_eq_zero.mp hsmul).resolve_left hlambda.ne'
      change (0 : H) ∈ A x
      simpa [hpx, ha0] using ha
