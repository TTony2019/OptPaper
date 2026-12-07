import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_6
import Foundation.Differentiation.MoreauGradient
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.Definability

open ERealFunction FirstOrder
open scoped BigOperators Topology InnerProductSpace

noncomputable section

namespace AttouchAdlyLe2023

local instance : FirstOrder.Ring.CompatibleRing ℝ := FirstOrder.Ring.compatibleRingOfRing ℝ

private abbrev Coordinates (H : Type*) [AddCommGroup H] [Module ℝ H] :=
  Fin (Module.finrank ℝ H)

private def fromCoordinates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (v : Coordinates H → ℝ) : H :=
  (stdOrthonormalBasis ℝ H).repr.symm (WithLp.toLp 2 v)

private theorem fromCoordinates_surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] :
    Function.Surjective (fromCoordinates (H := H)) := by
  intro x
  exact ⟨WithLp.ofLp ((stdOrthonormalBasis ℝ H).repr x), by simp [fromCoordinates]⟩

private theorem norm_sub_sq_coordinates {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (v w : Coordinates H → ℝ) :
    ‖fromCoordinates (H := H) v - fromCoordinates w‖ ^ 2 = ∑ i, (v i - w i) ^ 2 := by
  simp only [fromCoordinates, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- Semialgebraicity of an extended-real function via its strict epigraph in orthonormal
coordinates. The strict epigraph is definable in the real field with real parameters,
the first-order characterization of semialgebraic sets by Tarski–Seidenberg. -/
def IsSemialgebraic {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (f : H → EReal) : Prop :=
  (Set.univ : Set ℝ).Definable Language.ring
    {v : Option (Coordinates H) → ℝ | f (fromCoordinates (v ∘ some)) < (v none : EReal)}

private abbrev RingDefinable {α : Type*} (f : (α → ℝ) → ℝ) : Prop :=
  (Set.univ : Set ℝ).DefinableFun Language.ring f

private theorem definable_coord {α : Type*} (i : α) :
    RingDefinable (fun v : α → ℝ => v i) :=
  Set.DefinableFun.proj Language.ring

private theorem definable_add {α : Type*} {f g : (α → ℝ) → ℝ}
    (hf : RingDefinable f) (hg : RingDefinable g) :
    RingDefinable (fun v => f v + g v) := by
  have h : RingDefinable (fun v : Fin 2 → ℝ => v 0 + v 1) := by
    simpa using ((Language.Term.var (0 : Fin 2) + Language.Term.var (1 : Fin 2) :
      Language.ring.Term (Fin 2)).definableFun_realize (M := ℝ) |>.of_empty)
  have hmap : (Set.univ : Set ℝ).DefinableMap Language.ring (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact h.comp hmap

private theorem definable_mul {α : Type*} {f g : (α → ℝ) → ℝ}
    (hf : RingDefinable f) (hg : RingDefinable g) :
    RingDefinable (fun v => f v * g v) := by
  have h : RingDefinable (fun v : Fin 2 → ℝ => v 0 * v 1) := by
    simpa using ((Language.Term.var (0 : Fin 2) * Language.Term.var (1 : Fin 2) :
      Language.ring.Term (Fin 2)).definableFun_realize (M := ℝ) |>.of_empty)
  have hmap : (Set.univ : Set ℝ).DefinableMap Language.ring (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact h.comp hmap

private theorem definable_const {α : Type*} (c : ℝ) : RingDefinable (fun _ : α → ℝ => c) :=
  Language.definableFun_const Language.ring α (Set.mem_univ c)

private theorem definable_sub {α : Type*} {f g : (α → ℝ) → ℝ}
    (hf : RingDefinable f) (hg : RingDefinable g) :
    RingDefinable (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    definable_add hf (definable_mul (definable_const (-1)) hg)

private theorem definable_sum {α ι : Type*} {f : ι → (α → ℝ) → ℝ} (s : Finset ι)
    (hf : ∀ i ∈ s, RingDefinable (f i)) :
    RingDefinable (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (definable_const (α := α) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact definable_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private abbrev RingDefinableSet {α : Type*} (s : Set (α → ℝ)) : Prop :=
  (Set.univ : Set ℝ).Definable Language.ring s

private theorem definable_forall {α β : Type*} [Finite β]
    {p : ((α ⊕ β) → ℝ) → Prop} (hp : RingDefinableSet {v | p v}) :
    RingDefinableSet {v : α → ℝ | ∀ u : β → ℝ, p (Sum.elim v u)} := by
  simpa only [Set.compl_setOf, Set.mem_setOf_eq, not_exists, not_not] using
    hp.compl.exists_of_finite.compl

private theorem definable_lt {α : Type*} [Finite α] {f g : (α → ℝ) → ℝ}
    (hf : RingDefinable f) (hg : RingDefinable g) :
    RingDefinableSet {v | f v < g v} := by
  let w : ((α ⊕ Unit) → ℝ) → ℝ := fun v => v (Sum.inr ())
  have hw : RingDefinable w := definable_coord _
  have lift (k : (α → ℝ) → ℝ) (hk : RingDefinable k) :
      RingDefinable (fun v : (α ⊕ Unit) → ℝ => k (v ∘ Sum.inl)) := by
    exact hk.comp fun _ => definable_coord _
  have heq := (definable_mul hw hw).setOf_eq (definable_sub (lift g hg) (lift f hf))
  have hne := (hw.setOf_eq (definable_const 0)).compl
  convert (heq.inter hne).exists_of_finite using 1
  ext v
  change f v < g v ↔ ∃ u : Unit → ℝ, u () * u () = g v - f v ∧ u () ≠ 0
  constructor
  · intro h
    have hs := sub_pos.mpr h
    exact ⟨fun _ => Real.sqrt (g v - f v), by rw [← pow_two, Real.sq_sqrt hs.le],
      (Real.sqrt_pos.2 hs).ne'⟩
  · rintro ⟨u, hu, hne⟩
    have hpos := mul_self_pos.mpr hne
    exact sub_pos.mp (hu ▸ hpos)

private theorem definable_from_strict_epigraph {α : Type*} [Finite α] {f : (α → ℝ) → ℝ}
    (hf : RingDefinableSet {v : Option α → ℝ | f (v ∘ some) < v none}) :
    RingDefinable f := by
  let lift : Option α → Option α ⊕ Unit := fun i =>
    match i with
    | none => Sum.inr ()
    | some j => Sum.inl (some j)
  have hl := hf.preimage_comp lift
  have hr := definable_lt (definable_coord (Sum.inl none : Option α ⊕ Unit))
    (definable_coord (Sum.inr ()))
  have h := definable_forall
    ((hl.inter hr).union (hl.compl.inter hr.compl))
  unfold RingDefinable Set.DefinableFun
  convert h using 1
  ext v
  change f (v ∘ some) = v none ↔
    ∀ u : Unit → ℝ, (f (v ∘ some) < u () ∧ v none < u ()) ∨
      (¬ f (v ∘ some) < u () ∧ ¬ v none < u ())
  constructor
  · rintro heq u
    rw [heq]
    by_cases hp : v none < u () <;> simp [hp]
  · intro heq
    apply le_antisymm
    · by_contra! hlt
      simpa [hlt, lt_irrefl] using heq (fun _ => f (v ∘ some))
    · by_contra! hlt
      simpa [hlt, lt_irrefl] using heq (fun _ => v none)

private theorem add_coe_lt_coe_iff (a : EReal) (c t : ℝ) :
    a + (c : EReal) < (t : EReal) ↔ a < ((t - c : ℝ) : EReal) := by
  cases a <;> simp [-EReal.coe_sub, ← EReal.coe_add, lt_sub_iff_add_lt]

/-- The strict epigraph of the Moreau envelope is a projection of a definable set. -/
theorem moreauEnvelope_isSemialgebraic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → EReal}
    (hf : IsSemialgebraic f) (γ : PosReal) :
    IsSemialgebraic (moreauEnvelope f γ) := by
  let ι := Coordinates H
  let shifted : ((Option ι ⊕ ι) → ℝ) → Option ι → ℝ := fun w i => match i with
    | none => w (Sum.inl none) - (1 / (2 * (γ : ℝ))) *
        ∑ i, (w (Sum.inl (some i)) - w (Sum.inr i)) ^ 2
    | some i => w (Sum.inr i)
  have hshifted : (Set.univ : Set ℝ).DefinableMap Language.ring shifted := by
    intro i
    cases i with
    | none =>
        change RingDefinable (fun w => w (Sum.inl none) - (1 / (2 * (γ : ℝ))) *
          ∑ i, (w (Sum.inl (some i)) - w (Sum.inr i)) ^ 2)
        refine definable_sub (definable_coord (Sum.inl none))
          (definable_mul (definable_const _) ?_)
        refine definable_sum _ (fun j _ => ?_)
        have hsub := definable_sub (definable_coord (Sum.inl (some j) : Option ι ⊕ ι))
          (definable_coord (Sum.inr j))
        simpa only [pow_two] using definable_mul hsub hsub
    | some i => exact definable_coord (Sum.inr i)
  have hpreimage := (show (Set.univ : Set ℝ).Definable Language.ring
    {v : Option ι → ℝ | f (fromCoordinates (v ∘ some)) < (v none : EReal)} from hf)
      |>.preimage_map hshifted |>.exists_of_finite
  unfold IsSemialgebraic
  convert hpreimage using 1
  ext v
  change moreauEnvelope f γ (fromCoordinates (v ∘ some)) < (v none : EReal) ↔
    ∃ w : ι → ℝ, f (fromCoordinates w) <
      ((v none - (1 / (2 * (γ : ℝ))) * ∑ i, (v (some i) - w i) ^ 2 : ℝ) : EReal)
  rw [moreauEnvelope_apply, iInf_lt_iff]
  simp only [add_coe_lt_coe_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := fromCoordinates_surjective y
    exact ⟨w, by simpa only [norm_sub_sq_coordinates] using hy⟩
  · rintro ⟨w, hw⟩
    exact ⟨fromCoordinates w, by simpa only [norm_sub_sq_coordinates] using hw⟩

end AttouchAdlyLe2023

private theorem real_positive_quadratic_hasKL (a : ℝ) (ha : 0 < a) :
    HasKLProperty (fun x : ℝ => a * x^2 / 2) (fun x => a * x) := by
  have hderiv (x : ℝ) : HasDerivAt (fun x : ℝ => a * x ^ 2 / 2) (a * x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul a).div_const 2 using 1
    simp
    <;> ring
  constructor
  · exact fun x => (hderiv x).differentiableAt
  constructor
  · intro x v
    rw [(hderiv x).hasFDerivAt.fderiv]
    change v * (a * x) = ⟪a * x, v⟫_ℝ
    rfl
  intro x hx
  have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left ha.ne'
  subst x
  let c := Real.sqrt (2 / a)
  let θ (t : ℝ) := c * Real.sqrt t
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos two_pos ha)
  have hθ : Continuous θ := continuous_const.mul Real.continuous_sqrt
  have hmono : Monotone θ := fun x y hxy =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hc.le
  have hconc : ConcaveOn ℝ (Set.Ico 0 1) θ := by
    have hs := Real.strictConcaveOn_sqrt.concaveOn.subset Set.Ico_subset_Ici_self
      (convex_Ico (0 : ℝ) 1)
    simpa only [smul_eq_mul] using hs.smul hc.le
  refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, θ, hθ.continuousOn, hconc,
    hmono.monotoneOn _, fun t _ => mul_nonneg hc.le (Real.sqrt_nonneg _),
    by simp [θ], θ, fun _ => rfl, ?_, ?_⟩
  · intro t ht
    exact (contDiffAt_const.mul (Real.contDiffAt_sqrt ht.1.ne')).contDiffWithinAt
  · intro x _ hx _ 
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div] at hx ⊢
    rw [sub_zero]
    have hd : HasDerivAt θ (c * (1 / (2 * Real.sqrt (a * x^2 / 2)))) (a * x^2 / 2) :=
      (Real.hasDerivAt_sqrt hx.ne').const_mul c
    rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    have harg : a * x^2 / 2 = (a/2) * x^2 := by ring
    rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    have hprod : c * Real.sqrt (a / 2) = 1 := by
      dsimp [c]
      rw [← Real.sqrt_mul (by positivity), show 2/a * (a/2) = 1 by field_simp, Real.sqrt_one]
    have hxne : |x| ≠ 0 := by
      intro hz
      have h0 := abs_eq_zero.mp hz
      simp [h0] at hx
    have hhalf : Real.sqrt (a/2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hsq := Real.sq_sqrt (show 0 ≤ a/2 by positivity)
    have hcEq : c = (Real.sqrt (a/2))⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff hhalf).2
      exact hprod
    rw [hcEq]
    apply le_of_eq
    field_simp [hxne, hhalf]
    nlinarith [hsq]


private theorem real_quadratic_hasKL (a b c : ℝ) :
    HasKLProperty (fun x : ℝ => a * x ^ 2 / 2 + b * x + c) (fun x => a * x + b) := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => a * x ^ 2 / 2 + b * x + c) (a * x + b) x := by
    convert (((((hasDerivAt_id x).pow 2).const_mul a).div_const 2).add
      ((hasDerivAt_id x).const_mul b)).add_const c using 1
    simp
    <;> ring
  refine ⟨fun x => (hd x).differentiableAt, ?_, ?_⟩
  · intro x v
    rw [(hd x).hasFDerivAt.fderiv]
    rfl
  · intro z hz
    have hdiff (x : ℝ) :
        (a * x ^ 2 / 2 + b * x + c) - (a * z ^ 2 / 2 + b * z + c) =
          a * (x - z) ^ 2 / 2 := by
      have h := congrArg (fun d : ℝ => d * (x - z)) hz
      dsimp at h
      nlinarith [h]
    have hgrad (x : ℝ) : a * x + b = a * (x - z) := by
      dsimp at hz
      linarith [hz]
    by_cases ha : 0 < a
    · obtain ⟨eta, hη, U, hU, θ, hθC, hθConc, hθMon, hθPos, hθ0, θ', hθeq, hθD, hθineq⟩ :=
        (real_positive_quadratic_hasKL a ha).2.2 0 (by simp)
      let V := (fun x : ℝ => x - z) ⁻¹' U
      have hV : V ∈ 𝓝 z := by
        have hc : Continuous (fun x : ℝ => x - z) := continuous_id.sub continuous_const
        exact hc.continuousAt.eventually (by simpa using hU)
      refine ⟨eta, hη, V, hV, θ, hθC, hθConc, hθMon, hθPos, hθ0, θ', hθeq, hθD, ?_⟩
      intro x hx hl hu
      have hpos : 0 < a * (x - z) ^ 2 / 2 := by
        dsimp at hl
        rw [← hdiff]
        exact sub_pos.mpr hl
      have hsmall : a * (x - z) ^ 2 / 2 < eta := by
        dsimp at hu
        rw [← hdiff]
        linarith
      have h := hθineq (x - z) hx
        (by simpa using hpos) (by simpa using hsmall)
      dsimp at h ⊢
      rw [hdiff, hgrad]
      simpa using h
    · refine ⟨1, zero_lt_one, Set.univ, Filter.univ_mem, id, continuous_id.continuousOn,
        concaveOn_id (convex_Ico 0 1), monotone_id.monotoneOn _,
        fun t ht => ht.1, rfl, id, fun _ => rfl, contDiffOn_id, ?_⟩
      intro x _ h _
      dsimp at h
      have hh := sub_pos.mpr h
      rw [hdiff] at hh
      have hbound : a * (x - z) ^ 2 / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ha)
          (sq_nonneg _)) two_pos.le
      exact False.elim (not_lt_of_ge hbound hh)

private theorem real_shifted_quadratic_moreau_formula (a lam u c x : ℝ) (ha : 0 ≤ a) (hlam : 0 < lam) :
    ({}^[⟨lam, hlam⟩] (fun y : ℝ => a * (y - u)^2 / 2 + c)) x =
      ((a / (1 + lam * a) * (x - u)^2 / 2 + c : ℝ) : EReal) := by
  rw [moreauEnvelope_apply]
  let p := u + (x - u) / (1 + lam * a)
  have hden : 0 < 1 + lam * a := by positivity
  have hformula (y : ℝ) : a * (y - u) ^ 2 / 2 + c + (1 / (2 * lam)) * (x - y) ^ 2 =
        a / (1 + lam * a) * (x - u) ^ 2 / 2 + c + ((1 + lam * a) / (2 * lam)) * (y - p) ^ 2 := by
    dsimp [p]
    field_simp [hlam.ne', hden.ne']
    <;> ring
  apply le_antisymm
  · apply iInf_le_of_le p
    change ((a * (p - u) ^ 2 / 2 + c : ℝ) : EReal) + ((1 / (2 * lam) * ‖x - p‖ ^ 2 : ℝ) : EReal) ≤ _
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs, hformula]
    simp
  · apply le_iInf
    intro y
    change _ ≤ ((a * (y - u) ^ 2 / 2 + c : ℝ) : EReal) + ((1 / (2 * lam) * ‖x - y‖ ^ 2 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs, sq_abs, hformula]
    exact le_add_of_nonneg_right (by positivity)

/-- The envelopes of shifted scalar convex quadratics have polynomial graphs,
and their difference has the KL property for every choice of curvatures,
centers, and additive constants. -/
theorem ext_thm_4 (a b u v c d lam : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam : 0 < lam) :
    (∀ x y : ℝ, ({}^[⟨lam, hlam⟩] (fun t : ℝ => a * (t-u)^2 / 2 + c)) x = (y : EReal) ↔
      2 * (1 + lam * a) * (y-c) - a * (x-u)^2 = 0) ∧
    (∀ x y : ℝ, ({}^[⟨lam, hlam⟩] (fun t : ℝ => b * (t-v)^2 / 2 + d)) x = (y : EReal) ↔
      2 * (1 + lam * b) * (y-d) - b * (x-v)^2 = 0) ∧
    (∃ grad : ℝ → ℝ, HasKLProperty
      (fun x => (({}^[⟨lam, hlam⟩] (fun t : ℝ => a * (t-u)^2 / 2 + c)) x).toReal -
        (({}^[⟨lam, hlam⟩] (fun t : ℝ => b * (t-v)^2 / 2 + d)) x).toReal) grad) := by
  have graph (k p r : ℝ) (hk : 0 ≤ k) (x y : ℝ) :
      ({}^[⟨lam, hlam⟩] (fun t : ℝ => k * (t-p)^2 / 2 + r)) x = (y : EReal) ↔
      2 * (1 + lam * k) * (y-r) - k * (x-p)^2 = 0 := by
    have hk' : 1 + lam * k ≠ 0 := by positivity
    rw [real_shifted_quadratic_moreau_formula k lam p r x hk hlam, EReal.coe_eq_coe_iff]
    constructor
    · intro h
      rw [← h]
      field_simp [hk']
      <;> ring
    · intro h
      field_simp [hk']
      linarith only [h]
  refine ⟨graph a u c ha, graph b v d hb, ?_⟩
  let A := a / (1 + lam * a)
  let B := b / (1 + lam * b)
  have heq : (fun x => (({}^[⟨lam, hlam⟩] (fun t : ℝ => a * (t-u)^2 / 2 + c)) x).toReal -
      (({}^[⟨lam, hlam⟩] (fun t : ℝ => b * (t-v)^2 / 2 + d)) x).toReal) =
      fun x => (A-B) * x ^ 2 / 2 + (B*v-A*u) * x + (A*u^2/2-B*v^2/2+c-d) := by
    funext x
    rw [real_shifted_quadratic_moreau_formula a lam u c x ha hlam,
      real_shifted_quadratic_moreau_formula b lam v d x hb hlam]
    simp only [EReal.toReal_coe, A, B]
    ring
  rw [heq]
  exact ⟨_, real_quadratic_hasKL _ _ _⟩
