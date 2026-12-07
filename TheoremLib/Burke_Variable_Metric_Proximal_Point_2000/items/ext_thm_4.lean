import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_5
namespace BurkeVariableMetric

open Filter

/-- An interior point of an extended-real domain contains a norm ball on which
the function has no `+∞` values. -/
theorem exists_norm_ball_lt_top_of_mem_interior_domain
    {X : Type*} [NormedAddCommGroup X] (g : X → EReal)
    (h0 : (0 : X) ∈ interior (ERealFunction.dom g)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, ‖x‖ < r → g x < ⊤ := by
  have hnhds : ERealFunction.dom g ∈ nhds (0 : X) :=
    mem_interior_iff_mem_nhds.mp h0
  rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hrpos, hrball⟩
  refine ⟨r, hrpos, ?_⟩
  intro x hx
  apply (ERealFunction.mem_dom_iff g x).mp
  apply hrball
  rw [Metric.mem_ball, dist_zero_right]
  exact hx

/-- The part of Rockafellar's inf-compactness argument that is independent of
the public statement: real lower levels are the only levels asserted in the
source theorem. -/
private theorem bounded_real_sublevel_of_zero_in_interior_conjugate_domain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal)
    (fConj : (E →L[ℝ] ℝ) → EReal)
    (hconj : ∀ y, fConj y = sSup {b | ∃ x, b = ((y x : ℝ) : EReal) - f x})
    (hzero : (0 : E →L[ℝ] ℝ) ∈ interior (ERealFunction.dom fConj))
    (a : ℝ) : Bornology.IsBounded {z : E | f z ≤ (a : EReal)} := by
  rcases exists_norm_ball_lt_top_of_mem_interior_domain fConj hzero with
    ⟨r, hrpos, hr⟩
  have hfenchel : ∀ (y : E →L[ℝ] ℝ) (x : E),
      ((y x : ℝ) : EReal) - f x ≤ fConj y := by
    intro y x
    rw [hconj]
    exact le_sSup ⟨x, rfl⟩
  by_cases hlevel : ({z : E | f z ≤ (a : EReal)} : Set E).Nonempty
  · rcases hlevel with ⟨x0, hx0⟩
    have hx0_lt_top : f x0 < ⊤ :=
      lt_of_le_of_lt hx0 (EReal.coe_lt_top a)
    have hzero_finite : fConj (0 : E →L[ℝ] ℝ) < ⊤ := by
      apply hr (0 : E →L[ℝ] ℝ)
      simpa using hrpos
    have hfenchel_zero := hfenchel (0 : E →L[ℝ] ℝ) x0
    have hx0_ne_bot : f x0 ≠ ⊥ := by
      intro hx0_bot
      rw [hx0_bot] at hfenchel_zero
      simp at hfenchel_zero
      exact (ne_of_lt hzero_finite) hfenchel_zero
    have hconj_ne_bot : ∀ y : E →L[ℝ] ℝ, ‖y‖ < r → fConj y ≠ ⊥ := by
      intro y hy hybot
      have hyfenchel := hfenchel y x0
      rw [hybot] at hyfenchel
      rw [← EReal.coe_toReal (ne_of_lt hx0_lt_top) hx0_ne_bot] at hyfenchel
      rw [← EReal.coe_sub] at hyfenchel
      exact (EReal.coe_ne_bot _) (bot_unique hyfenchel)
    classical
    let b := Module.finBasis ℝ E
    let c : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
      fun i => (b.coord i).toContinuousLinearMap
    let δ : Fin (Module.finrank ℝ E) → ℝ :=
      fun i => r / (2 * (‖c i‖ + 1))
    let g : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i => δ i • c i
    have hδpos : ∀ i, 0 < δ i := by
      intro i
      dsimp [δ]
      apply div_pos hrpos
      positivity
    have hgball : ∀ i, ‖g i‖ < r := by
      intro i
      rw [show g i = δ i • c i from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (hδpos i)]
      rw [show δ i = r / (2 * (‖c i‖ + 1)) from rfl]
      have hden : 0 < 2 * (‖c i‖ + 1) := by positivity
      have hsmall : ‖c i‖ < 2 * (‖c i‖ + 1) := by
        nlinarith [norm_nonneg (c i)]
      calc
        r / (2 * (‖c i‖ + 1)) * ‖c i‖
            < r / (2 * (‖c i‖ + 1)) * (2 * (‖c i‖ + 1)) :=
          mul_lt_mul_of_pos_left hsmall (div_pos hrpos hden)
        _ = r := by field_simp
    have hngball : ∀ i, ‖-g i‖ < r := by
      intro i
      simpa using hgball i
    let M : ℝ := ∑ i, (|(fConj (g i)).toReal| + |(fConj (-g i)).toReal|)
    have hMpos : ∀ i, fConj (g i) ≤ (M : EReal) := by
      intro i
      have htop : fConj (g i) ≠ ⊤ := ne_of_lt (hr _ (hgball i))
      have hbot : fConj (g i) ≠ ⊥ := hconj_ne_bot _ (hgball i)
      rw [← EReal.coe_toReal htop hbot]
      apply EReal.coe_le_coe_iff.mpr
      calc
        (fConj (g i)).toReal ≤ |(fConj (g i)).toReal| := le_abs_self _
        _ ≤ |(fConj (g i)).toReal| + |(fConj (-g i)).toReal| :=
          le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ M := by
          dsimp [M]
          exact Finset.single_le_sum
            (fun j _ => add_nonneg (abs_nonneg (fConj (g j)).toReal)
              (abs_nonneg (fConj (-g j)).toReal))
            (Finset.mem_univ i)
    have hMneg : ∀ i, fConj (-g i) ≤ (M : EReal) := by
      intro i
      have htop : fConj (-g i) ≠ ⊤ := ne_of_lt (hr _ (hngball i))
      have hbot : fConj (-g i) ≠ ⊥ := hconj_ne_bot _ (hngball i)
      rw [← EReal.coe_toReal htop hbot]
      apply EReal.coe_le_coe_iff.mpr
      calc
        (fConj (-g i)).toReal ≤ |(fConj (-g i)).toReal| := le_abs_self _
        _ ≤ |(fConj (g i)).toReal| + |(fConj (-g i)).toReal| := by linarith [abs_nonneg (fConj (g i)).toReal]
        _ ≤ M := by
          dsimp [M]
          exact Finset.single_le_sum
            (fun j _ => add_nonneg (abs_nonneg (fConj (g j)).toReal)
              (abs_nonneg (fConj (-g j)).toReal))
            (Finset.mem_univ i)
    apply isBounded_iff_forall_norm_le.mpr
    let R : ℝ := max 0 (M + a)
    let B : ℝ := ∑ i, (R / δ i) * ‖b i‖
    refine ⟨B, ?_⟩
    intro x hx
    have hx_top : f x ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hx (EReal.coe_lt_top a))
    have hx_bot : f x ≠ ⊥ := by
      intro hbot
      have hz := hfenchel (0 : E →L[ℝ] ℝ) x
      rw [hbot] at hz
      simp at hz
      exact (ne_of_lt hzero_finite) hz
    have hxreal : (f x).toReal ≤ a := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_toReal hx_top hx_bot]
      exact hx
    have hfx : f x = ((f x).toReal : EReal) :=
      (EReal.coe_toReal hx_top hx_bot).symm
    have habs_g : ∀ i, |g i x| ≤ R := by
      intro i
      have hp : g i x - (f x).toReal ≤ M := by
        have h := le_trans (hfenchel (g i) x) (hMpos i)
        rw [hfx, ← EReal.coe_sub] at h
        exact EReal.coe_le_coe_iff.mp h
      have hn : -g i x - (f x).toReal ≤ M := by
        have h := le_trans (hfenchel (-g i) x) (hMneg i)
        rw [hfx, ← EReal.coe_sub] at h
        exact EReal.coe_le_coe_iff.mp (by simpa using h)
      apply abs_le.mpr
      constructor <;> dsimp [R] <;> linarith [le_max_left 0 (M + a), le_max_right 0 (M + a)]
    have hcoord : ∀ i, |b.repr x i| ≤ R / δ i := by
      intro i
      apply (le_div_iff₀ (hδpos i)).mpr
      have hgeval : g i x = δ i * b.repr x i := by
        simp [g, c]
      have hab := habs_g i
      rw [hgeval] at hab
      simpa [abs_mul, abs_of_pos (hδpos i), mul_comm] using hab
    calc
      ‖x‖ = ‖∑ i, (b.repr x i) • b i‖ := by rw [b.sum_repr x]
      _ ≤ ∑ i, ‖(b.repr x i) • b i‖ := by
        simpa using norm_sum_le Finset.univ (fun i => (b.repr x i) • b i)
      _ = ∑ i, |b.repr x i| * ‖b i‖ := by simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, (R / δ i) * ‖b i‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
      _ = B := rfl
  · have hempty : {z : E | f z ≤ (a : EReal)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hlevel
    rw [hempty]
    exact Bornology.isBounded_empty

/-- Inf-compactness follows when the conjugate domain contains the origin internally. -/
theorem inf_compact_of_zero_in_interior_conjugate_domain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal)
    (_hproper : ERealFunction.IsProper f)
    (fConj : (E →L[ℝ] ℝ) → EReal)
    (hconj : ∀ y, fConj y = sSup {a | ∃ x, a = ((y x : ℝ) : EReal) - f x})
    (hzero : (0 : E →L[ℝ] ℝ) ∈ interior (ERealFunction.dom fConj)) :
    ∀ a : ℝ, Bornology.IsBounded {z | f z ≤ (a : EReal)} := by
  intro a
  exact bounded_real_sublevel_of_zero_in_interior_conjugate_domain f fConj hconj hzero a
end BurkeVariableMetric
