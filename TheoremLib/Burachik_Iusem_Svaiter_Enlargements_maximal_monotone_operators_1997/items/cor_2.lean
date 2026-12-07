import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.thm_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.thm_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3

private theorem explicit_power_penalty_lower_bound {γ p ε : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    (hε : 0 < ε) :
    ∀ t : ℝ, 0 ≤ t →
      -ε ≤ -(p * γ * (ε / (γ * (p - 1))) ^ (1 - 1 / p)) * t + γ * t ^ p := by
  let q : ℝ := p / (p - 1)
  let A : ℝ := (p * γ) ^ (1 / p)
  let B : ℝ := (ε * q) ^ (1 / q)
  let s : ℝ := ε / (γ * (p - 1))
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by
    dsimp [q]
    positivity
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hp
    · dsimp [q]
      field_simp [hp0.ne', hp1.ne']
      ring
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hB0 : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hAp : A ^ p = p * γ := by
    dsimp [A]
    rw [← Real.rpow_mul (by positivity)]
    field_simp [hp0.ne']
    rw [Real.rpow_one]
  have hBq : B ^ q = ε * q := by
    dsimp [B]
    rw [← Real.rpow_mul (by positivity)]
    field_simp [hq0.ne']
    rw [Real.rpow_one]
  have hb : 1 / q = 1 - 1 / p := by
    dsimp [q]
    field_simp [hp0.ne', hp1.ne']
  have hs : 0 < s := by
    dsimp [s]
    positivity
  have hpγ : 0 < p * γ := mul_pos hp0 hγ
  have hεq : ε * q = (p * γ) * s := by
    dsimp [q, s]
    field_simp [hp1.ne', hγ.ne']
  have hAB : A * B = p * γ * s ^ (1 - 1 / p) := by
    rw [show B = ((p * γ) * s) ^ (1 / q) by rw [← hεq]]
    dsimp [A]
    rw [Real.mul_rpow hpγ.le hs.le, hb]
    have hab : 1 / p + (1 - 1 / p) = 1 := by ring
    calc
      (p * γ) ^ (1 / p) * ((p * γ) ^ (1 - 1 / p) * s ^ (1 - 1 / p)) =
          ((p * γ) ^ (1 / p) * (p * γ) ^ (1 - 1 / p)) * s ^ (1 - 1 / p) := by ring
      _ = (p * γ) ^ (1 / p + (1 - 1 / p)) * s ^ (1 - 1 / p) := by
        rw [← Real.rpow_add hpγ]
      _ = p * γ * s ^ (1 - 1 / p) := by rw [hab, Real.rpow_one]
  intro t ht
  have hyoung := Real.young_inequality_of_nonneg (mul_nonneg hA0 ht) hB0 hpq
  have hmul : (A * t) ^ p = A ^ p * t ^ p := Real.mul_rpow hA0 ht
  have hmain : A * B * t ≤ γ * t ^ p + ε := by
    calc
      A * B * t = (A * t) * B := by ring
      _ ≤ (A * t) ^ p / p + B ^ q / q := hyoung
      _ = γ * t ^ p + ε := by
        rw [hmul, hAp, hBq]
        field_simp [hp0.ne', hq0.ne']
  rw [← hAB]
  linarith

/-- Corollary 3: the Lipschitz version of Theorem 2 with its explicit radius. -/
theorem lipschitz_uniform_enlargement_radius {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (γ p L ε δ : ℝ) (hγ : 0 < γ) (hp : 1 < p) (hL : 0 < L) (hε : 0 < ε)
    (_hmax : SetValuedOperator.IsMaximalMonotone T) (hdom : T.dom = Set.univ)
    (_hpoint : IsPointToPointOn T (interior T.dom))
    (huniform : ∀ ⦃x y u v⦄, x ∈ T.dom → y ∈ T.dom → u ∈ T x → v ∈ T y →
      γ * ‖x - y‖ ^ p ≤ inner ℝ (u - v) (x - y))
    (hlip : ∀ ⦃x y u v⦄, u ∈ T x → v ∈ T y → ‖u - v‖ ≤ L * ‖x - y‖)
    (hδ : δ = p * γ / L * (ε / (γ * (p - 1))) ^ (1 - 1 / p)) :
    ∀ x, (⋃ x' ∈ Metric.ball x δ, T x') ⊆ enlargement T ε hε.le x := by
  intro x u hu
  rcases Set.mem_iUnion.mp hu with ⟨x', hu⟩
  rcases Set.mem_iUnion.mp hu with ⟨hx', huT⟩
  have hx' : ‖x' - x‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm_sub, norm_sub_rev] using hx'
  have hxdom : x ∈ T.dom := by rw [hdom]; simp
  obtain ⟨ux, hux⟩ := (SetValuedOperator.mem_dom_iff T x).mp hxdom
  have hdiffL : ‖u - ux‖ ≤ L * δ := by
    calc
      ‖u - ux‖ ≤ L * ‖x' - x‖ := hlip huT hux
      _ ≤ L * δ := mul_le_mul_of_nonneg_left hx'.le hL.le
  have hLδ : L * δ = p * γ * (ε / (γ * (p - 1))) ^ (1 - 1 / p) := by
    rw [hδ]
    field_simp [hL.ne']
  have hdiff : ‖u - ux‖ ≤ p * γ * (ε / (γ * (p - 1))) ^ (1 - 1 / p) := by
    rwa [hLδ] at hdiffL
  rw [enlargement]
  refine ⟨hε.le, ?_⟩
  intro y v hv
  have hydom : y ∈ T.dom := (SetValuedOperator.mem_dom_iff T y).mpr ⟨v, hv⟩
  have hmono : γ * ‖x - y‖ ^ p ≤ inner ℝ (ux - v) (x - y) :=
    huniform hxdom hydom hux hv
  have hcs : -‖u - ux‖ * ‖x - y‖ ≤ inner ℝ (u - ux) (x - y) := by
    simpa [neg_mul] using
      (neg_le_of_abs_le (abs_real_inner_le_norm (u - ux) (x - y)))
  have hscaled :
      -(p * γ * (ε / (γ * (p - 1))) ^ (1 - 1 / p)) * ‖x - y‖ ≤
        -‖u - ux‖ * ‖x - y‖ := by
    nlinarith [norm_nonneg (x - y)]
  have hsplit : inner ℝ (u - v) (x - y) =
      inner ℝ (u - ux) (x - y) + inner ℝ (ux - v) (x - y) := by
    rw [show u - v = (u - ux) + (ux - v) by module, inner_add_left]
  have hpenalty :
      -ε ≤ -(p * γ * (ε / (γ * (p - 1))) ^ (1 - 1 / p)) * ‖x - y‖ +
        γ * ‖x - y‖ ^ p :=
    explicit_power_penalty_lower_bound hγ hp hε _ (norm_nonneg _)
  rw [hsplit]
  linarith
