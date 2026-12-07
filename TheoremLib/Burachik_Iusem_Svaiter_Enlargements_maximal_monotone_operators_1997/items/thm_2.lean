import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.cor_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.thm_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_7

private theorem ball_subset_interior {n : ℕ}
    {T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ interior T.dom) :
    ∃ R : ℝ, 0 < R ∧ Metric.ball xbar R ⊆ interior T.dom :=
  Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxbar)

private theorem positive_bound_on_closedBall {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : T.IsMaximalMonotone) {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hinside : Metric.closedBall c r ⊆ interior T.dom) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Metric.closedBall c r, ∀ u ∈ T z, ‖u‖ ≤ K := by
  obtain ⟨M, hM⟩ := (maximal_monotone_locally_bounded_external T hT).2
    (Metric.closedBall c r) Metric.isBounded_closedBall (by
      simpa [Metric.isClosed_closedBall.closure_eq] using hinside)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hz u hu
  exact (hM z hz u hu).trans (le_max_left _ _)

private theorem far_power_threshold {n : ℕ} {γ p K δ : ℝ}
    {x xbar y : EuclideanSpace ℝ (Fin n)} (hγ : 0 < γ) (hp : 1 < p)
    (hK : 0 < K) (_hδ : 0 < δ) (hδone : δ ≤ 1)
    (hx : x ∈ Metric.ball xbar δ)
    (hy : 1 + (2 * K / γ) ^ (1 / (p - 1)) ≤ ‖y - xbar‖) :
    2 * K ≤ γ * ‖x - y‖ ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hbase : 0 < 2 * K / γ := by positivity
  have hxnorm : ‖x - xbar‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm_sub] using hx
  have hxy : (2 * K / γ) ^ (1 / (p - 1)) ≤ ‖x - y‖ := by
    have htriangle : ‖y - xbar‖ ≤ ‖x - y‖ + ‖x - xbar‖ := by
      calc
        ‖y - xbar‖ = ‖(y - x) + (x - xbar)‖ := by congr 1 <;> module
        _ ≤ ‖y - x‖ + ‖x - xbar‖ := norm_add_le _ _
        _ = ‖x - y‖ + ‖x - xbar‖ := by rw [norm_sub_rev]
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hxy hp1.le
  have heval : ((2 * K / γ) ^ (1 / (p - 1))) ^ (p - 1) = 2 * K / γ := by
    rw [← Real.rpow_mul hbase.le]
    have hmul : (1 / (p - 1)) * (p - 1) = 1 := by
      field_simp [hp1.ne']
    rw [hmul]
    rw [Real.rpow_one]
  rw [heval] at hpow
  calc
    2 * K = γ * (2 * K / γ) := by field_simp [hγ.ne']
    _ ≤ γ * ‖x - y‖ ^ (p - 1) := mul_le_mul_of_nonneg_left hpow hγ.le

private theorem power_penalty_lower_bound_local {γ p ε : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    (hε : 0 ≤ ε) :
    let q : ℝ := p / (p - 1)
    let A : ℝ := (p * γ) ^ (1 / p)
    let B : ℝ := (ε * q) ^ (1 / q)
    let β : ℝ := A * B
    ∀ t : ℝ, 0 ≤ t → -ε ≤ -β * t + γ * t ^ p := by
  dsimp
  let q : ℝ := p / (p - 1)
  let A : ℝ := (p * γ) ^ (1 / p)
  let B : ℝ := (ε * q) ^ (1 / q)
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hp1 : 0 < p - 1 := by linarith
  have hq0 : 0 < q := by
    dsimp [q]
    positivity
  have hq : 1 < q := by
    dsimp [q]
    apply (lt_div_iff₀ hp1).mpr
    linarith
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
  change -ε ≤ -(A * B) * t + γ * t ^ p
  linarith

/-- Theorem 2: a uniform neighborhood inclusion for the three stated operator classes. -/
theorem uniform_local_enlargement_inclusion {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (hmax : SetValuedOperator.IsMaximalMonotone T) (hxbar : xbar ∈ interior T.dom)
    (hcase : (∃ (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
      (hf : Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | f z.1 ≤ (z.2 : WithTop ℝ)}),
      T = extendedSubdifferential f hf) ∨
      (IsUniformlyMonotone T ∧ T.dom = Set.univ) ∨
      (IsUniformlyMonotone T ∧ IsPointToPointOn T (interior T.dom))) :
    ∃ δ > 0, ∀ x ∈ Metric.ball xbar δ, (⋃ x' ∈ Metric.ball x δ, T x') ⊆
      enlargement T ε hε.le x := by
  obtain ⟨R, hR, hRinside⟩ := ball_subset_interior hxbar
  rcases hcase with hsub | huniform
  · rcases hsub with ⟨f, hconvex, hT⟩
    subst T
    have hhalfR : R / 2 < R := by linarith
    have hclosed_inside : Metric.closedBall xbar (R / 2) ⊆
        interior (extendedSubdifferential f hconvex).dom :=
      (Metric.closedBall_subset_ball hhalfR).trans hRinside
    obtain ⟨K, hKpos, hK⟩ :=
      positive_bound_on_closedBall (extendedSubdifferential f hconvex) hmax hclosed_inside
    let δ : ℝ := min (R / 4) (ε / (4 * K))
    have hδ : 0 < δ := by
      dsimp [δ]
      apply lt_min <;> positivity
    refine ⟨δ, hδ, ?_⟩
    intro x hx u' hu'
    rcases Set.mem_iUnion.mp hu' with ⟨x', hx'⟩
    rcases Set.mem_iUnion.mp hx' with ⟨hx', hu'⟩
    have hδR : δ ≤ R / 4 := min_le_left _ _
    have hδε : δ ≤ ε / (4 * K) := min_le_right _ _
    have hxnorm : ‖x - xbar‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm_sub] using hx
    have hx'norm : ‖x' - x‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm_sub] using hx'
    have hxclosed : x ∈ Metric.closedBall xbar (R / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm_sub]
      linarith
    have hx'closed : x' ∈ Metric.closedBall xbar (R / 2) := by
      rw [Metric.mem_closedBall, dist_eq_norm_sub]
      exact le_of_lt (calc
        ‖x' - xbar‖ = ‖(x' - x) + (x - xbar)‖ := by congr 1 <;> module
        _ ≤ ‖x' - x‖ + ‖x - xbar‖ := norm_add_le _ _
        _ < δ + δ := add_lt_add hx'norm hxnorm
        _ ≤ R / 2 := by linarith)
    obtain ⟨u, hu⟩ := (SetValuedOperator.mem_dom_iff (extendedSubdifferential f hconvex) x).mp
      (interior_subset (hclosed_inside hxclosed))
    have huK : ‖u‖ ≤ K := hK x hxclosed u hu
    have hu'K : ‖u'‖ ≤ K := hK x' hx'closed u' hu'
    have hdistance : 2 * K * ‖x' - x‖ ≤ ε := by
      have hden : 0 < 4 * K := by positivity
      have hquot : 4 * K * ‖x' - x‖ ≤ ε := by
        simpa [mul_comm] using
          (le_div_iff₀ hden).mp (le_trans (le_of_lt hx'norm) hδε)
      nlinarith [norm_nonneg (x' - x)]
    have hueps : u' ∈ extendedEpsilonSubdifferential f hconvex ε hε.le x := by
      obtain ⟨hfx, hu⟩ := hu
      obtain ⟨hfx', hu'⟩ := hu'
      refine ⟨hfx, ?_⟩
      intro y
      have hy' := hu' y
      have hxx' := hu x'
      cases hxval : f x with
      | top => exact (hfx hxval).elim
      | coe fx =>
        cases hx'val : f x' with
        | top => exact (hfx' hx'val).elim
        | coe fx' =>
          cases hyval : f y with
          | top => exact le_top
          | coe fy =>
            rw [hxval, hx'val, ← WithTop.coe_add, WithTop.coe_le_coe] at hxx'
            rw [hx'val, hyval, ← WithTop.coe_add, WithTop.coe_le_coe] at hy'
            rw [← WithTop.coe_add, WithTop.coe_le_coe]
            have hsplit : inner ℝ u' (y - x) =
                inner ℝ u' (y - x') + inner ℝ u' (x' - x) := by
              rw [show y - x = (y - x') + (x' - x) by abel, inner_add_right]
            have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (u - u') (x' - x))
            have hdiff : ‖u - u'‖ ≤ 2 * K := by
              calc
                ‖u - u'‖ ≤ ‖u‖ + ‖u'‖ := norm_sub_le _ _
                _ ≤ K + K := add_le_add huK hu'K
                _ = 2 * K := by ring
            have hscaled := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (x' - x))
            rw [inner_sub_left] at hcs
            rw [hsplit]
            linarith
    exact (epsilonSubdifferential_subset_enlargement f hconvex ε hε.le x) hueps
  · rcases huniform with hfull | hpoint
    · rcases hfull with ⟨huniform, hdom⟩
      rcases huniform with ⟨hmaxU, γ, hγ, p, hp, hpow⟩
      have hunit : Metric.closedBall xbar 1 ⊆ interior T.dom := by simp [hdom]
      obtain ⟨K1, hK1pos, hK1⟩ := positive_bound_on_closedBall T hmaxU hunit
      let a : ℝ := (2 * K1 / γ) ^ (1 / (p - 1))
      let ρ : ℝ := 1 + a
      have ha : 0 < a := by
        dsimp [a]
        exact Real.rpow_pos_of_pos (by positivity) _
      have hρ : 0 < ρ := by dsimp [ρ]; linarith
      have hρball : Metric.closedBall xbar ρ ⊆ interior T.dom := by simp [hdom]
      obtain ⟨Kρ, hKρpos, hKρ⟩ := positive_bound_on_closedBall T hmaxU hρball
      let δ : ℝ := min (1 / 4) (ε / (4 * Kρ))
      have hδ : 0 < δ := by
        dsimp [δ]
        apply lt_min <;> positivity
      have hδone : δ ≤ 1 := by
        dsimp [δ]
        linarith [min_le_left (1 / 4) (ε / (4 * Kρ))]
      have hδε : δ ≤ ε / (4 * Kρ) := min_le_right _ _
      refine ⟨δ, hδ, ?_⟩
      intro x hx u' hu'
      rcases Set.mem_iUnion.mp hu' with ⟨x', hx'⟩
      rcases Set.mem_iUnion.mp hx' with ⟨hx', hu'⟩
      rw [enlargement]
      refine ⟨hε.le, ?_⟩
      intro y v hv
      have hxnorm : ‖x - xbar‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm_sub] using hx
      have hx'norm : ‖x' - x‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm_sub] using hx'
      have hxunit : x ∈ Metric.closedBall xbar 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm_sub]
        linarith [min_le_left (1 / 4) (ε / (4 * Kρ))]
      have hx'unit : x' ∈ Metric.closedBall xbar 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm_sub]
        exact le_of_lt (calc
          ‖x' - xbar‖ = ‖(x' - x) + (x - xbar)‖ := by congr 1 <;> module
          _ ≤ ‖x' - x‖ + ‖x - xbar‖ := norm_add_le _ _
          _ < δ + δ := add_lt_add hx'norm hxnorm
          _ ≤ 1 := by linarith [min_le_left (1 / 4) (ε / (4 * Kρ))])
      obtain ⟨u, hu⟩ := (SetValuedOperator.mem_dom_iff T x).mp (by simp [hdom])
      have huK : ‖u‖ ≤ K1 := hK1 x hxunit u hu
      have hu'K : ‖u'‖ ≤ K1 := hK1 x' hx'unit u' hu'
      by_cases hyfar : ρ ≤ ‖y - xbar‖
      · have hthreshold : 2 * K1 ≤ γ * ‖x - y‖ ^ (p - 1) := by
          simpa [a, ρ] using far_power_threshold hγ hp hK1pos hδ hδone hx hyfar
        have hmono := hpow (by simp [hdom]) (by simp [hdom]) hu hv
        have hdiff : ‖u' - u‖ ≤ 2 * K1 := by
          calc
            ‖u' - u‖ ≤ ‖u'‖ + ‖u‖ := norm_sub_le _ _
            _ ≤ K1 + K1 := add_le_add hu'K huK
            _ = 2 * K1 := by ring
        have hcs : -2 * K1 * ‖x - y‖ ≤ inner ℝ (u' - u) (x - y) := by
          have hraw := neg_le_of_abs_le (abs_real_inner_le_norm (u' - u) (x - y))
          nlinarith [norm_nonneg (x - y)]
        have hpow_split : ‖x - y‖ ^ p = ‖x - y‖ ^ (p - 1) * ‖x - y‖ := by
          by_cases hzero : ‖x - y‖ = 0
          · rw [hzero]
            have hp0 : p ≠ 0 := by linarith
            have hp10 : p - 1 ≠ 0 := by linarith
            simp [Real.zero_rpow hp0, Real.zero_rpow hp10]
          · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
            rw [show p = (p - 1) + 1 by ring, Real.rpow_add hpos]
            simp
        have hnonneg : 0 ≤ γ * ‖x - y‖ ^ p - 2 * K1 * ‖x - y‖ := by
          rw [hpow_split]
          nlinarith [norm_nonneg (x - y)]
        have hsplit : inner ℝ (u' - v) (x - y) =
            inner ℝ (u' - u) (x - y) + inner ℝ (u - v) (x - y) := by
          rw [show u' - v = (u' - u) + (u - v) by module, inner_add_left]
        rw [hsplit]
        linarith
      · have hyρ : ‖y - xbar‖ ≤ ρ := le_of_lt (lt_of_not_ge hyfar)
        have hyball : y ∈ Metric.closedBall xbar ρ := by
          simpa [Metric.mem_closedBall, dist_eq_norm_sub] using hyρ
        have hx'ball : x' ∈ Metric.closedBall xbar ρ := by
          rw [Metric.mem_closedBall, dist_eq_norm_sub]
          have : ‖x' - xbar‖ ≤ 1 := hx'unit
          dsimp [ρ]
          linarith
        have hu'ρ : ‖u'‖ ≤ Kρ := hKρ x' hx'ball u' hu'
        have hvρ : ‖v‖ ≤ Kρ := hKρ y hyball v hv
        have hdiff : ‖u' - v‖ ≤ 2 * Kρ := by
          calc
            ‖u' - v‖ ≤ ‖u'‖ + ‖v‖ := norm_sub_le _ _
            _ ≤ Kρ + Kρ := add_le_add hu'ρ hvρ
            _ = 2 * Kρ := by ring
        have hsmall : 2 * Kρ * ‖x - x'‖ ≤ ε := by
          have hden : 0 < 4 * Kρ := by positivity
          have hq : 4 * Kρ * ‖x - x'‖ ≤ ε := by
            simpa [mul_comm, norm_sub_rev] using
              (le_div_iff₀ hden).mp (le_trans (le_of_lt hx'norm) hδε)
          nlinarith [norm_nonneg (x - x')]
        have hcs : -2 * Kρ * ‖x - x'‖ ≤ inner ℝ (u' - v) (x - x') := by
          have hraw := neg_le_of_abs_le (abs_real_inner_le_norm (u' - v) (x - x'))
          nlinarith [norm_nonneg (x - x')]
        have hmono := hmaxU.1 u' hu' v hv
        have hsplit : inner ℝ (u' - v) (x - y) =
            inner ℝ (u' - v) (x - x') + inner ℝ (u' - v) (x' - y) := by
          rw [show x - y = (x - x') + (x' - y) by module, inner_add_right]
        rw [hsplit]
        linarith
    · rcases hpoint with ⟨huniform, hsingle⟩
      rcases huniform with ⟨hmaxU, γ, hγ, p, hp, hpow⟩
      let q : ℝ := p / (p - 1)
      let A : ℝ := (p * γ) ^ (1 / p)
      let B : ℝ := (ε * q) ^ (1 / q)
      let β : ℝ := A * B
      have hq : 0 < q := by
        dsimp [q]
        apply div_pos <;> linarith
      have hA : 0 < A := by
        dsimp [A]
        exact Real.rpow_pos_of_pos (by positivity) _
      have hB : 0 < B := by
        dsimp [B]
        exact Real.rpow_pos_of_pos (mul_pos hε hq) _
      have hβ : 0 < β := mul_pos hA hB
      obtain ⟨δ0, hδ0, hlocal⟩ :=
        point_to_point_maximal_monotone_continuous T hmaxU hsingle xbar hxbar
          (β / 4) (by linarith)
      obtain ⟨ubar, hubar⟩ := (hsingle xbar hxbar).1
      have hδ : 0 < min (R / 3) (δ0 / 3) := by
        apply lt_min <;> linarith
      refine ⟨min (R / 3) (δ0 / 3), hδ, ?_⟩
      intro x hx u hu
      rcases Set.mem_iUnion.mp hu with ⟨x', hx'⟩
      rcases Set.mem_iUnion.mp hx' with ⟨hx', hu'⟩
      rw [enlargement]
      refine ⟨hε.le, ?_⟩
      intro y v hv
      have hδR : min (R / 3) (δ0 / 3) ≤ R / 3 := min_le_left _ _
      have hδ0 : min (R / 3) (δ0 / 3) ≤ δ0 / 3 := min_le_right _ _
      have hxR : x ∈ Metric.ball xbar R := by
        rw [Metric.mem_ball, dist_eq_norm_sub] at hx ⊢
        exact lt_of_lt_of_le hx (by linarith)
      have hxint : x ∈ interior T.dom := hRinside hxR
      obtain ⟨ux, hux⟩ := (SetValuedOperator.mem_dom_iff T x).mp (interior_subset hxint)
      have hxδ0 : x ∈ Metric.ball xbar δ0 := by
        rw [Metric.mem_ball, dist_eq_norm_sub] at hx ⊢
        exact lt_of_lt_of_le hx (by linarith)
      have hx'δ0 : x' ∈ Metric.ball xbar δ0 := by
        rw [Metric.mem_ball, dist_eq_norm_sub] at hx hx' ⊢
        calc
          ‖x' - xbar‖ = ‖(x' - x) + (x - xbar)‖ := by congr 1 <;> module
          _ ≤ ‖x' - x‖ + ‖x - xbar‖ := norm_add_le _ _
          _ < min (R / 3) (δ0 / 3) + min (R / 3) (δ0 / 3) := add_lt_add hx' hx
          _ ≤ δ0 := by linarith
      have huxbar := hlocal x hxδ0 ubar hubar ux hux
      have hu'bar := hlocal x' hx'δ0 ubar hubar u hu'
      have hdiff : ‖u - ux‖ ≤ β := by
        calc
          ‖u - ux‖ = ‖(u - ubar) + (ubar - ux)‖ := by congr 1 <;> module
          _ ≤ ‖u - ubar‖ + ‖ubar - ux‖ := norm_add_le _ _
          _ ≤ β / 4 + β / 4 := add_le_add hu'bar.le (by
            rw [norm_sub_rev]
            exact huxbar.le)
          _ ≤ β := by linarith
      have hcs : -‖u - ux‖ * ‖x - y‖ ≤ inner ℝ (u - ux) (x - y) :=
        by simpa [neg_mul] using
          (neg_le_of_abs_le (abs_real_inner_le_norm (u - ux) (x - y)))
      have hsplit : inner ℝ (u - v) (x - y) =
          inner ℝ (u - ux) (x - y) + inner ℝ (ux - v) (x - y) := by
        rw [show u - v = (u - ux) + (ux - v) by module, inner_add_left]
      have hscaled : -β * ‖x - y‖ ≤ -‖u - ux‖ * ‖x - y‖ := by
        nlinarith [norm_nonneg (x - y)]
      have hmono := hpow (interior_subset hxint) ((SetValuedOperator.mem_dom_iff T y).mpr ⟨v, hv⟩)
        hux hv
      have hpenalty : -ε ≤ -β * ‖x - y‖ + γ * ‖x - y‖ ^ p := by
        simpa [q, A, B, β] using
          (power_penalty_lower_bound_local hγ hp hε.le ‖x - y‖ (norm_nonneg _))
      rw [hsplit]
      linarith
