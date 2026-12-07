import Mathlib
import Foundation.SetValued.MaximalMonotone
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_8

open scoped Topology

private theorem power_penalty_lower_bound {γ p ε : ℝ} (hγ : 0 < γ) (hp : 1 < p)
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
  have hmul : (A * t) ^ p = A ^ p * t ^ p :=
    Real.mul_rpow hA0 ht
  have hmain : A * B * t ≤ γ * t ^ p + ε := by
    calc
      A * B * t = (A * t) * B := by ring
      _ ≤ (A * t) ^ p / p + B ^ q / q := hyoung
      _ = γ * t ^ p + ε := by
        rw [hmul, hAp, hBq]
        field_simp [hp0.ne', hq0.ne']
  change -ε ≤ -(A * B) * t + γ * t ^ p
  linarith

private theorem inverse_holder_local_image {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (xbar : EuclideanSpace ℝ (Fin n)) (hrange : T.inverse.dom = Set.univ)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hholder : ∀ r s a b, a ∈ T.inverse r → b ∈ T.inverse s →
      ‖a - b‖ ≤ c * ‖r - s‖ ^ α) :
    ∀ δ > 0, ∃ σ > 0, ∀ u, (∃ ubar ∈ T xbar, ‖u - ubar‖ ≤ σ) →
      ∃ x ∈ Metric.ball xbar δ, u ∈ T x := by
  intro δ hδ
  let σ : ℝ := (δ / (2 * c)) ^ (1 / α)
  have hbase : 0 < δ / (2 * c) := by positivity
  have hσ : 0 < σ := by
    dsimp [σ]
    exact Real.rpow_pos_of_pos hbase _
  have hσpow : σ ^ α = δ / (2 * c) := by
    dsimp [σ]
    rw [← Real.rpow_mul hbase.le]
    field_simp [hα.ne']
    rw [Real.rpow_one]
    field_simp [hc.ne']
  refine ⟨σ, hσ, ?_⟩
  intro u hu
  rcases hu with ⟨ubar, hubar, hubound⟩
  have hu_dom : u ∈ T.inverse.dom := by rw [hrange]; simp
  rcases hu_dom with ⟨x, hux⟩
  have hux' : u ∈ T x := by
    rwa [SetValuedOperator.mem_inverse_iff] at hux
  have hubar' : xbar ∈ T.inverse ubar := by
    rwa [SetValuedOperator.mem_inverse_iff]
  have hdist := hholder u ubar x xbar hux hubar'
  have hpow : ‖u - ubar‖ ^ α ≤ σ ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hubound hα.le
  have hsmall : c * ‖u - ubar‖ ^ α < δ := by
    calc
      c * ‖u - ubar‖ ^ α ≤ c * σ ^ α :=
        mul_le_mul_of_nonneg_left hpow hc.le
      _ = δ / 2 := by
        rw [hσpow]
        field_simp [hc.ne']
      _ < δ := by linarith
  refine ⟨x, ?_, hux'⟩
  rw [Metric.mem_ball, dist_eq_norm_sub]
  exact lt_of_le_of_lt hdist hsmall

private theorem fiber_closed_convex_of_maximal {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hmax : T.IsMaximalMonotone) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (T x) ∧ Convex ℝ (T x) := by
  constructor
  · have hgraph := (maximal_monotone_closed_graph_external T hmax).1
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) => (x, u)) :=
      continuous_const.prodMk continuous_id
    simpa [SetValuedOperator.graph] using hgraph.preimage hcont
  · intro a ha b hb r s hr hs hrs
    apply mem_of_monotonically_related_to_graph hmax
    intro y v hv
    have ha' := hmax.1 a ha v hv
    have hb' := hmax.1 b hb v hv
    rw [show r • a + s • b - v = r • (a - v) + s • (b - v) by
      calc
        r • a + s • b - v = r • a + s • b - (r + s) • v := by rw [hrs]; simp
        _ = r • (a - v) + s • (b - v) := by module]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    exact add_nonneg (mul_nonneg hr ha') (mul_nonneg hs hb')

/-- Theorem 1: local mutual containment between values and epsilon-enlargements. -/
theorem uniformly_monotone_local_enlargement_equivalence {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : IsUniformlyMonotone T) (xbar : EuclideanSpace ℝ (Fin n)) (hxbar : xbar ∈ interior T.dom) :
    (∀ ε (hε : 0 < ε), ∃ δ > 0, ∀ x ∈ Metric.ball xbar δ,
      T x ⊆ enlargement T ε hε.le xbar) ∧
    (∀ δ > 0, ∃ ε, ∃ hε : 0 < ε,
      enlargement T ε hε.le xbar ⊆ ⋃ x ∈ Metric.ball xbar δ, T x) := by
  rcases hT with ⟨hmax, γ, hγ, p, hp, hpow⟩
  constructor
  · intro ε hε
    let q : ℝ := p / (p - 1)
    let A : ℝ := (p * γ) ^ (1 / p)
    let B : ℝ := (ε * q) ^ (1 / q)
    let β : ℝ := A * B
    have hp1 : 0 < p - 1 := by linarith
    have hq0 : 0 < q := by
      dsimp [q]
      positivity
    have hA : 0 < A := by
      dsimp [A]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hB : 0 < B := by
      dsimp [B]
      exact Real.rpow_pos_of_pos (by positivity) _
    have hβ : 0 < β := mul_pos hA hB
    obtain ⟨δ, hδ, hlocal⟩ :=
      maximal_monotone_local_value_approximation T hmax xbar hxbar β hβ
    refine ⟨δ, hδ, ?_⟩
    intro x hx u hu
    obtain ⟨ubar, hubar, hubound⟩ := hlocal x hx u hu
    rw [enlargement]
    refine ⟨hε.le, ?_⟩
    intro y v hv
    have hy_dom : y ∈ T.dom := ⟨v, hv⟩
    have hxbar_dom : xbar ∈ T.dom := interior_subset hxbar
    have hmono := hpow hxbar_dom hy_dom hubar hv
    have hcs : -‖u - ubar‖ * ‖xbar - y‖ ≤ inner ℝ (u - ubar) (xbar - y) :=
      by simpa [neg_mul] using (neg_le_of_abs_le (abs_real_inner_le_norm (u - ubar) (xbar - y)))
    have hsplit : inner ℝ (u - v) (xbar - y) =
        inner ℝ (u - ubar) (xbar - y) + inner ℝ (ubar - v) (xbar - y) := by
      rw [show u - v = (u - ubar) + (ubar - v) by module, inner_add_left]
    have hscaled : -β * ‖xbar - y‖ ≤ -‖u - ubar‖ * ‖xbar - y‖ := by
      have hn : 0 ≤ ‖xbar - y‖ := norm_nonneg _
      nlinarith
    have hpenalty : -ε ≤ -β * ‖xbar - y‖ + γ * ‖xbar - y‖ ^ p := by
      simpa [q, A, B, β] using
        (power_penalty_lower_bound hγ hp hε.le ‖xbar - y‖ (norm_nonneg _))
    rw [hsplit]
    linarith
  · intro δ hδ
    rcases uniformly_monotone_inverse_properties_external T
      ⟨hmax, γ, hγ, p, hp, hpow⟩ with ⟨hrange, -, c, α, hc, hα, hholder⟩
    obtain ⟨σ, hσ, himage⟩ :=
      inverse_holder_local_image T xbar hrange hc hα hholder δ hδ
    obtain ⟨η₀, hη₀, hlocal₀⟩ :=
      maximal_monotone_local_value_approximation T hmax xbar hxbar (σ / 2) (by linarith)
    have hdom_nhds : T.dom ∈ 𝓝 xbar := mem_interior_iff_mem_nhds.mp hxbar
    obtain ⟨ρ, hρ, hρdom⟩ := Metric.mem_nhds_iff.mp hdom_nhds
    let η : ℝ := min η₀ ρ
    have hη : 0 < η := lt_min hη₀ hρ
    have hηlocal : η ≤ η₀ := min_le_left _ _
    have hηdom : η ≤ ρ := min_le_right _ _
    have hlocal : ∀ x ∈ Metric.ball xbar η, ∀ u ∈ T x,
        ∃ uhat ∈ T xbar, ‖u - uhat‖ ≤ σ / 2 := by
      intro x hx u hu
      exact hlocal₀ x (by
        rw [Metric.mem_ball] at hx ⊢
        exact lt_of_lt_of_le hx hηlocal) u hu
    let ε : ℝ := η * σ / 4
    have hε : 0 < ε := by
      dsimp [ε]
      positivity
    refine ⟨ε, hε, ?_⟩
    intro u hu
    rw [enlargement] at hu
    have hxdom : xbar ∈ T.dom := interior_subset hxbar
    have hnonempty : (T xbar).Nonempty := hxdom
    obtain ⟨hclosed, hconvex⟩ := fiber_closed_convex_of_maximal T hmax xbar
    let hcheb := isChebyshev_of_nonempty_isClosed_convex hnonempty hclosed hconvex
    let ubar := projectionPoint (T xbar) hcheb u
    have hubar : ubar ∈ T xbar := projectionPoint_mem (T xbar) hcheb u
    have hεsmall : ε ≤ η * σ / 2 := by
      dsimp [ε]
      nlinarith [mul_pos hη hσ]
    have hproj : ∀ q ∈ T xbar,
        inner ℝ (u - ubar) (q - ubar) ≤ 0 := by
      intro q hq
      have hbest : IsBestApproximation u (T xbar) ubar :=
        projectionPoint_isBestApproximation (T xbar) hcheb u
      have hnormal : ∀ q ∈ T xbar,
          inner ℝ (q - ubar) (u - ubar) ≤ 0 :=
        ((isBestApproximation_iff_mem_and_inner_sub_right_nonpos hconvex).mp hbest).2
      have hqnormal := hnormal q hq
      simpa only [real_inner_comm] using hqnormal
    by_cases huu : u = ubar
    · rcases himage u ⟨ubar, hubar, by simp [huu, hσ.le]⟩ with ⟨x, hx, hux⟩
      exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, hux⟩⟩
    · let d : ℝ := ‖u - ubar‖
      have hd : 0 < d := by
        dsimp [d]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr huu)
      let y := xbar + ((η / 2) / d) • (u - ubar)
      have hyvec : xbar - y = -((η / 2) / d) • (u - ubar) := by
        dsimp [y]
        module
      have hy : y ∈ Metric.ball xbar η := by
        rw [Metric.mem_ball, dist_eq_norm_sub, norm_sub_rev]
        have hnorm : ‖xbar - y‖ = η / 2 := by
          rw [hyvec, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (div_pos (half_pos hη) hd)]
          change (η / 2 / d) * d = η / 2
          field_simp [hd.ne']
        rw [hnorm]
        linarith
      have hydom : y ∈ T.dom := by
        apply hρdom
        rw [Metric.mem_ball] at hy ⊢
        exact lt_of_lt_of_le hy hηdom
      rcases hydom with ⟨v, hv⟩
      obtain ⟨uhat, huhat, hvhat⟩ := hlocal y hy v hv
      have henl : -ε ≤ inner ℝ (u - v) (xbar - y) := hu.2 y v hv
      have huvec : u - v = (u - ubar) + (ubar - uhat) + (uhat - v) := by
        module
      have hself : inner ℝ (u - ubar) (u - ubar) = d ^ 2 := by
        dsimp [d]
        exact real_inner_self_eq_norm_sq _
      have hradial : -ε ≤ -(η / 2) * d
          + ((η / 2) / d) * inner ℝ (ubar - uhat) (ubar - u)
          + inner ℝ (uhat - v) (xbar - y) := by
        rw [huvec, hyvec, inner_add_left, inner_add_left,
          inner_smul_right, inner_smul_right, inner_smul_right] at henl
        rw [hself] at henl
        have hsecond : inner ℝ (ubar - uhat) (ubar - u) =
            -inner ℝ (ubar - uhat) (u - ubar) := by
          rw [show ubar - u = -(u - ubar) by module, inner_neg_right]
        have hthird : inner ℝ (uhat - v) (xbar - y) =
            -(η / 2 / d) * inner ℝ (uhat - v) (u - ubar) := by
          rw [hyvec, inner_smul_right]
        calc
          -ε ≤ -(η / 2 / d) * d ^ 2
              + -(η / 2 / d) * inner ℝ (ubar - uhat) (u - ubar)
              + -(η / 2 / d) * inner ℝ (uhat - v) (u - ubar) := henl
          _ = -(η / 2) * d + ((η / 2) / d) * inner ℝ (ubar - uhat) (ubar - u)
              + inner ℝ (uhat - v) (xbar - y) := by
                rw [hsecond, hthird]
                field_simp [hd.ne']
      have hprojection : ((η / 2) / d) * inner ℝ (ubar - uhat) (ubar - u) ≤ 0 := by
        have hbase : inner ℝ (u - ubar) (uhat - ubar) ≤ 0 := hproj uhat huhat
        have hrewrite : inner ℝ (ubar - uhat) (ubar - u) =
            inner ℝ (u - ubar) (uhat - ubar) := by
          calc
            inner ℝ (ubar - uhat) (ubar - u) =
                inner ℝ (-(uhat - ubar)) (-(u - ubar)) := by congr 2 <;> module
            _ = inner ℝ (uhat - ubar) (u - ubar) := by
              rw [inner_neg_left, inner_neg_right]
              ring_nf
            _ = inner ℝ (u - ubar) (uhat - ubar) := real_inner_comm _ _
        rw [hrewrite]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (div_pos (half_pos hη) hd)) hbase
      have hxyNorm : ‖xbar - y‖ = η / 2 := by
        rw [hyvec, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos (half_pos hη) hd)]
        change (η / 2 / d) * d = η / 2
        field_simp [hd.ne']
      have hlocalterm : inner ℝ (uhat - v) (xbar - y) ≤ η * σ / 4 := by
        calc
          inner ℝ (uhat - v) (xbar - y)
              ≤ |inner ℝ (uhat - v) (xbar - y)| := le_abs_self _
          _ ≤ ‖uhat - v‖ * ‖xbar - y‖ := abs_real_inner_le_norm _ _
          _ = ‖v - uhat‖ * (η / 2) := by rw [norm_sub_rev, hxyNorm]
          _ ≤ (σ / 2) * (η / 2) :=
                mul_le_mul_of_nonneg_right hvhat (by positivity)
          _ = η * σ / 4 := by ring
      have hdist : ‖u - ubar‖ ≤ σ := by
        change d ≤ σ
        dsimp [ε] at hradial
        nlinarith [hradial, hprojection, hlocalterm]
      rcases himage u ⟨ubar, hubar, hdist⟩ with ⟨x, hx, hux⟩
      exact Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ⟨hx, hux⟩⟩
