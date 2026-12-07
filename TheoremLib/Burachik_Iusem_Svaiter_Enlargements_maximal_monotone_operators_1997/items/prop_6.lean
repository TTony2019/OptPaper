import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_1

open scoped Topology

private theorem bad_sequence_of_no_local_approximation {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (xhat : EuclideanSpace ℝ (Fin n)) (θ : ℝ)
    (hfail : ¬ ∃ δ > 0, ∀ x ∈ Metric.ball xhat δ, ∀ u ∈ T x,
      ∃ uhat ∈ T xhat, ‖u - uhat‖ ≤ θ) :
    ∃ x u : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k : ℕ, x k ∈ Metric.ball xhat (1 / ((k : ℝ) + 1))) ∧
      (∀ k : ℕ, u k ∈ T (x k)) ∧
      (∀ k : ℕ, ∀ uhat, uhat ∈ T xhat → θ < ‖u k - uhat‖) := by
  push Not at hfail
  choose x hx u hu hbad using fun k : ℕ =>
    hfail (1 / ((k : ℝ) + 1)) (by positivity)
  exact ⟨x, u, hx, hu, hbad⟩

private theorem tendsto_of_ball_radius_inv_succ {n : ℕ}
    {xhat : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k : ℕ, x k ∈ Metric.ball xhat (1 / ((k : ℝ) + 1))) :
    Filter.Tendsto x Filter.atTop (𝓝 xhat) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  simp only [Metric.mem_ball, dist_comm] at hx
  refine ⟨N, ?_⟩
  intro k hk
  have hr : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast Nat.add_le_add_right hk 1)
  simpa [dist_comm] using (lt_of_lt_of_le (hx k) hr).trans hN

/-- Proposition 6: local approximation of values by a value at an interior domain point. -/
theorem maximal_monotone_local_value_approximation {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) (xhat : EuclideanSpace ℝ (Fin n))
    (hxhat : xhat ∈ interior T.dom) :
    ∀ θ > 0, ∃ δ > 0, ∀ x ∈ Metric.ball xhat δ, ∀ u ∈ T x,
      ∃ uhat ∈ T xhat, ‖u - uhat‖ ≤ θ := by
  intro θ hθ
  by_contra hfail
  obtain ⟨x, u, hx, hu, hbad⟩ :=
    bad_sequence_of_no_local_approximation T xhat θ hfail
  have hxlim : Filter.Tendsto x Filter.atTop (𝓝 xhat) :=
    tendsto_of_ball_radius_inv_succ hx
  rcases (maximal_monotone_locally_bounded_external T hT).1 xhat hxhat with
    ⟨U, hUopen, hxU, M, hM⟩
  have hUeventually : ∀ᶠ k in Filter.atTop, u k ∈ Metric.closedBall 0 M := by
    filter_upwards [hxlim.eventually (hUopen.mem_nhds hxU)] with k hxk
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM (x k) hxk (u k) (hu k)
  obtain ⟨ubar, -, φ, hφmono, huφ⟩ :=
    tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall
      hUeventually.frequently
  have hxφ : Filter.Tendsto (x ∘ φ) Filter.atTop (𝓝 xhat) :=
    hxlim.comp hφmono.tendsto_atTop
  have hpair : Filter.Tendsto (fun k => (x (φ k), u (φ k))) Filter.atTop
      (𝓝 (xhat, ubar)) := hxφ.prodMk_nhds huφ
  have hclosed := (maximal_monotone_closed_graph_external T hT).1
  rw [← isSeqClosed_iff_isClosed] at hclosed
  have hubar : ubar ∈ T xhat :=
    (SetValuedOperator.mem_graph_iff T xhat ubar).mp <|
      hclosed (fun k => (SetValuedOperator.mem_graph_iff T (x (φ k)) (u (φ k))).mpr
        (hu (φ k))) hpair
  have hlimit_far : ∀ v ∈ T xhat, θ ≤ ‖ubar - v‖ := by
    intro v hv
    exact ge_of_tendsto' ((huφ.sub tendsto_const_nhds).norm) fun k =>
      (hbad (φ k) v hv).le
  have hzero : θ ≤ 0 := by simpa using hlimit_far ubar hubar
  exact (not_le_of_gt hθ) hzero
