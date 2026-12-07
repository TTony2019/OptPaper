import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_lem_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_9

namespace Guler1991

open Filter

private theorem tendsto_of_tendsto_add_left_nnreal_rem6 {X : Type*} [TopologicalSpace X]
    {f : NNReal → X} {T : NNReal} {z : X}
    (h : Tendsto (fun t : NNReal ↦ f (T + t)) atTop (nhds z)) :
    Tendsto f atTop (nhds z) := by
  rw [Filter.tendsto_def] at h ⊢
  intro V hV
  rcases Filter.mem_atTop_sets.mp (h V hV) with ⟨b, hb⟩
  refine Filter.mem_atTop_sets.mpr ⟨T + b, fun a ha ↦ ?_⟩
  have hTa : T ≤ a := le_trans (self_le_add_right T b) ha
  have hba : b ≤ a - T := (le_tsub_iff_left hTa).2 ha
  simpa [add_tsub_cancel_of_le hTa] using hb (a - T) hba

/-- Uniform approximation on tails transfers convergence in either topology,
because norm closed balls remain closed in the target topology. -/
private theorem converges_of_tail_approximation_rem6
    {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    (e : H →+ K) (hec : Continuous e) (he : Function.Injective e)
    (hclosed : ∀ r : ℝ, IsClosed (e '' Metric.closedBall (0 : H) r))
    (f : NNReal → H)
    (happrox : ∀ ε > (0 : ℝ), ∃ g : NNReal → H, ∃ z : H,
      Tendsto (fun t ↦ e (g t)) atTop (nhds (e z)) ∧
        ∀ᶠ t in atTop, dist (f t) (g t) < ε) :
    ∃ z : H, Tendsto (fun t ↦ e (f t)) atTop (nhds (e z)) := by
  let δ : ℕ → ℝ := fun n ↦ (1 / 2) ^ n
  have hδ : Tendsto δ atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  choose g z hgz hgf using fun n : ℕ ↦ happrox (δ n) (pow_pos (by norm_num) n)
  have hzdist (m n : ℕ) : dist (z m) (z n) ≤ δ m + δ n := by
    have hlim : Tendsto (fun t ↦ e (g m t - g n t)) atTop (nhds (e (z m - z n))) := by
      simpa only [map_sub] using (hgz m).sub (hgz n)
    have hmem : e (z m - z n) ∈ e '' Metric.closedBall (0 : H) (δ m + δ n) := by
      apply (hclosed _).mem_of_tendsto hlim
      filter_upwards [hgf m, hgf n] with t hm hn
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact (dist_triangle_left (g m t) (g n t) (f t)).trans (add_le_add hm.le hn.le)
    obtain ⟨v, hv, hvz⟩ := hmem
    rw [he hvz, Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm] at hv
    exact hv
  have hz : CauchySeq z := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨N, fun m hm n hn ↦ (hzdist m n).trans_lt (by
      linarith [hN m hm, hN n hn])⟩
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hz
  refine ⟨l, tendsto_def.2 fun V hV ↦ ?_⟩
  have hadd : Continuous (fun p : H × K ↦ e p.1 + p.2) :=
    (hec.comp continuous_fst).add continuous_snd
  have hpre : (fun p : H × K ↦ e p.1 + p.2) ⁻¹' V ∈ nhds ((0 : H), e l) :=
    hadd.continuousAt (by simpa only [map_zero, zero_add] using hV)
  rw [nhds_prod_eq] at hpre
  obtain ⟨W, hW, Z, hZ, hsub⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨O, hOZ, hO, hlO⟩ := mem_nhds_iff.mp hZ
  obtain ⟨n, hn, hzn⟩ := ((hδ.eventually (gt_mem_nhds hr)).and
    ((hec.tendsto l).comp hl |>.eventually (hO.mem_nhds hlO))).exists
  filter_upwards [hgf n, (hgz n).eventually (hO.mem_nhds hzn)] with t ht htO
  have htW : f t - g n t ∈ W := hrW (by simpa [Metric.mem_ball, dist_eq_norm] using ht.trans hn)
  have htV := hsub (show (f t - g n t, e (g n t)) ∈ W ×ˢ Z from ⟨htW, hOZ htO⟩)
  change e (f t - g n t) + e (g n t) ∈ V at htV
  simpa only [map_sub, sub_add_cancel] using htV

private theorem passty_transfer_rem6 {H K : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    {D C : Set H} (hC : C = closure D)
    (U : ContractiveEvolutionSystem C) (S : ContractiveSemigroup C)
    (e : H →+ K) (hec : Continuous e) (he : Function.Injective e)
    (hclosed : ∀ r : ℝ, IsClosed (e '' Metric.closedBall (0 : H) r)) :
    (((∀ x s ε, 0 < ε → ∃ T : NNReal, s ≤ T ∧ ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) s x : H) - S.toFun h (U.toFun t s x)‖ < ε) →
    (∀ x : D, ∃ z : H, Tendsto (fun t : NNReal ↦
      e (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (e z))) →
    (∀ s : NNReal, ∀ x : D, ∃ z : H, Tendsto (fun t : NNReal ↦
      e (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (e z)))) ∧
    ((∀ x ε, 0 < ε → ∃ T : NNReal, ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) t (S.toFun t x) : H) - S.toFun (t + h) x‖ < ε) →
    (∀ s : NNReal, ∀ x : D, ∃ z : H, Tendsto (fun t : NNReal ↦
      e (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (e z))) →
    (∀ x : D, ∃ z : H, Tendsto (fun t : NNReal ↦
      e (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (e z))))) := by
  let embed (x : D) : C := ⟨x, hC ▸ subset_closure x.property⟩
  have hdense (v : C) (ε : ℝ) (hε : 0 < ε) : ∃ y : D, dist (v : H) (y : H) < ε := by
    have hv : (v : H) ∈ closure D := hC ▸ v.property
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.1 hv ε hε
    exact ⟨⟨y, hy⟩, hdist⟩
  constructor
  · intro hfirst hS s x
    change ∃ z : H, Tendsto (fun t ↦ e (U.toFun t s (embed x) : H)) atTop (nhds (e z))
    refine converges_of_tail_approximation_rem6 e hec he hclosed _ fun ε hε ↦ ?_
    obtain ⟨T, _, hT⟩ := hfirst (embed x) s (ε / 2) (half_pos hε)
    obtain ⟨y, hy⟩ := hdense (U.toFun T s (embed x)) (ε / 2) (half_pos hε)
    obtain ⟨z, hz⟩ := hS y
    refine ⟨fun t ↦ (S.toFun (t - T) (embed y) : H), z,
      tendsto_of_tendsto_add_left_nnreal_rem6 (T := T) ?_, ?_⟩
    · simpa only [add_tsub_cancel_left] using hz
    · filter_upwards [eventually_ge_atTop T] with t ht
      have hclose := hT T le_rfl (t - T)
      rw [add_tsub_cancel_of_le ht] at hclose
      rw [dist_eq_norm] at hy
      calc
        _ ≤ dist (U.toFun t s (embed x) : H) (S.toFun (t - T) (U.toFun T s (embed x)) : H) +
            dist (S.toFun (t - T) (U.toFun T s (embed x)) : H) (S.toFun (t - T) (embed y) : H) :=
          dist_triangle _ _ _
        _ < ε / 2 + ε / 2 :=
          by simpa only [dist_eq_norm] using add_lt_add hclose ((S.contractive _ _ _).trans_lt hy)
        _ = ε := add_halves ε
  · intro hsecond hU x
    change ∃ z : H, Tendsto (fun t ↦ e (S.toFun t (embed x) : H)) atTop (nhds (e z))
    refine converges_of_tail_approximation_rem6 e hec he hclosed _ fun ε hε ↦ ?_
    obtain ⟨T, hT⟩ := hsecond (embed x) (ε / 2) (half_pos hε)
    obtain ⟨y, hy⟩ := hdense (S.toFun T (embed x)) (ε / 2) (half_pos hε)
    obtain ⟨z, hz⟩ := hU T y
    refine ⟨fun t ↦ (U.toFun t T (embed y) : H), z, hz, ?_⟩
    filter_upwards [eventually_ge_atTop T] with t ht
    have hclose := hT T le_rfl (t - T)
    rw [add_tsub_cancel_of_le ht, norm_sub_rev] at hclose
    rw [dist_eq_norm] at hy
    calc
      _ ≤ dist (S.toFun t (embed x) : H) (U.toFun t T (S.toFun T (embed x)) : H) +
          dist (U.toFun t T (S.toFun T (embed x)) : H) (U.toFun t T (embed y) : H) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
        by simpa only [dist_eq_norm] using add_lt_add hclose ((U.contractive _ _ _ _ ht).trans_lt hy)
      _ = ε := add_halves ε

/-- Remark 5.1: each direction needs only its corresponding uniform condition. -/
theorem passty_directional_conditions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (_hA : A.IsMaximalMonotone) (C : Set H) (hC : C = closure A.dom)
    (U : ContractiveEvolutionSystem C) (S : ContractiveSemigroup C)
    (_hS : IsGeneratedMildSemigroup A S) :
    (((∀ x s ε, 0 < ε → ∃ T : NNReal, s ≤ T ∧ ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) s x : H) - S.toFun h (U.toFun t s x)‖ < ε) →
    (∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds z)) →
    (∀ s : NNReal, ∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds z))) ∧
    ((∀ x ε, 0 < ε → ∃ T : NNReal, ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) t (S.toFun t x) : H) - S.toFun (t + h) x‖ < ε) →
    (∀ s : NNReal, ∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds z)) →
    (∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds z)))) ∧
    (((∀ x s ε, 0 < ε → ∃ T : NNReal, s ≤ T ∧ ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) s x : H) - S.toFun h (U.toFun t s x)‖ < ε) →
    (∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      toWeakSpace ℝ H (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (toWeakSpace ℝ H z))) →
    (∀ s : NNReal, ∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      toWeakSpace ℝ H (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (toWeakSpace ℝ H z)))) ∧
    ((∀ x ε, 0 < ε → ∃ T : NNReal, ∀ t ≥ T, ∀ h : NNReal,
      ‖(U.toFun (t + h) t (S.toFun t x) : H) - S.toFun (t + h) x‖ < ε) →
    (∀ s : NNReal, ∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      toWeakSpace ℝ H (U.toFun t s ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (toWeakSpace ℝ H z))) →
    (∀ x : A.dom, ∃ z : H, Tendsto (fun t : NNReal ↦
      toWeakSpace ℝ H (S.toFun t ⟨x, hC ▸ subset_closure x.property⟩ : H)) atTop (nhds (toWeakSpace ℝ H z))))) := by
  constructor
  · exact passty_transfer_rem6 hC U S (AddMonoidHom.id H) continuous_id (fun _ _ h ↦ h)
      (fun r ↦ by simpa using (Metric.isClosed_closedBall :
        IsClosed (Metric.closedBall (0 : H) r)))
  · refine passty_transfer_rem6 hC U S (toWeakSpace ℝ H).toAddEquiv.toAddMonoidHom
      (toWeakSpaceCLM ℝ H).continuous (toWeakSpace ℝ H).injective fun r ↦ ?_
    change IsClosed (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r)
    rw [← Metric.isClosed_closedBall.closure_eq,
      (convex_closedBall (0 : H) r).toWeakSpace_closure ℝ]
    exact isClosed_closure

end Guler1991

