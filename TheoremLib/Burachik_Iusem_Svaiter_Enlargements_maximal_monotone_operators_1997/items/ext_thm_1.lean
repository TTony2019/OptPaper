import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2
import Foundation.Convex.NormalCone
import Foundation.SetValued.MaximalMonotone
import Foundation.SetValued.Minty
import Foundation.Projection.BestApproximation

open Set

private theorem inverse_isMaximalMonotone {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) :
    SetValuedOperator.IsMaximalMonotone T.inverse := by
  refine ⟨?_, ?_⟩
  · intro x y u hu v hv
    change x ∈ T u at hu
    change y ∈ T v at hv
    simpa [real_inner_comm] using hT.1 x hu y hv
  · intro A hA hsub p hp
    rcases p with ⟨x, u⟩
    change u ∈ A x at hp
    change x ∈ T u
    let B : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ {w | z ∈ A w}
    have hBmono : SetValuedOperator.IsMonotone B := by
      intro x y u hu v hv
      change x ∈ A u at hu
      change y ∈ A v at hv
      simpa [real_inner_comm] using hA x hu y hv
    have hTB : T.graph ⊆ B.graph := by
      intro q hq
      rcases q with ⟨x, u⟩
      change u ∈ T x at hq
      change x ∈ A u
      exact (SetValuedOperator.mem_graph_iff A u x).mp <|
        hsub <| by
          change x ∈ T.inverse u
          change u ∈ T x
          exact hq
    have hBT : B.graph ⊆ T.graph := hT.2 B hBmono hTB
    have hpB : (u, x) ∈ B.graph := by
      apply (SetValuedOperator.mem_graph_iff B u x).mpr
      change u ∈ A x
      exact hp
    exact (SetValuedOperator.mem_graph_iff T u x).mp (hBT hpB)

private theorem closed_graph_of_maximal_monotone {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) : IsClosed T.graph := by
  rw [← isSeqClosed_iff_isClosed]
  intro s x hs hlim
  apply mem_of_monotonically_related_to_graph hT
  intro y v hv
  have hxlim : Filter.Tendsto (fun k => (s k).1) Filter.atTop (nhds x.1) := hlim.fst_nhds
  have hulim : Filter.Tendsto (fun k => (s k).2) Filter.atTop (nhds x.2) := hlim.snd_nhds
  have hinner_lim :
      Filter.Tendsto (fun k => inner ℝ ((s k).2 - v) ((s k).1 - y)) Filter.atTop
        (nhds (inner ℝ (x.2 - v) (x.1 - y))) :=
    (hulim.sub tendsto_const_nhds).inner (hxlim.sub tendsto_const_nhds)
  exact ge_of_tendsto' hinner_lim fun k ↦
    hT.1 (s k).2 ((SetValuedOperator.mem_graph_iff T (s k).1 (s k).2).mp (hs k)) v hv

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

/-- Positive scaling preserves maximality by the graph membership criterion. -/
private theorem maximal_scale {n : ℕ} {T : SetValuedOperator (Space n) (Space n)}
    (hT : SetValuedOperator.IsMaximalMonotone T) {t : ℝ} (ht : 0 < t) :
    SetValuedOperator.IsMaximalMonotone (operatorScale t T) := by
  refine ⟨?_, ?_⟩
  · rintro x y _ ⟨_, u, hu, rfl⟩ _ ⟨_, v, hv, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg ht.le (hT.1 u hu v hv)
  · intro S hS hsub p hp
    rcases p with ⟨x, u⟩
    have hu : u ∈ S x := hp
    have heq : t • (t⁻¹ • u) = u := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    refine ⟨ht.le, t⁻¹ • u, ?_, heq.symm⟩
    apply mem_of_monotonically_related_to_graph hT
    intro y v hv
    have hvS : t • v ∈ S y :=
      hsub (show (y, t • v) ∈ (operatorScale t T).graph from ⟨ht.le, v, hv, rfl⟩)
    have hm := hS u hu (t • v) hvS
    rw [← heq, ← smul_sub, real_inner_smul_left] at hm
    by_contra! hn
    exact (not_lt_of_ge hm) (mul_neg_of_pos_of_neg ht hn)

/-- Resolvents of positive multiples approximate convex combinations of domain points. -/
private theorem combo_mem_closure_dom {n : ℕ} {T : SetValuedOperator (Space n) (Space n)}
    (hT : SetValuedOperator.IsMaximalMonotone T) {x y : Space n}
    (hx : x ∈ T.dom) (hy : y ∈ T.dom) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ closure T.dom := by
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  let z := a • x + b • y
  let vbar := a • v + b • w
  let C := a * inner ℝ (vbar - v) (z - x) + b * inner ℝ (vbar - w) (z - y)
  change z ∈ closure T.dom
  rw [Metric.mem_closure_iff]
  intro δ hδ
  let t := δ ^ 2 / (|C| + 1)
  have hden : 0 < |C| + 1 := by positivity
  have ht : 0 < t := div_pos (pow_pos hδ _) hden
  obtain ⟨p, _, ⟨_, u, hu, rfl⟩, heq⟩ :=
    minty_surjective_of_maximal_monotone (maximal_scale hT ht) (z + t • vbar)
  have htu : t • (u - vbar) = z - p := by
    calc
      t • (u - vbar) = (p + t • u) - (z + t • vbar) + (z - p) := by
        rw [smul_sub]
        abel
      _ = _ := by rw [← heq, sub_self, zero_add]
  have hspace : a • (z - x) + b • (z - y) = 0 := by
    calc
      _ = (a + b) • z - (a • x + b • y) := by module
      _ = _ := by rw [hab, one_smul]; exact sub_self z
  have hvalue : a • (vbar - v) + b • (vbar - w) = 0 := by
    calc
      _ = (a + b) • vbar - (a • v + b • w) := by module
      _ = _ := by rw [hab, one_smul]; exact sub_self vbar
  have hspace' : a * inner ℝ (u - vbar) (z - x) +
      b * inner ℝ (u - vbar) (z - y) = 0 := by
    simpa [inner_add_right, real_inner_smul_right] using
      congrArg (inner ℝ (u - vbar)) hspace
  have hvalue' : a * inner ℝ (vbar - v) (p - z) +
      b * inner ℝ (vbar - w) (p - z) = 0 := by
    simpa [inner_add_left, real_inner_smul_left] using
      congrArg (fun e ↦ inner ℝ e (p - z)) hvalue
  have hcenter (e q : Space n) :
      inner ℝ (u - e) (p - q) =
        inner ℝ (u - vbar) (p - z) + inner ℝ (u - vbar) (z - q) +
        inner ℝ (vbar - e) (p - z) + inner ℝ (vbar - e) (z - q) := by
    conv_lhs =>
      rw [show u - e = (u - vbar) + (vbar - e) by abel,
        show p - q = (p - z) + (z - q) by abel]
    simp only [inner_add_left, inner_add_right]
    ring
  have hsum := add_nonneg (mul_nonneg ha (hT.1 u hu v hv))
    (mul_nonneg hb (hT.1 u hu w hw))
  rw [hcenter v x, hcenter w y] at hsum
  have hweighted := congrArg (fun c : ℝ ↦ c * inner ℝ (u - vbar) (p - z)) hab
  simp only [add_mul, one_mul] at hweighted
  have hnonneg : 0 ≤ inner ℝ (u - vbar) (p - z) + C := by
    dsimp only [C]
    linarith only [hsum, hspace', hvalue', hweighted]
  have hdist := mul_nonneg ht.le hnonneg
  rw [mul_add, ← real_inner_smul_left, htu, show z - p = -(p - z) by abel,
    inner_neg_left, real_inner_self_eq_norm_sq] at hdist
  have htC : t * C < δ ^ 2 := by
    calc
      _ < t * (|C| + 1) := mul_lt_mul_of_pos_left
        ((le_abs_self C).trans_lt (lt_add_one _)) ht
      _ = _ := div_mul_cancel₀ _ hden.ne'
  have hpdist : ‖p - z‖ < δ := by
    by_contra! h
    nlinarith only [hdist, htC,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ ‖p - z‖ + δ by positivity)]
  exact ⟨p, ⟨u, hu⟩, by simpa [dist_comm z p, dist_eq_norm_sub] using hpdist⟩

private theorem convex_closure_domain {n : ℕ} {T : SetValuedOperator (Space n) (Space n)}
    (hT : SetValuedOperator.IsMaximalMonotone T) : Convex ℝ (closure T.dom) := by
  intro x hx y hy a b ha hb hab
  let f : Space n × Space n → Space n := fun p ↦ a • p.1 + b • p.2
  have hf : Continuous f := by unfold f; fun_prop
  have hclosed : IsClosed (f ⁻¹' closure T.dom) := isClosed_closure.preimage hf
  have hsub : T.dom ×ˢ T.dom ⊆ f ⁻¹' closure T.dom := fun _ h ↦
    combo_mem_closure_dom hT h.1 h.2 ha hb hab
  have h := closure_minimal hsub hclosed
  rw [closure_prod_eq] at h
  exact h (show (x, y) ∈ closure T.dom ×ˢ closure T.dom from ⟨hx, hy⟩)

theorem maximal_monotone_closed_graph_external {n : ℕ}
    (T : SetValuedOperator (Space n) (Space n))
    (hT : SetValuedOperator.IsMaximalMonotone T) :
    IsClosed T.graph ∧ (IsClosed T.dom → Convex ℝ T.dom) ∧ Convex ℝ (closure T.range) := by
  refine ⟨closed_graph_of_maximal_monotone T hT, ?_, ?_⟩
  · intro hdom
    simpa only [hdom.closure_eq] using convex_closure_domain hT
  · simpa only [SetValuedOperator.dom_inverse] using
      convex_closure_domain (inverse_isMaximalMonotone T hT)

/-- The normal cone of a nonempty closed convex set is maximal monotone. -/
theorem normalCone_maximal_monotone_external {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (hne : C.Nonempty) (hclosed : IsClosed C) (hconvex : Convex ℝ C) :
    SetValuedOperator.IsMaximalMonotone (normalCone C) := by
  have hmono : SetValuedOperator.IsMonotone (normalCone C) := by
    intro x y u hu v hv
    rw [Set.mem_normalCone_iff_forall] at hu hv
    rcases hu with ⟨hx, hu⟩
    rcases hv with ⟨hy, hv⟩
    have huy : inner ℝ u (y - x) ≤ 0 := by simpa [real_inner_comm] using hu y hy
    have hvx : inner ℝ v (x - y) ≤ 0 := by simpa [real_inner_comm] using hv x hx
    rw [inner_sub_left]
    have huy' : 0 ≤ inner ℝ u (x - y) := by
      simpa [sub_eq_add_neg, inner_add_right, inner_neg_right] using neg_nonneg.mpr huy
    linarith
  apply (minty_surjective_iff_maximal_monotone hmono).mpr
  intro r
  let hcheb := isChebyshev_of_nonempty_isClosed_convex hne hclosed hconvex
  let p := projectionPoint C hcheb r
  have hp : p ∈ C := projectionPoint_mem C hcheb r
  have hproj' : ∀ y ∈ C, inner ℝ (y - p) (r - p) ≤ 0 := by
    exact (eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos hcheb hconvex).mp rfl |>.2
  have hproj : ∀ y ∈ C, inner ℝ (r - p) (y - p) ≤ 0 := by
    intro y hy
    simpa [real_inner_comm] using hproj' y hy
  refine ⟨p, r - p, ?_, ?_⟩
  · rw [Set.mem_normalCone_iff_forall]
    exact ⟨hp, fun y hy => by simpa [real_inner_comm] using hproj y hy⟩
  · abel
