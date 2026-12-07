import Mathlib
import Foundation.SetValued.MaximalMonotone
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_thm_1

set_option maxHeartbeats 1200000

private theorem fiber_convex_of_maximal_monotone {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (T x) := by
  intro a ha b hb r s hr hs hrs
  apply mem_of_monotonically_related_to_graph hT
  intro y v hv
  have ha' := hT.1 a ha v hv
  have hb' := hT.1 b hb v hv
  rw [show r • a + s • b - v = r • (a - v) + s • (b - v) by
    calc
      r • a + s • b - v = r • a + s • b - (r + s) • v := by rw [hrs]; simp
      _ = r • (a - v) + s • (b - v) := by module]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonneg (mul_nonneg hr ha') (mul_nonneg hs hb')

private theorem fiber_closed_of_closed_graph {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hgraph : IsClosed T.graph) (x : EuclideanSpace ℝ (Fin n)) : IsClosed (T x) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) => (x, u)) :=
    continuous_const.prodMk continuous_id
  simpa [SetValuedOperator.graph] using hgraph.preimage hcont

private theorem maximal_normal_ray {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T)
    {p w z : EuclideanSpace ℝ (Fin n)} (hw : w ∈ T p)
    (hnormal : ∀ q ∈ T.dom, inner ℝ (z - p) (q - p) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : w + t • (z - p) ∈ T p := by
  apply mem_of_monotonically_related_to_graph hT
  intro q v hv
  have hmono := hT.1 w hw v hv
  have hnormal' : 0 ≤ inner ℝ (z - p) (p - q) := by
    rw [show p - q = -(q - p) by module, inner_neg_right]
    linarith [hnormal q ⟨v, hv⟩]
  rw [show w + t • (z - p) - v = (w - v) + t • (z - p) by module,
    inner_add_left, real_inner_smul_left]
  exact add_nonneg hmono (mul_nonneg ht hnormal')

private theorem projection_inner_sub_le {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (hne : C.Nonempty) (hclosed : IsClosed C)
    (hconv : Convex ℝ C) (x q : EuclideanSpace ℝ (Fin n)) (hq : q ∈ C) :
    inner ℝ (x - projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hne hclosed hconv) x)
      (q - projectionPoint C
        (isChebyshev_of_nonempty_isClosed_convex hne hclosed hconv) x) ≤ 0 := by
  rw [real_inner_comm]
  exact ((eq_projectionPoint_iff_mem_and_inner_sub_right_nonpos_of_nonempty_isClosed_convex
    hne hclosed hconv).mp rfl).2 q hq

private theorem sq_eq_zero_of_forall_sub_le {a ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (h : ∀ l : ℝ, 0 ≤ l → -ε ≤ a - l * d) : d = 0 := by
  by_contra hne
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  let l : ℝ := (|a| + ε + 1) / d
  have hl : 0 ≤ l := by
    dsimp [l]
    positivity
  have hh := h l hl
  have hmul : l * d = |a| + ε + 1 := by
    dsimp [l]
    field_simp [ne_of_gt hdpos]
  rw [hmul] at hh
  have ha : a ≤ |a| := le_abs_self a
  linarith

private theorem sq_eq_zero_of_forall_mul_le {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 ≤ d)
    (h : ∀ l : ℝ, 0 ≤ l → l * d ≤ ε) : d = 0 := by
  by_contra hne
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hne)
  let l : ℝ := (ε + 1) / d
  have hl : 0 ≤ l := by
    dsimp [l]
    positivity
  have hh := h l hl
  have hmul : l * d = ε + 1 := by
    dsimp [l]
    field_simp [ne_of_gt hdpos]
  rw [hmul] at hh
  linarith

theorem maximal_monotone_enlargement_range_subset_closure {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) (hdom : IsClosed T.dom)
    (ε : ℝ) (hε : 0 ≤ ε) : (enlargement T ε hε).range ⊆ closure T.range := by
  intro u hu
  rcases (SetValuedOperator.mem_range_iff (enlargement T ε hε) u).mp hu with ⟨x, hux⟩
  rcases maximalMonotone_graph_nonempty hT with ⟨p, hp⟩
  rcases p with ⟨x0, v0⟩
  have hdomne : T.dom.Nonempty := ⟨x0, v0, hp⟩
  have hrangene : T.range.Nonempty :=
    ⟨v0, (SetValuedOperator.mem_range_iff T v0).mpr ⟨x0, hp⟩⟩
  have hdomconv : Convex ℝ T.dom :=
    (maximal_monotone_closed_graph_external T hT).2.1 hdom
  have hgraph : IsClosed T.graph := (maximal_monotone_closed_graph_external T hT).1
  let P : Set (EuclideanSpace ℝ (Fin n)) := closure T.range
  have hPclosed : IsClosed P := isClosed_closure
  have hPne : P.Nonempty := hrangene.mono subset_closure
  have hPconv : Convex ℝ P := by
    simpa [P] using (maximal_monotone_closed_graph_external T hT).2.2
  let hPcheb := isChebyshev_of_nonempty_isClosed_convex hPne hPclosed hPconv
  let ubar := projectionPoint P hPcheb u
  have hubar : ubar ∈ P := projectionPoint_mem P hPcheb u
  have hPproj : ∀ q ∈ P, inner ℝ (u - ubar) (q - ubar) ≤ 0 := by
    intro q hq
    exact projection_inner_sub_le P hPne hPclosed hPconv u q hq
  let hdomcheb := isChebyshev_of_nonempty_isClosed_convex hdomne hdom hdomconv
  have hbound : ∀ l : ℝ, 0 ≤ l → l * ‖u - ubar‖ ^ 2 ≤ ε := by
    intro l hl
    let z := x + l • (u - ubar)
    let zbar := projectionPoint T.dom hdomcheb z
    have hzbar : zbar ∈ T.dom := projectionPoint_mem T.dom hdomcheb z
    rcases hzbar with ⟨vz, hvz⟩
    have hdomproj : ∀ y ∈ T.dom, inner ℝ (z - zbar) (y - zbar) ≤ 0 := by
      intro y hy
      exact projection_inner_sub_le T.dom hdomne hdom hdomconv z y hy
    have hfclosed : IsClosed (T zbar) := fiber_closed_of_closed_graph T hgraph zbar
    have hfconv : Convex ℝ (T zbar) := fiber_convex_of_maximal_monotone T hT zbar
    have hfne : (T zbar).Nonempty := ⟨vz, hvz⟩
    let hfcheb := isChebyshev_of_nonempty_isClosed_convex hfne hfclosed hfconv
    let vbar := projectionPoint (T zbar) hfcheb u
    have hvbar : vbar ∈ T zbar := projectionPoint_mem (T zbar) hfcheb u
    have hfproj : ∀ v ∈ T zbar, inner ℝ (u - vbar) (v - vbar) ≤ 0 := by
      intro v hv
      exact projection_inner_sub_le (T zbar) hfne hfclosed hfconv u v hv
    have hvbarP : vbar ∈ P :=
      subset_closure ((SetValuedOperator.mem_range_iff T vbar).mpr ⟨zbar, hvbar⟩)
    have hrangeproj : inner ℝ (u - ubar) (vbar - ubar) ≤ 0 := hPproj vbar hvbarP
    have hbase := hux.2 zbar vbar hvbar
    have hcorr : 0 ≤ l * (inner ℝ (u - vbar) (u - ubar) - ‖u - ubar‖ ^ 2) := by
      have heq : inner ℝ (u - vbar) (u - ubar) - ‖u - ubar‖ ^ 2 =
          - inner ℝ (u - ubar) (vbar - ubar) := by
        rw [show u - vbar = (u - ubar) - (vbar - ubar) by module,
          inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (vbar - ubar)]
        ring
      rw [heq]
      exact mul_nonneg hl (neg_nonneg.mpr hrangeproj)
    have hsix : -ε ≤ inner ℝ (u - vbar) (z - zbar) - l * ‖u - ubar‖ ^ 2 := by
      have heq : inner ℝ (u - vbar) (z - zbar) - l * ‖u - ubar‖ ^ 2 =
          inner ℝ (u - vbar) (x - zbar) +
            l * (inner ℝ (u - vbar) (u - ubar) - ‖u - ubar‖ ^ 2) := by
        dsimp [z]
        rw [show x + l • (u - ubar) - zbar = (x - zbar) + l • (u - ubar) by module,
          inner_add_right, real_inner_smul_right]
        ring
      rw [heq]
      linarith
    have hvhat : vbar + (z - zbar) ∈ T zbar := by
      simpa using maximal_normal_ray T hT hvbar hdomproj (show (0 : ℝ) ≤ 1 by norm_num)
    have hmiddle : inner ℝ (u - vbar) (z - zbar) ≤ 0 := by
      simpa [show vbar + (z - zbar) - vbar = z - zbar by module] using hfproj _ hvhat
    linarith
  have hsq : ‖u - ubar‖ ^ 2 = 0 :=
    sq_eq_zero_of_forall_mul_le hε (sq_nonneg _) hbound
  have huu : u = ubar := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  simpa [P, huu] using hubar

/-- Proposition 2: basic domain and range consequences for an enlargement of a maximal monotone operator. -/
theorem maximal_monotone_enlargement_properties {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) :
    (∀ x, enlargement T 0 (le_refl 0) x = T x) ∧
    (IsClosed T.dom → ∀ ε (hε : 0 ≤ ε), (enlargement T ε hε).dom = T.dom) ∧
    (IsClosed T.dom → ∀ ε (hε : 0 ≤ ε), (enlargement T ε hε).range ⊆ closure T.range) ∧
    (IsClosed T.dom → IsClosed T.range → ∀ ε (hε : 0 ≤ ε),
      (enlargement T ε hε).range = T.range) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    ext u
    constructor
    · intro hu
      rw [enlargement] at hu
      apply mem_of_monotonically_related_to_graph hT
      intro y v hv
      simpa using hu.2 y v hv
    · intro hu
      rw [enlargement]
      refine ⟨le_refl 0, ?_⟩
      intro y v hv
      simpa using hT.1 u hu v hv
  · intro hdom ε hε
    ext x
    constructor
    · rintro ⟨u, hu⟩
      rcases maximalMonotone_graph_nonempty hT with ⟨p, hp⟩
      rcases p with ⟨x0, v0⟩
      have hdomne : T.dom.Nonempty := ⟨x0, v0, hp⟩
      have hdomconv : Convex ℝ T.dom :=
        (maximal_monotone_closed_graph_external T hT).2.1 hdom
      let hcheb := isChebyshev_of_nonempty_isClosed_convex hdomne hdom hdomconv
      let y := projectionPoint T.dom hcheb x
      have hy : y ∈ T.dom := projectionPoint_mem T.dom hcheb x
      rcases hy with ⟨v, hv⟩
      have hproj : ∀ z ∈ T.dom, inner ℝ (x - y) (z - y) ≤ 0 := by
        intro z hz
        exact projection_inner_sub_le T.dom hdomne hdom hdomconv x z hz
      have hray : ∀ l : ℝ, 0 ≤ l → v + l • (x - y) ∈ T y := by
        intro l hl
        exact maximal_normal_ray T hT hv hproj hl
      have hbound : ∀ l : ℝ, 0 ≤ l →
          -ε ≤ inner ℝ (u - v) (x - y) - l * ‖x - y‖ ^ 2 := by
        intro l hl
        have hh := hu.2 y (v + l • (x - y)) (hray l hl)
        rw [show u - (v + l • (x - y)) = (u - v) - l • (x - y) by module,
          inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hh
        exact hh
      have hsq : ‖x - y‖ ^ 2 = 0 :=
        sq_eq_zero_of_forall_sub_le hε (sq_nonneg _) hbound
      have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      simpa [hxy] using (show y ∈ T.dom from ⟨v, hv⟩)
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      rw [enlargement]
      refine ⟨hε, ?_⟩
      intro y w hw
      linarith [hT.1 v hv w hw]
  · exact maximal_monotone_enlargement_range_subset_closure T hT
  · intro hdom hrange ε hε
    apply Set.Subset.antisymm
    · intro u hu
      have h := maximal_monotone_enlargement_range_subset_closure T hT hdom ε hε hu
      simpa [hrange.closure_eq] using h
    · intro u hu
      rcases (SetValuedOperator.mem_range_iff T u).mp hu with ⟨x, hux⟩
      apply (SetValuedOperator.mem_range_iff (enlargement T ε hε) u).mpr
      refine ⟨x, ?_⟩
      rw [enlargement]
      refine ⟨hε, ?_⟩
      intro y v hv
      linarith [hT.1 u hux v hv]
