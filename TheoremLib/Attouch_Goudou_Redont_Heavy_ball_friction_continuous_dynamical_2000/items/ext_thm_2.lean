import Mathlib

/-! Classical Cauchy-Lipschitz continuation theorem, in the form used here. -/

/-- A pointed solution on an open connected time domain. -/
def IsODESolutionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y0 : E) (y : ℝ → E) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ y 0 = y0 ∧
    ∀ t ∈ I, HasDerivAt y (F (y t)) t

/-- Maximality is taken among pointed solutions on connected time domains. -/
def IsMaximalODESolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y0 : E) (y : ℝ → E) (I : Set ℝ) : Prop :=
  IsODESolutionOn F y0 y I ∧
    ∀ z J, IsODESolutionOn F y0 z J → I ⊆ J → Set.EqOn z y I → J ⊆ I

/-- A local solution exists at every time and state for a radially locally Lipschitz field. -/
theorem local_autonomous_solution_of_radial_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (t0 : ℝ) (x0 : E) : ∃ ε : ℝ, 0 < ε ∧ ∃ α : ℝ → E, α t0 = x0 ∧
      ∀ t ∈ Set.Ioo (t0 - ε) (t0 + ε), HasDerivAt α (F (α t)) t := by
  let R : ℝ := ‖x0‖ + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨L, hL0, hL⟩ := hF R hR
  let B : ℝ := L * R + ‖F 0‖
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let K : NNReal := ⟨L, hL0⟩
  let M : NNReal := ⟨B, hB0⟩
  let ε : ℝ := 1 / (B + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hnorm (u : E) (hu : u ∈ Metric.closedBall x0 (1 : ℝ)) : ‖u‖ ≤ R := by
    calc
      ‖u‖ ≤ ‖u - x0‖ + ‖x0‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖x0‖ := by
        gcongr
        simpa only [dist_eq_norm_sub] using (Metric.mem_closedBall.mp hu)
      _ = R := by simp [R, add_comm]
  have hbound (u : E) (hu : u ∈ Metric.closedBall x0 (1 : ℝ)) : ‖F u‖ ≤ B := by
    calc
      ‖F u‖ ≤ ‖F u - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖u‖ + ‖F 0‖ := by
        simpa using hL u 0 (hnorm u hu) (by simpa using hR)
      _ ≤ L * R + ‖F 0‖ := by gcongr; exact hnorm u hu
      _ = B := rfl
  have hlip : LipschitzOnWith K F (Metric.closedBall x0 (1 : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [dist_eq_norm] using hL u v (hnorm u hu) (hnorm v hv)
  let a : NNReal := 1
  have htime : M * max ((t0 + ε) - t0) (t0 - (t0 - ε)) ≤ a - 0 := by
    have htime' : B * max ((t0 + ε) - t0) (t0 - (t0 - ε)) ≤ 1 := by
      rw [show (t0 + ε) - t0 = ε by ring, show t0 - (t0 - ε) = ε by ring, max_self]
      dsimp [ε]
      field_simp
      nlinarith [hB0]
    simpa [M, a] using htime'
  let pl := IsPicardLindelof.of_time_independent (tmin := t0 - ε) (tmax := t0 + ε)
    (t₀ := ⟨t0, by constructor <;> linarith⟩)
    (a := a) (r := 0) (L := M) (K := K) hbound hlip htime
  obtain ⟨α, hα0, hα⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨ε, hε, α, hα0, fun t ht ↦ ?_⟩
  apply (hα t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
  exact Icc_mem_nhds ht.1 ht.2

/-- Local uniqueness on an interval for vector fields that are Lipschitz on bounded balls. -/
private theorem ode_solution_eqOn_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {a b t0 : ℝ} (ht0 : t0 ∈ Set.Ioo a b) (u v : ℝ → E)
    (hu : ∀ t ∈ Set.Ioo a b, HasDerivAt u (F (u t)) t)
    (hv : ∀ t ∈ Set.Ioo a b, HasDerivAt v (F (v t)) t)
    (huv : u t0 = v t0) : Set.EqOn u v (Set.Ioo a b) := by
  intro t ht
  let A := (a + min t t0) / 2
  let B := (max t t0 + b) / 2
  have hmin : a < min t t0 := lt_min ht.1 ht0.1
  have hmax : max t t0 < b := max_lt ht.2 ht0.2
  have hA : a < A := by
    dsimp [A]
    linarith [hmin]
  have hB : B < b := by
    dsimp [B]
    linarith [hmax]
  have htI : t ∈ Set.Ioo A B := by
    constructor <;> dsimp [A, B]
    · have : A < min t t0 := by dsimp [A]; linarith [hmin]
      exact lt_of_lt_of_le this (min_le_left _ _)
    · have : max t t0 < B := by dsimp [B]; linarith [hmax]
      exact lt_of_le_of_lt (le_max_left _ _) this
  have ht0I : t0 ∈ Set.Ioo A B := by
    constructor <;> dsimp [A, B]
    · have : A < min t t0 := by dsimp [A]; linarith [hmin]
      exact lt_of_lt_of_le this (min_le_right _ _)
    · have : max t t0 < B := by dsimp [B]; linarith [hmax]
      exact lt_of_le_of_lt (le_max_right _ _) this
  have hIcc : Set.Icc A B ⊆ Set.Ioo a b := by
    intro s hs
    exact ⟨lt_of_lt_of_le hA hs.1, lt_of_le_of_lt hs.2 hB⟩
  have huc : ContinuousOn u (Set.Icc A B) :=
    HasDerivAt.continuousOn fun s hs ↦ hu s (hIcc hs)
  have hvc : ContinuousOn v (Set.Icc A B) :=
    HasDerivAt.continuousOn fun s hs ↦ hv s (hIcc hs)
  have hbounded : Bornology.IsBounded (u '' Set.Icc A B ∪ v '' Set.Icc A B) :=
    ((isCompact_Icc.image_of_continuousOn huc).isBounded.union
      (isCompact_Icc.image_of_continuousOn hvc).isBounded)
  obtain ⟨R, hR⟩ := hbounded.subset_closedBall 0
  obtain ⟨L, hL0, hL⟩ := hF R (by
    have hmem : u t0 ∈ Metric.closedBall (0 : E) R := hR (Or.inl
      ⟨t0, Set.Ioo_subset_Icc_self ht0I, rfl⟩)
    exact le_trans (norm_nonneg _) (by simpa using (Metric.mem_closedBall.mp hmem)))
  let K : NNReal := ⟨L, hL0⟩
  have hLip : ∀ s ∈ Set.Ioo A B, LipschitzOnWith K F (Metric.closedBall (0 : E) R) := by
    intro s hs
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm_sub] using hL x y (by simpa using Metric.mem_closedBall.mp hx)
      (by simpa using Metric.mem_closedBall.mp hy)
  apply ODE_solution_unique_of_mem_Ioo hLip ht0I
  · intro s hs
    refine ⟨hu s (hIcc (Set.Ioo_subset_Icc_self hs)), ?_⟩
    apply hR
    exact Or.inl ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩
  · intro s hs
    refine ⟨hv s (hIcc (Set.Ioo_subset_Icc_self hs)), ?_⟩
    apply hR
    exact Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩
  · exact huv
  · exact htI

/-- The partially ordered objects used in the Zorn argument below. -/
private structure PointedSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y0 : E) where
  dom : Set ℝ
  curve : ℝ → E
  open_dom : IsOpen dom
  preconnected_dom : IsPreconnected dom
  zero_mem : 0 ∈ dom
  initial : curve 0 = y0
  ode : ∀ t ∈ dom, HasDerivAt curve (F (curve t)) t

private instance pointedSolutionPreorder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (y0 : E) : Preorder (PointedSolution F y0) where
  le p q := p.dom ⊆ q.dom ∧ Set.EqOn p.curve q.curve p.dom
  le_refl p := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact ht
    · intro t ht
      rfl
  le_trans p q r hpq hqr := by
    refine ⟨hpq.1.trans hqr.1, ?_⟩
    intro t ht
    exact (hpq.2 ht).trans (hqr.2 (hpq.1 ht))

/-- An open connected subset of the real line contains one open interval around
two of its points. -/
private theorem open_preconnected_segment_thickening {I : Set ℝ}
    (hopen : IsOpen I) (hconn : IsPreconnected I) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) :
    ∃ A B : ℝ, u ∈ Set.Ioo A B ∧ v ∈ Set.Ioo A B ∧ Set.Ioo A B ⊆ I := by
  let lo := min u v
  let hi := max u v
  have hlo : lo ∈ I := by
    rcases le_total u v with huv | hvu
    · simpa [lo, min_eq_left huv] using hu
    · simpa [lo, min_eq_right hvu] using hv
  have hhi : hi ∈ I := by
    rcases le_total u v with huv | hvu
    · simpa [hi, max_eq_right huv] using hv
    · simpa [hi, max_eq_left hvu] using hu
  obtain ⟨δ, hδ, hδsub⟩ := (Metric.mem_nhds_iff.1 (hopen.mem_nhds hlo))
  obtain ⟨η, hη, hηsub⟩ := (Metric.mem_nhds_iff.1 (hopen.mem_nhds hhi))
  refine ⟨lo - δ / 2, hi + η / 2, ?_, ?_, ?_⟩
  · constructor <;> dsimp [lo, hi] <;> linarith [min_le_left u v, le_max_left u v]
  · constructor <;> dsimp [lo, hi] <;> linarith [min_le_right u v, le_max_right u v]
  · have hA : lo - δ / 2 ∈ I := hδsub (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [sub_sub_cancel_left, abs_of_nonpos (by linarith)]
      linarith)
    have hB : hi + η / 2 ∈ I := hηsub (by
      rw [Metric.mem_ball, Real.dist_eq]
      rw [add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    intro t ht
    exact hconn.ordConnected.out hA hB ⟨ht.1.le, ht.2.le⟩

private theorem pointedSolution_eqOn_inter
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) (p q : PointedSolution F y0) :
    Set.EqOn p.curve q.curve (p.dom ∩ q.dom) := by
  intro t ht
  obtain ⟨A, B, h0, htI, hsub⟩ := open_preconnected_segment_thickening
    (p.open_dom.inter q.open_dom)
    (Set.OrdConnected.isPreconnected
      (p.preconnected_dom.ordConnected.inter q.preconnected_dom.ordConnected))
    ⟨p.zero_mem, q.zero_mem⟩ ht
  exact (ode_solution_eqOn_Ioo F hF h0 p.curve q.curve
    (fun s hs => p.ode s (hsub hs).1)
    (fun s hs => q.ode s (hsub hs).2)
    (p.initial.trans q.initial.symm)) htI

private theorem pointedSolution_binary_upperBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) (p q : PointedSolution F y0) :
    ∃ r : PointedSolution F y0, p ≤ r ∧ q ≤ r := by
  classical
  let D : Set ℝ := p.dom ∪ q.dom
  let curve : ℝ → E := fun t => if t ∈ p.dom then p.curve t else q.curve t
  have hcurvep : ∀ t ∈ p.dom, curve t = p.curve t := by
    intro t ht
    simp [curve, ht]
  have hcurveq : ∀ t ∈ q.dom, curve t = q.curve t := by
    intro t ht
    by_cases htp : t ∈ p.dom
    · rw [show curve t = p.curve t by simp [curve, htp]]
      exact pointedSolution_eqOn_inter F hF y0 p q ⟨htp, ht⟩
    · simp [curve, htp]
  refine ⟨{ dom := D
            curve := curve
            open_dom := p.open_dom.union q.open_dom
            preconnected_dom := IsPreconnected.union 0 p.zero_mem q.zero_mem
              p.preconnected_dom q.preconnected_dom
            zero_mem := Or.inl p.zero_mem
            initial := (hcurvep 0 p.zero_mem).trans p.initial
            ode := ?_ }, ?_, ?_⟩
  · intro t ht
    rcases ht with htp | htq
    · have heq : curve =ᶠ[nhds t] p.curve := by
        filter_upwards [p.open_dom.mem_nhds htp] with s hs
        exact hcurvep s hs
      have hval : curve t = p.curve t := hcurvep t htp
      simpa [hval] using (p.ode t htp).congr_of_eventuallyEq heq
    · have heq : curve =ᶠ[nhds t] q.curve := by
        filter_upwards [q.open_dom.mem_nhds htq] with s hs
        exact hcurveq s hs
      have hval : curve t = q.curve t := hcurveq t htq
      simpa [hval] using (q.ode t htq).congr_of_eventuallyEq heq
  · refine ⟨Set.subset_union_left, ?_⟩
    intro t ht
    exact (hcurvep t ht).symm
  · refine ⟨Set.subset_union_right, ?_⟩
    intro t ht
    exact (hcurveq t ht).symm

private theorem pointedSolution_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) : Nonempty (PointedSolution F y0) := by
  obtain ⟨ε, hε, α, hα0, hα⟩ :=
    local_autonomous_solution_of_radial_lipschitz F hF 0 y0
  let p : PointedSolution F y0 :=
    { dom := Set.Ioo (-ε) ε
      curve := α
      open_dom := isOpen_Ioo
      preconnected_dom := isPreconnected_Ioo
      zero_mem := by constructor <;> linarith
      initial := hα0
      ode := by
        intro t ht
        simpa using hα t (by simpa using ht) }
  exact ⟨p⟩

/- The next lemma is the Zorn upper-bound construction.  Its union curve is
defined by choosing a member of the chain containing the time; the local
eventual equality with that member transfers `HasDerivAt`. -/
private theorem pointedSolution_chain_upperBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) (C : Set (PointedSolution F y0)) :
    IsChain (· ≤ ·) C → ∃ ub : PointedSolution F y0, ∀ p ∈ C, p ≤ ub := by
  intro hC
  by_cases hne : C.Nonempty
  · let D : Set ℝ := ⋃ p ∈ C, p.dom
    have hDopen : IsOpen D := by
      dsimp [D]
      apply isOpen_biUnion
      intro p hp
      exact p.open_dom
    have hDzero : 0 ∈ D := by
      obtain ⟨p, hp⟩ := hne
      exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, p.zero_mem⟩⟩
    classical
    have hmemD : ∀ t : ℝ, t ∈ D → ∃ p : PointedSolution F y0, p ∈ C ∧ t ∈ p.dom := by
      intro t ht
      rcases Set.mem_iUnion.mp ht with ⟨p, ht⟩
      rcases Set.mem_iUnion.mp ht with ⟨hp, hpt⟩
      exact ⟨p, hp, hpt⟩
    let pick : ∀ x : {t : ℝ // t ∈ D}, PointedSolution F y0 :=
      fun x => Classical.choose (hmemD x.1 x.2)
    have hpick : ∀ x : {t : ℝ // t ∈ D}, pick x ∈ C ∧ x.1 ∈ (pick x).dom := by
      intro x
      exact Classical.choose_spec (hmemD x.1 x.2)
    let curve : ℝ → E := fun t => if ht : t ∈ D then (pick ⟨t, ht⟩).curve t else 0
    have hcurve : ∀ p ∈ C, ∀ t ∈ p.dom, curve t = p.curve t := by
      intro p hp t ht
      have hDt : t ∈ D := Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, ht⟩⟩
      let q : PointedSolution F y0 := pick ⟨t, hDt⟩
      have hq : q ∈ C := (hpick ⟨t, hDt⟩).1
      have hqt : t ∈ q.dom := (hpick ⟨t, hDt⟩).2
      rw [show curve t = q.curve t by simp [curve, q, hDt]]
      by_cases hpqeq : p = q
      · subst p
        rfl
      · rcases hC hp hq hpqeq with hpq | hqp
        · exact (hpq.2 ht).symm
        · exact hqp.2 hqt
    have hDconn : IsPreconnected D := by
      let S : Set (Set ℝ) := {s | ∃ p ∈ C, s = p.dom}
      have hDS : D = ⋃₀ S := by
        ext t
        constructor
        · intro ht
          rcases Set.mem_iUnion.mp ht with ⟨p, ht⟩
          rcases Set.mem_iUnion.mp ht with ⟨hp, hpt⟩
          exact Set.mem_sUnion.mpr ⟨p.dom, ⟨p, hp, rfl⟩, hpt⟩
        · intro ht
          rcases Set.mem_sUnion.mp ht with ⟨s, ⟨p, hp, rfl⟩, hpt⟩
          exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, hpt⟩⟩
      rw [hDS]
      apply isPreconnected_sUnion 0 S
      · intro s hs
        rcases hs with ⟨p, hp, rfl⟩
        exact p.zero_mem
      · intro s hs
        rcases hs with ⟨p, hp, rfl⟩
        exact p.preconnected_dom
    refine ⟨{ dom := D
              curve := curve
              open_dom := hDopen
              preconnected_dom := hDconn
              zero_mem := hDzero
              initial := ?_
              ode := ?_ }, ?_⟩
    · obtain ⟨p, hp⟩ := hne
      exact (hcurve p hp 0 p.zero_mem).trans p.initial
    · intro t ht
      obtain ⟨p, hp, hpt⟩ := hmemD t ht
      have heq : curve =ᶠ[nhds t] p.curve := by
        filter_upwards [p.open_dom.mem_nhds hpt] with s hs
        exact hcurve p hp s hs
      have hval : curve t = p.curve t := by
        exact Filter.EventuallyEq.eq_of_nhds heq
      simpa [hval] using (p.ode t hpt).congr_of_eventuallyEq heq
    · intro p hp
      refine ⟨?_, ?_⟩
      · intro t ht
        exact Set.mem_iUnion.2 ⟨p, Set.mem_iUnion.2 ⟨hp, ht⟩⟩
      · intro t ht
        exact (hcurve p hp t ht).symm
  · obtain ⟨p⟩ := pointedSolution_nonempty F hF y0
    exact ⟨p, fun q hq => False.elim (hne ⟨q, hq⟩)⟩

/-- A connected pointed domain contains every positive time before a positive
frontier point, once all of its points have been shown to lie to the left. -/
private theorem pointedSolution_Ioo_subset_of_positive_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {y0 : E} (p : PointedSolution F y0) {b : ℝ}
    (hbfront : b ∈ frontier p.dom) (hbpos : 0 < b)
    (hleft : ∀ t ∈ p.dom, t < b) : Set.Ioo 0 b ⊆ p.dom := by
  intro s hs
  obtain ⟨t, ht, hdist⟩ := Metric.mem_closure_iff.mp
    (frontier_subset_closure hbfront) (b - s) (by linarith [hs.2])
  have htb : t < b := hleft t ht
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
  have hst : s < t := by linarith
  exact p.preconnected_dom.Icc_subset p.zero_mem ht
    ⟨le_of_lt hs.1, le_of_lt hst⟩

/-- A radial Lipschitz bound and a bounded solution range give a uniform bound
for the autonomous vector field before the endpoint. -/
private theorem pointedSolution_speed_bound_before_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {y0 : E} (p : PointedSolution F y0) {b R : ℝ}
    (hdom : Set.Ioo 0 b ⊆ p.dom)
    (hball : ∀ t ∈ p.dom, ‖p.curve t‖ ≤ R) (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Ioo 0 b, ‖F (p.curve t)‖ ≤ B := by
  obtain ⟨L, hL0, hL⟩ := hF R hR
  let B : ℝ := L * R + ‖F 0‖
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro t ht
  have hnorm : ‖p.curve t‖ ≤ R := hball t (hdom ht)
  calc
    ‖F (p.curve t)‖ ≤ ‖F (p.curve t) - F 0‖ + ‖F 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ L * ‖p.curve t‖ + ‖F 0‖ := by
      gcongr
      simpa using hL (p.curve t) 0 hnorm (by simpa using hR)
    _ ≤ L * R + ‖F 0‖ := by gcongr
    _ = B := rfl

/-- The standard displacement estimate for a solution having uniformly bounded
speed on an interval. -/
private theorem norm_sub_le_of_ode_speed_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {f : ℝ → E} {s t b M : ℝ}
    (hst : 0 < s) (hst' : s ≤ t) (ht : t < b)
    (hderiv : ∀ r ∈ Set.Ioo 0 b, HasDerivAt f (F (f r)) r)
    (hspeed : ∀ r ∈ Set.Ioo 0 b, ‖F (f r)‖ ≤ M) :
    ‖f t - f s‖ ≤ M * (t - s) := by
  have hcont : ContinuousOn f (Set.Icc s t) := by
    intro r hr
    exact (hderiv r ⟨lt_of_lt_of_le hst hr.1, lt_of_le_of_lt hr.2 ht⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo s t) := by
    intro r hr
    exact (hderiv r ⟨lt_trans hst hr.1, lt_trans hr.2 ht⟩).differentiableAt.differentiableWithinAt
  have hbound : ∀ᵐ r : ℝ, r ∈ Set.Ioo s t → ‖deriv f r‖ ≤ M := by
    filter_upwards [] with r hr
    simpa [(hderiv r ⟨lt_trans hst hr.1, lt_trans hr.2 ht⟩).deriv] using
      hspeed r ⟨lt_trans hst hr.1, lt_trans hr.2 ht⟩
  calc
    ‖f t - f s‖ ≤ ∫ r in s..t, M :=
      norm_sub_le_integral_of_norm_deriv_le_of_le hst' hcont hdiff hbound
        (intervalIntegrable_const)
    _ = M * (t - s) := by simp [mul_comm]

/-- A solution with uniformly bounded speed has a limit at a finite right
endpoint.  The proof uses the metric Cauchy criterion on the left-neighbourhood
filter. -/
private theorem tendsto_of_ode_speed_bound_nhdsLT
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {f : ℝ → E} {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt f (F (f t)) t)
    (hspeed : ∀ t ∈ Set.Ioo 0 b, ‖F (f t)‖ ≤ M) :
    ∃ x : E, Filter.Tendsto f (nhdsWithin b (Set.Iio b)) (nhds x) := by
  have hne : (nhdsWithin b (Set.Iio b)).NeBot := by
    rw [nhdsWithin_neBot]
    intro u hu
    have hclosure : b ∈ closure (Set.Iio b : Set ℝ) := by
      rw [closure_Iio (α := ℝ) b]
      exact (show b ≤ b from le_rfl)
    exact mem_closure_iff_nhds.mp hclosure u hu
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨hne.map f, ?_⟩
  intro ε hε
  let δ : ℝ := min (b / 2) (ε / (M + 1))
  have hden : 0 < M + 1 := by linarith
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min (by linarith) (div_pos hε hden)
  have hδb : δ ≤ b / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (M + 1) := min_le_right _ _
  have hMδ : M * δ < ε := by
    calc
      M * δ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hδε hM
      _ = (M * ε) / (M + 1) := by ring
      _ < ε := (div_lt_iff₀ hden).2 (by nlinarith)
  let U : Set ℝ := Set.Ioo (b - δ) b
  have hU : U ∈ nhdsWithin b (Set.Iio b) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Ioi (b - δ), Ioi_mem_nhds (by linarith), ?_⟩
    intro t ht
    exact ⟨ht.1, ht.2⟩
  refine ⟨f '' U, ?_, ?_⟩
  · rw [Filter.mem_map]
    exact Filter.mem_of_superset hU (fun t ht => ⟨t, ht, rfl⟩)
  · intro x hx y hy
    rcases hx with ⟨x, hx, rfl⟩
    rcases hy with ⟨y, hy, rfl⟩
    rcases le_total x y with hxy | hyx
    · have hx0 : 0 < x := by
        dsimp [U] at hx
        linarith [hδb, hb, hx.1]
      have hxyδ : y - x < δ := by dsimp [U] at hx hy; linarith [hx.1, hy.2]
      calc
        dist (f x) (f y) = ‖f y - f x‖ := by rw [dist_eq_norm_sub, norm_sub_rev]
        _ ≤ M * (y - x) := norm_sub_le_of_ode_speed_bound hx0 hxy hy.2 hderiv hspeed
        _ ≤ M * δ := mul_le_mul_of_nonneg_left (le_of_lt hxyδ) hM
        _ < ε := hMδ
    · have hy0 : 0 < y := by
        dsimp [U] at hy
        linarith [hδb, hb, hy.1]
      have hyxδ : x - y < δ := by dsimp [U] at hx hy; linarith [hy.1, hx.2]
      calc
        dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm_sub _ _
        _ ≤ M * (x - y) := norm_sub_le_of_ode_speed_bound hy0 hyx hx.2 hderiv hspeed
        _ ≤ M * δ := mul_le_mul_of_nonneg_left (le_of_lt hyxδ) hM
        _ < ε := hMδ

/-- The remaining continuation step: a bounded trajectory cannot end at a
positive finite frontier point.  The preliminary order/topology reduction is
kept here so that the analytic Cauchy-and-pasting argument has a focused goal. -/
private theorem bounded_endpoint_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) (p : PointedSolution F y0) {b : ℝ}
    (hbfront : b ∈ frontier p.dom) (hbpos : 0 < b)
    (hbounded : Bornology.IsBounded (p.curve '' (p.dom ∩ Set.Iio b))) :
    ∃ q : PointedSolution F y0, p ≤ q ∧ ¬ q.dom ⊆ p.dom := by
  have hbnot : b ∉ p.dom := by
    intro hb
    have : b ∈ p.dom ∩ frontier p.dom := ⟨hb, hbfront⟩
    rw [p.open_dom.inter_frontier_eq] at this
    exact this
  have hleft : ∀ t ∈ p.dom, t < b := by
    intro t ht
    by_contra htb
    apply hbnot
    exact p.preconnected_dom.Icc_subset p.zero_mem ht
      ⟨le_of_lt hbpos, le_of_not_gt htb⟩
  have hdom : Set.Ioo 0 b ⊆ p.dom :=
    pointedSolution_Ioo_subset_of_positive_frontier p hbfront hbpos hleft
  have hinter : p.dom ∩ Set.Iio b = p.dom := by
    ext t
    constructor
    · exact fun ht => ht.1
    · intro ht
      exact ⟨ht, hleft t ht⟩
  have hbounded' : Bornology.IsBounded (p.curve '' p.dom) := by
    rw [← hinter]
    exact hbounded
  obtain ⟨R, hRball⟩ := hbounded'.subset_closedBall 0
  have hball : ∀ t ∈ p.dom, ‖p.curve t‖ ≤ R := by
    intro t ht
    simpa [dist_zero_right] using Metric.mem_closedBall.mp (hRball ⟨t, ht, rfl⟩)
  have hR : 0 ≤ R := by
    exact le_trans (norm_nonneg (p.curve 0)) (hball 0 p.zero_mem)
  obtain ⟨B, hB0, hspeed⟩ :=
    pointedSolution_speed_bound_before_frontier F hF p hdom hball hR
  have hderiv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt p.curve (F (p.curve t)) t := by
    intro t ht
    exact p.ode t (hdom ht)
  have hdisplacement : ∀ ⦃s t : ℝ⦄, 0 < s → s ≤ t → t < b →
      ‖p.curve t - p.curve s‖ ≤ B * (t - s) := by
    intro s t hs hst ht
    exact norm_sub_le_of_ode_speed_bound hs hst ht hderiv hspeed
  obtain ⟨yStar, hyStar⟩ :=
    tendsto_of_ode_speed_bound_nhdsLT hbpos hB0 hderiv hspeed
  obtain ⟨ε, hε, α, hαb, hα⟩ :=
    local_autonomous_solution_of_radial_lipschitz F hF b yStar
  let ρ : ℝ := min (ε / 2) (b / 2)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by linarith) (by linarith)
  have hρeps : ρ < ε := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρb : ρ < b := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- It remains to use `hyStar` and backward Grönwall uniqueness to identify
  -- `p.curve` with `α` on `(b - ρ, b)`, then paste the two derivative germs.
  have hode_eq :
      ∀ (T ε₀ : ℝ) (u v : ℝ → E) (l : E),
        0 < ε₀ →
        (∀ s ∈ Set.Ioo (T - ε₀) T, HasDerivAt u (F (u s)) s) →
        (∀ s ∈ Set.Ioo (T - ε₀) (T + ε₀), HasDerivAt v (F (v s)) s) →
        Filter.Tendsto u (nhdsWithin T (Set.Iio T)) (nhds l) →
        v T = l →
        ∃ r : ℝ, 0 < r ∧ r < ε₀ ∧ Set.EqOn u v (Set.Ioo (T - r) T) := by
    intro T ε₀ u v l hε₀ hu hv hulim hvT
    let Rl : ℝ := ‖l‖ + 1
    have hRl : 0 ≤ Rl := by
      dsimp [Rl]
      positivity
    obtain ⟨L, hL0, hL⟩ := hF Rl hRl
    let U : Set E := Metric.closedBall (0 : E) Rl
    have hU : U ∈ nhds l := by
      rw [Metric.mem_nhds_iff]
      refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
      intro x hx
      have hx' : dist x l < (1 : ℝ) / 2 := Metric.mem_ball.mp hx
      have hnorm : ‖x‖ ≤ Rl := by
        calc
          ‖x‖ ≤ ‖x - l‖ + ‖l‖ := norm_le_norm_sub_add _ _
          _ = dist x l + ‖l‖ := by rw [dist_eq_norm]
          _ ≤ (1 : ℝ) / 2 + ‖l‖ := by linarith
          _ ≤ Rl := by dsimp [Rl]; linarith
      simpa [U, dist_zero_right] using hnorm
    let K : NNReal := ⟨L, hL0⟩
    have hLipU : LipschitzOnWith K F U := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_eq_norm] using hL x y
        (by simpa [U] using Metric.mem_closedBall.mp hx)
        (by simpa [U] using Metric.mem_closedBall.mp hy)
    rcases Metric.mem_nhds_iff.mp hU with ⟨r₀, hr₀, hr₀U⟩
    have huU : ∀ᶠ s in nhdsWithin T (Set.Iio T),
        u s ∈ Metric.ball l r₀ :=
      hulim.eventually (Metric.ball_mem_nhds l hr₀)
    change {s | u s ∈ Metric.ball l r₀} ∈ nhdsWithin T (Set.Iio T) at huU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at huU
    rcases huU with ⟨V, hV, hVsub⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨δu, hδu, hδuV⟩
    have hu_mem (s : ℝ) (hs : T - δu < s) (hsT : s < T) : u s ∈ U := by
      apply hr₀U
      apply hVsub
      constructor
      · apply hδuV
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · exact hsT
    have hvcont : ContinuousAt v T :=
      (hv T ⟨by linarith, by linarith⟩).continuousAt
    have hvU : ∀ᶠ s in nhds T, v s ∈ Metric.ball l r₀ := by
      rw [← hvT]
      exact hvcont.eventually (Metric.ball_mem_nhds _ hr₀)
    rcases Metric.mem_nhds_iff.mp hvU with ⟨δv, hδv, hδvsub⟩
    have hv_mem (s : ℝ) (hs : |s - T| < δv) : v s ∈ U := by
      exact hr₀U (hδvsub (by simpa [Metric.mem_ball, Real.dist_eq] using hs))
    let r : ℝ := min (ε₀ / 2) (min (δu / 2) (δv / 2))
    have hr : 0 < r := by
      dsimp [r]
      exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hrε : r < ε₀ := by
      have : r ≤ ε₀ / 2 := min_le_left _ _
      linarith
    have hru : r < δu := by
      have : r ≤ δu / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    have hrv : r < δv := by
      have : r ≤ δv / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith
    let uT : ℝ → E := fun s => if s = T then l else u s
    have huTcont : ContinuousOn uT (Set.Icc (T - r) T) := by
      intro s hs
      by_cases hsT : s = T
      · subst s
        have hconst : Filter.Tendsto (fun _ : ℝ => l)
            (nhdsWithin T (Set.Icc (T - r) T ∩ {x : ℝ | x = T})) (nhds l) :=
          tendsto_const_nhds.mono_left nhdsWithin_le_nhds
        have hu' : Filter.Tendsto u
            (nhdsWithin T (Set.Icc (T - r) T ∩ {x : ℝ | ¬ x = T})) (nhds l) := by
          apply tendsto_nhdsWithin_mono_left _ hulim
          intro z hz
          exact lt_of_le_of_ne hz.1.2 hz.2
        simpa only [ContinuousWithinAt, uT, if_pos] using
          (Filter.Tendsto.if_nhdsWithin (p := fun x : ℝ => x = T) hconst hu')
      · have hslt : s < T := lt_of_le_of_ne hs.2 hsT
        refine ContinuousWithinAt.congr_of_eventuallyEq
          ((hu s ⟨by linarith [hrε, hs.1], hslt⟩).continuousAt.continuousWithinAt) ?_ ?_
        · filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds
              (Iio_mem_nhds hslt)] with z hz
          simp [uT, ne_of_lt hz]
        · simp [uT, hsT]
    have hvcont' : ContinuousOn v (Set.Icc (T - r) T) := by
      apply HasDerivAt.continuousOn
      intro s hs
      exact hv s ⟨by linarith [hrε, hs.1], by linarith [hs.2]⟩
    have huTder : ∀ s ∈ Set.Ioc (T - r) T,
        HasDerivWithinAt uT (F (uT s)) (Set.Iic s) s := by
      intro s hs
      rcases hs with ⟨hslo, hsle⟩
      by_cases hsT : s = T
      · subst s
        have hdiff : DifferentiableOn ℝ uT (Set.Ioo (T - r) T) := by
          intro x hx
          have heq : uT =ᶠ[nhds x] u := by
            filter_upwards [Iio_mem_nhds hx.2] with z hz
            change z < T at hz
            simp [uT, ne_of_lt hz]
          have hder := (hu x ⟨by linarith [hrε, hx.1], hx.2⟩).congr_of_eventuallyEq heq
          exact hder.differentiableAt.differentiableWithinAt
        have hlim : ContinuousWithinAt uT (Set.Ioo (T - r) T) T :=
          (huTcont T ⟨by linarith [hr], le_rfl⟩).mono Set.Ioo_subset_Icc_self
        have hFcont : ContinuousAt F l :=
          (hLipU.continuousOn l (mem_of_mem_nhds hU)).continuousAt hU
        have hderiv_eq : (fun x => deriv uT x) =ᶠ[nhdsWithin T (Set.Iio T)]
            fun x => F (u x) := by
          filter_upwards [Ioo_mem_nhdsLT (a := T - r) (b := T) (by linarith [hr])] with x hx
          have heq : uT =ᶠ[nhds x] u := by
            filter_upwards [Iio_mem_nhds hx.2] with z hz
            change z < T at hz
            simp [uT, ne_of_lt hz]
          rw [heq.deriv_eq]
          exact (hu x ⟨by linarith [hrε, hx.1], hx.2⟩).deriv
        have hderiv_lim : Filter.Tendsto (fun x => deriv uT x)
            (nhdsWithin T (Set.Iio T)) (nhds (F l)) := by
          exact (hFcont.tendsto.comp hulim).congr' hderiv_eq.symm
        simpa [uT] using hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hlim
          (Ioo_mem_nhdsLT (a := T - r) (b := T) (by linarith [hr])) hderiv_lim
      · have hslt : s < T := lt_of_le_of_ne hsle hsT
        have heq : uT =ᶠ[nhds s] u := by
          filter_upwards [Iio_mem_nhds hslt] with z hz
          change z < T at hz
          simp [uT, ne_of_lt hz]
        simpa [uT, ne_of_lt hslt] using
          ((hu s ⟨by linarith [hrε], hslt⟩).congr_of_eventuallyEq heq).hasDerivWithinAt
            (s := Set.Iic s)
    have hvder : ∀ s ∈ Set.Ioc (T - r) T,
        HasDerivWithinAt v (F (v s)) (Set.Iic s) s := by
      intro s hs
      exact (hv s ⟨by linarith [hrε, hs.1], by linarith [hs.2]⟩).hasDerivWithinAt
    have huTrange : ∀ s ∈ Set.Ioc (T - r) T, uT s ∈ U := by
      intro s hs
      rcases hs with ⟨hslo, hsle⟩
      rcases lt_or_eq_of_le hsle with hsT | rfl
      · rw [show uT s = u s by simp [uT, ne_of_lt hsT]]
        exact hu_mem s (by linarith [hru, hslo]) hsT
      · simp [uT, mem_of_mem_nhds hU]
    have hvrange : ∀ s ∈ Set.Ioc (T - r) T, v s ∈ U := by
      intro s hs
      rcases hs with ⟨hslo, hsle⟩
      apply hv_mem s
      rw [abs_of_nonpos (by linarith)]
      linarith [hrv, hslo]
    have heq := ODE_solution_unique_of_mem_Icc_left (fun _ _ => hLipU)
      huTcont huTder huTrange hvcont' hvder hvrange (by simp [uT, hvT])
    refine ⟨r, hr, hrε, ?_⟩
    intro s hs
    have hs' : s ∈ Set.Icc (T - r) T := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have h := heq hs'
    simpa [uT, ne_of_lt hs.2] using h
  obtain ⟨ρ', hρ', hρ'ρ, hEq⟩ := hode_eq b ρ p.curve α yStar hρ
    (fun t ht => hderiv t ⟨by linarith [hρb, ht.1], ht.2⟩)
    (fun t ht => hα t ⟨by linarith [hρeps, ht.1], by linarith [hρeps, ht.2]⟩)
    hyStar hαb
  have hρ'b : ρ' < b := lt_trans hρ'ρ hρb
  let I : Set ℝ := Set.Ioo (b - ρ') (b + ρ')
  have hIopen : IsOpen I := by
    dsimp [I]
    exact isOpen_Ioo
  have hc : b - ρ' / 2 ∈ p.dom := by
    apply hdom
    constructor <;> linarith [hρ', hρ'b]
  have hcI : b - ρ' / 2 ∈ I := by
    dsimp [I]
    constructor <;> linarith [hρ']
  have hEq' : Set.EqOn p.curve α (p.dom ∩ I) := by
    intro t ht
    apply hEq
    exact ⟨ht.2.1, hleft t ht.1⟩
  classical
  let D : Set ℝ := p.dom ∪ I
  let curve : ℝ → E := fun t => if t ∈ p.dom then p.curve t else α t
  have hcurvep : ∀ t ∈ p.dom, curve t = p.curve t := by
    intro t ht
    simp [curve, ht]
  have hcurveα : ∀ t ∈ I, curve t = α t := by
    intro t ht
    by_cases htp : t ∈ p.dom
    · rw [show curve t = p.curve t by simp [curve, htp]]
      exact hEq' ⟨htp, ht⟩
    · simp [curve, htp]
  let q : PointedSolution F y0 :=
    { dom := D
      curve := curve
      open_dom := p.open_dom.union hIopen
      preconnected_dom := IsPreconnected.union (b - ρ' / 2) hc hcI
        p.preconnected_dom isPreconnected_Ioo
      zero_mem := Or.inl p.zero_mem
      initial := (hcurvep 0 p.zero_mem).trans p.initial
      ode := by
        intro t ht
        rcases ht with htp | htI
        · have heq : curve =ᶠ[nhds t] p.curve := by
            filter_upwards [p.open_dom.mem_nhds htp] with s hs
            exact hcurvep s hs
          have hval : curve t = p.curve t := hcurvep t htp
          simpa [hval] using (p.ode t htp).congr_of_eventuallyEq heq
        · have heq : curve =ᶠ[nhds t] α := by
            filter_upwards [hIopen.mem_nhds htI] with s hs
            exact hcurveα s hs
          have hval : curve t = α t := hcurveα t htI
          have htα : t ∈ Set.Ioo (b - ε) (b + ε) := by
            dsimp [I] at htI
            constructor <;> linarith [hρ'ρ, hρeps, htI.1, htI.2]
          simpa [hval] using (hα t htα).congr_of_eventuallyEq heq }
  refine ⟨q, ?_, ?_⟩
  · change p.dom ⊆ D ∧ Set.EqOn p.curve curve p.dom
    refine ⟨Set.subset_union_left, ?_⟩
    intro t ht
    exact (hcurvep t ht).symm
  · intro hsub
    have hd : b + ρ' / 2 ∈ q.dom := by
      change b + ρ' / 2 ∈ D
      right
      dsimp [I]
      constructor <;> linarith [hρ']
    have hnot : b + ρ' / 2 ∉ p.dom := by
      intro hp
      have hlt := hleft (b + ρ' / 2) hp
      linarith [hρ']
    exact hnot (hsub hd)

theorem cauchy_lipschitz_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (y0 : E) : ∃ y : ℝ → E, ∃ I : Set ℝ, IsMaximalODESolution F y0 y I ∧
      (∀ z J, IsMaximalODESolution F y0 z J → Set.EqOn z y I ∧ J = I) ∧
      (∀ b : ℝ, b ∈ frontier I → 0 < b →
        Bornology.IsBounded (y '' (I ∩ Set.Iio b)) → False) := by
  classical
  obtain ⟨m, hm⟩ := zorn_le (fun C hC => by
    rcases pointedSolution_chain_upperBound F hF y0 C hC with ⟨ub, hub⟩
    exact ⟨ub, hub⟩)
  refine ⟨m.curve, m.dom, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact ⟨m.open_dom, m.preconnected_dom, m.zero_mem, m.initial, m.ode⟩
    · intro z J hz hIJ heq
      let q : PointedSolution F y0 :=
        { dom := J
          curve := z
          open_dom := hz.1
          preconnected_dom := hz.2.1
          zero_mem := hz.2.2.1
          initial := hz.2.2.2.1
          ode := hz.2.2.2.2 }
      have hmq : m ≤ q := ⟨hIJ, fun _ ht => (heq ht).symm⟩
      exact (hm hmq).1
  · intro z J hz
    let q : PointedSolution F y0 :=
      { dom := J
        curve := z
        open_dom := hz.1.1
        preconnected_dom := hz.1.2.1
        zero_mem := hz.1.2.2.1
        initial := hz.1.2.2.2.1
        ode := hz.1.2.2.2.2 }
    obtain ⟨r, hmr, hqr⟩ := pointedSolution_binary_upperBound F hF y0 m q
    have hrm : r.dom ⊆ m.dom := (hm hmr).1
    have hrq : r.dom ⊆ q.dom := hz.2 r.curve r.dom
      ⟨r.open_dom, r.preconnected_dom, r.zero_mem, r.initial, r.ode⟩ hqr.1
      (fun t ht => (hqr.2 ht).symm)
    have hmq : m.dom = q.dom := Set.Subset.antisymm
      (fun t ht => hrq (hmr.1 ht))
      (fun t ht => hrm (hqr.1 ht))
    refine ⟨?_, ?_⟩
    · intro t ht
      have htq : t ∈ q.dom := hmq ▸ ht
      exact (pointedSolution_eqOn_inter F hF y0 m q ⟨ht, htq⟩).symm
    · exact hmq.symm
  · intro b hbfront hbpos hbounded
    obtain ⟨q, hmq, hstrict⟩ :=
      bounded_endpoint_extension F hF y0 m hbfront hbpos hbounded
    exact hstrict ((hm hmq).1)
