import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.algo_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.lem_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.thm_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_6

open Set

private theorem zero_operator_enlargement {n : ℕ} (ε : ℝ) (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    enlargement (fun _ => {0}) ε hε x = {0} := by
  ext u
  change (0 ≤ ε ∧ ∀ y v, v ∈ ({0} : Set (EuclideanSpace ℝ (Fin n))) →
    -ε ≤ inner ℝ (u - v) (x - y)) ↔ u ∈ ({0} : Set (EuclideanSpace ℝ (Fin n)))
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hu⟩
    by_contra hne
    have hpos : 0 < inner ℝ u u := real_inner_self_pos.mpr hne
    let t := (ε + 1) / inner ℝ u u
    have ht : t * inner ℝ u u = ε + 1 := div_mul_cancel₀ _ hpos.ne'
    have h := hu (x + t • u) 0 (Set.mem_singleton 0)
    rw [sub_zero, sub_add_cancel_left, inner_neg_right, real_inner_smul_right, ht] at h
    linarith
  · rintro rfl
    refine ⟨hε, ?_⟩
    intro y v hv
    rw [Set.mem_singleton_iff.mp hv, sub_zero, inner_zero_left]
    linarith

private theorem scaled_bregman_partial_eq_singleton_on_zone {n : ℕ}
    (M : InexactBregmanProximalPointMethod n) (k : ℕ)
    (hstep : 0 ≤ M.stepSize k) (hxk : M.x k ∈ M.C0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ M.C0) :
    operatorScale (M.stepSize k) (bregmanPartialSubdifferential M.bregman (M.x k) hxk) z =
      {M.stepSize k • (gradient (fun y ↦ (M.g y).untopD 0) z -
        gradient (fun y ↦ (M.g y).untopD 0) (M.x k))} := by
  ext q
  simp only [operatorScale, Set.mem_setOf_eq, Set.mem_singleton_iff]
  rw [bregmanPartialSubdifferential_eq_singleton M.bregman hz hxk]
  simp [hstep]

private abbrev CounterexampleSpace := EuclideanSpace ℝ (Fin 1)

private noncomputable def quadraticBregman : CounterexampleSpace → WithTop ℝ :=
  fun x => ((‖x‖ ^ 2 / 2 : ℝ) : WithTop ℝ)

private theorem quadratic_value (x : CounterexampleSpace) :
    (quadraticBregman x).untopD 0 = ‖x‖ ^ 2 / 2 := rfl

private theorem quadratic_gradient :
    gradient (fun x => (quadraticBregman x).untopD 0) = id := by
  apply gradient_eq
  intro x
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (1 / 2 : ℝ)
  convert h using 1
  · ext z
    simp [quadratic_value, div_eq_mul_inv, mul_comm]
  · ext z
    simp [InnerProductSpace.toDual_apply_eq_toDualMap_apply]

private theorem quadratic_distance (x y : CounterexampleSpace) :
    bregmanDistance quadraticBregman x y = ‖x - y‖ ^ 2 / 2 := by
  unfold bregmanDistance
  dsimp only
  rw [quadratic_gradient]
  dsimp only [id]
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm y x]
  simp only [quadratic_value]
  ring

private theorem quadratic_is_bregman :
    IsBregmanFunction (Set.univ : Set CounterexampleSpace) Set.univ quadraticBregman := by
  have hstrict : StrictConvexOn ℝ (Set.univ : Set CounterexampleSpace)
      (fun x => ‖x‖ ^ 2 / 2) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ hxy a b ha hb hab
    have hsq : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) 2
    have hb' : b = 1 - a := by linarith
    have hidentity : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
        real_inner_smul_left, real_inner_smul_right, hb']
      ring
    dsimp only
    rw [hidentity]
    simp only [smul_eq_mul]
    nlinarith [mul_pos (mul_pos ha hb) hsq]
  have hsmooth : ContDiff ℝ 1 (fun x : CounterexampleSpace => ‖x‖ ^ 2 / 2) :=
    (contDiff_norm_sq ℝ).div_const 2
  refine ⟨isClosed_univ, convex_univ, by simp, by simp [quadraticBregman],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [quadraticBregman] using hstrict.convexOn.convex_epigraph
  · simpa [quadraticBregman] using hsmooth.contDiffOn
  · simpa [quadraticBregman] using hstrict
  · simpa [quadraticBregman] using hsmooth.continuous
  · intro x _ δ
    refine (Metric.isBounded_iff_subset_closedBall x).2 ⟨2 * |δ| + 1, ?_⟩
    intro y hy
    have hδ : ‖x - y‖ ^ 2 / 2 ≤ δ := by simpa [quadratic_distance] using hy
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    nlinarith [le_abs_self δ, sq_nonneg (‖x - y‖ - 1)]
  · intro y z _ hy
    simpa [quadratic_distance] using
      (((tendsto_const_nhds.sub hy).norm.pow 2).div_const 2 :
        Filter.Tendsto (fun k => ‖z - y k‖ ^ 2 / 2) Filter.atTop _)
  · intro x y z _ _ _ hy hD
    have hsq : Filter.Tendsto (fun k => ‖x k - y k‖ ^ 2) Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun k => 2 * bregmanDistance quadraticBregman (x k) (y k))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using hD.const_mul 2
      convert hmul using 1
      ext k
      rw [quadratic_distance]
      ring
    have hnorm : Filter.Tendsto (fun k => ‖x k - y k‖) Filter.atTop (nhds 0) := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
    have hsub : Filter.Tendsto (fun k => x k - y k) Filter.atTop (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (by simpa using hnorm)
    simpa using hsub.add hy

private def zeroOperator : SetValuedOperator CounterexampleSpace CounterexampleSpace :=
  fun _ => {0}

private theorem zero_normal_cone :
    normalCone (Set.univ : Set CounterexampleSpace) = zeroOperator := by
  ext x u
  rw [Set.mem_normalCone_iff_forall]
  change (_ ∧ _) ↔ u ∈ ({0} : Set CounterexampleSpace)
  simp only [Set.mem_univ, true_and, forall_const, Set.mem_singleton_iff]
  constructor
  · intro h
    have hu := h (x + u)
    rw [add_sub_cancel_left] at hu
    exact (real_inner_self_nonpos.mp hu)
  · rintro rfl
    simp

private theorem zero_is_subdifferential :
    ∃ (f : CounterexampleSpace → WithTop ℝ)
      (hf : Convex ℝ {p : CounterexampleSpace × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)}),
      zeroOperator = extendedSubdifferential f hf := by
  classical
  have h := normalCone_eq_subdifferential_indicator
    (Set.univ : Set CounterexampleSpace) isClosed_univ convex_univ
  exact ⟨_, _, zero_normal_cone.symm.trans h⟩

private theorem zero_is_maximal_monotone : SetValuedOperator.IsMaximalMonotone zeroOperator := by
  constructor
  · intro x y u hu v hv
    have hu0 : u = 0 := Set.mem_singleton_iff.mp hu
    have hv0 : v = 0 := Set.mem_singleton_iff.mp hv
    simp [hu0, hv0]
  · intro T hT hsubset
    rintro ⟨x, u⟩ hu
    have hz : 0 ∈ T (x + u) := hsubset (a := (x + u, 0)) (Set.mem_singleton 0)
    have h := hT u hu 0 hz
    rw [sub_zero, sub_add_cancel_left, inner_neg_right, neg_nonneg] at h
    exact Set.mem_singleton_iff.mpr (real_inner_self_nonpos.mp h)

private theorem zero_domain : zeroOperator.dom = Set.univ := by
  ext x
  simp [SetValuedOperator.dom, zeroOperator]

private theorem quadratic_zero_partial (z : CounterexampleSpace) :
    operatorScale 1 (bregmanPartialSubdifferential quadratic_is_bregman 0 (mem_univ 0)) z =
      {z} := by
  ext u
  simp [operatorScale, bregmanPartialSubdifferential_eq_singleton
    quadratic_is_bregman (mem_univ z) (mem_univ 0), quadratic_gradient]

private theorem zero_quadratic_exact_iff (z : CounterexampleSpace) :
    0 ∈ operatorAdd (operatorAdd zeroOperator (normalCone Set.univ))
      (operatorScale 1 (bregmanPartialSubdifferential quadratic_is_bregman 0 (mem_univ 0))) z
      ↔ z = 0 := by
  have hpartial : operatorScale 1
      (bregmanPartialSubdifferential quadratic_is_bregman 0 (mem_univ 0)) =
        fun z => {z} := funext quadratic_zero_partial
  rw [zero_normal_cone, hpartial]
  simp [operatorAdd, zeroOperator, eq_comm]

private theorem zero_quadratic_inexact_iff (z : CounterexampleSpace) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ∈ operatorAdd (operatorAdd (enlargement zeroOperator ε hε) (normalCone Set.univ))
      (operatorScale 1 (bregmanPartialSubdifferential quadratic_is_bregman 0 (mem_univ 0))) z
      ↔ z = 0 := by
  have h : enlargement zeroOperator ε hε = zeroOperator := by
    funext x
    exact zero_operator_enlargement ε hε x
  rw [h]
  exact zero_quadratic_exact_iff z

private noncomputable def zeroQuadraticMethod : InexactBregmanProximalPointMethod 1 where
  C := Set.univ
  C0 := Set.univ
  V := Set.univ
  T := operatorAdd zeroOperator (normalCone Set.univ)
  hatT := zeroOperator
  g := quadraticBregman
  D := bregmanDistance quadraticBregman
  ε := fun k => (1 / 2 : ℝ) ^ k
  stepSize := fun _ => 1
  x := fun _ => 0
  operator_identity := rfl
  hatT_domain_closed := by
    rw [zero_domain]
    exact isClosed_univ
  C_in_hatT_domain_interior := by simp [zero_domain]
  V_closed := isClosed_univ
  V_convex := convex_univ
  hatT_maximal_monotone := zero_is_maximal_monotone
  bregman := quadratic_is_bregman
  distance_eq := rfl
  zone_nonempty := ⟨0, mem_univ _, mem_univ _⟩
  solution_exists := by
    refine ⟨0, mem_univ _, 0, ?_, by simp⟩
    rw [zero_normal_cone]
    exact ⟨0, mem_singleton _, 0, mem_singleton _, by simp⟩
  coercivity := by
    left
    unfold IsZoneCoerciveBregmanFunction IsZoneCoerciveBregman
    rw [quadratic_gradient]
    exact fun y => ⟨y, mem_univ _, rfl⟩
  stepSize_lower := ⟨1, zero_lt_one, fun _ => le_rfl⟩
  stepSize_upper := ⟨1, fun _ => le_rfl⟩
  initial := ⟨mem_univ _, mem_univ _⟩
  summable_error := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  positive_error := fun _ => by positivity
  in_zone := fun _ => mem_univ _
  proximal_step := fun k => (zero_quadratic_inexact_iff 0 _ (by positivity)).2 rfl

/-- The zero subdifferential and quadratic Bregman function give a constant
trajectory whose relaxed subproblem has only the exact zero. -/
private theorem zero_subdifferential_neighborhood_counterexample :
    ∃ M : InexactBregmanProximalPointMethod 1,
      M.V = {x | (0 : CounterexampleSpace →ₗ[ℝ] CounterexampleSpace) x = 0} ∧
      (∃ (f : CounterexampleSpace → WithTop ℝ)
        (hf : Convex ℝ {p : CounterexampleSpace × ℝ | f p.1 ≤ (p.2 : WithTop ℝ)}),
        M.hatT = extendedSubdifferential f hf) ∧
      0 ∈ M.C0 ∩ M.V ∧
      ContinuousOn (gradient (fun y => (M.g y).untopD 0)) M.C0 ∧
      (∀ z, 0 ∈ operatorAdd (operatorAdd M.hatT (normalCone M.V))
        (operatorScale (M.stepSize 0)
          (bregmanPartialSubdifferential M.bregman (M.x 0) (M.in_zone 0))) z ↔ z = 0) ∧
      (∀ η > 0, ∃ z ∈ Metric.ball 0 η ∩ M.V,
        0 ∉ operatorAdd
          (operatorAdd (enlargement M.hatT (M.ε 0) (M.positive_error 0).le) (normalCone M.V))
          (operatorScale (M.stepSize 0)
            (bregmanPartialSubdifferential M.bregman (M.x 0) (M.in_zone 0))) z) := by
  refine ⟨zeroQuadraticMethod, by simp [zeroQuadraticMethod], zero_is_subdifferential,
    ⟨mem_univ _, mem_univ _⟩, ?_, zero_quadratic_exact_iff, ?_⟩
  · change ContinuousOn (gradient (fun y => (quadraticBregman y).untopD 0)) Set.univ
    rw [quadratic_gradient]
    exact continuous_id.continuousOn
  · intro η hη
    obtain ⟨v, hv⟩ := exists_ne (0 : CounterexampleSpace)
    have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t := η / (2 * ‖v‖)
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t • v, ⟨?_, mem_univ _⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    · exact fun hz => (smul_ne_zero ht.ne' hv)
        ((zero_quadratic_inexact_iff _ _ (zeroQuadraticMethod.positive_error 0).le).1 hz)

/-- Corollary 4, uniformly monotone cases: a neighborhood of an exact proximal zero consists of inexact proximal zeros. -/
theorem inexact_proximal_neighborhood_corollary {m n : ℕ}
    (M : InexactBregmanProximalPointMethod n) (k : ℕ)
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (hV : M.V = {x | A x = b})
    (halt : (IsUniformlyMonotone M.hatT ∧ IsPointToPointOn M.hatT (interior M.hatT.dom)) ∨
      (IsUniformlyMonotone M.hatT ∧ M.hatT.dom = Set.univ))
    (xhat : EuclideanSpace ℝ (Fin n))
    (hxk : M.x k ∈ M.C0) (hxhatC0 : xhat ∈ M.C0) (hxhatV : xhat ∈ M.V)
    (hgrad_cont : ContinuousOn (gradient (fun y ↦ (M.g y).untopD 0)) M.C0)
    (hexact : 0 ∈ operatorAdd (operatorAdd M.hatT (normalCone M.V))
      (operatorScale (M.stepSize k) (bregmanPartialSubdifferential M.bregman (M.x k) hxk)) xhat) :
    ∃ η > 0, ∀ x ∈ Metric.ball xhat η ∩ M.V,
      0 ∈ operatorAdd
        (operatorAdd (enlargement M.hatT (M.ε k) (M.positive_error k).le) (normalCone M.V))
        (operatorScale (M.stepSize k) (bregmanPartialSubdifferential M.bregman (M.x k) hxk)) x := by
  obtain ⟨lhat, hlhat, hlower⟩ := M.stepSize_lower
  have hstep : 0 ≤ M.stepSize k := le_trans hlhat.le (hlower k)
  let grad := gradient (fun y ↦ (M.g y).untopD 0)
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z => M.stepSize k • (grad z - grad (M.x k))
  have hscaled : ∀ {z : EuclideanSpace ℝ (Fin n)}, z ∈ M.C0 →
      operatorScale (M.stepSize k) (bregmanPartialSubdifferential M.bregman (M.x k) hxk) z =
        {H z} := by
    intro z hz
    simpa [H, grad] using scaled_bregman_partial_eq_singleton_on_zone M k hstep hxk hz
  have hAdj : ∀ x y, inner ℝ (A x) y = inner ℝ x (A.adjoint y) := by
    intro x y
    simpa using (A.adjoint_inner_right x y).symm
  have hnormal : normalCone M.V xhat = Set.range A.adjoint :=
    (affine_normalCone_formula A A.adjoint b M.V hAdj hV xhat).1 hxhatV
  have hsol : -H xhat ∈ operatorAdd M.hatT (fun _ => Set.range A.adjoint) xhat := by
    unfold operatorAdd at hexact ⊢
    rw [hnormal, hscaled hxhatC0] at hexact
    rcases hexact with ⟨s, hs, d, hd, hzero⟩
    rcases hs with ⟨u, hu, w, hw, hsum⟩
    have hd' : d = H xhat := by simpa [H] using hd
    rw [hd'] at hzero
    refine ⟨u, hu, w, hw, ?_⟩
    calc
      -H xhat = s := neg_eq_of_add_eq_zero_left (by simpa using hzero.symm)
      _ = u + w := hsum
  have hC0open : IsOpen M.C0 := by
    rw [M.bregman.zone_eq_interior]
    exact isOpen_interior
  have hC0dom : M.C0 ⊆ M.hatT.dom := by
    intro z hz
    exact interior_subset (M.C_in_hatT_domain_interior
      (interior_subset (by simpa [M.bregman.zone_eq_interior] using hz)))
  have hH : ContinuousOn H M.C0 := (hgrad_cont.sub continuousOn_const).const_smul (M.stepSize k)
  have hlocal_exists : ∃ η > 0, ∀ z ∈ Metric.ball xhat η ∩ M.V,
      -H z ∈ operatorAdd (enlargement M.hatT (M.ε k) (M.positive_error k).le)
        (fun _ => Set.range A.adjoint) z := by
    exact affine_perturbation_enlargement_lemma M.hatT M.C0 M.V
      (Set.range A.adjoint) H A A.adjoint b xhat (M.ε k) (M.positive_error k)
      M.hatT_maximal_monotone hC0open hC0dom hV rfl hAdj halt.symm hH hxhatC0
      ⟨xhat, hxhatC0, hxhatV⟩ hsol
  rcases hlocal_exists with ⟨η0, hη0, hlocal⟩
  obtain ⟨r, hr, hrball⟩ :=
    Metric.mem_nhds_iff.mp (hC0open.mem_nhds hxhatC0)
  refine ⟨min η0 r, lt_min hη0 hr, ?_⟩
  intro z hz
  have hzη0 : z ∈ Metric.ball xhat η0 := by
    rw [Metric.mem_ball]
    have hzdist : dist z xhat < min η0 r := hz.1
    exact lt_of_lt_of_le hzdist (min_le_left _ _)
  have hzC0 : z ∈ M.C0 := by
    apply hrball
    rw [Metric.mem_ball]
    have hzdist : dist z xhat < min η0 r := hz.1
    exact lt_of_lt_of_le hzdist (min_le_right _ _)
  rcases hlocal z ⟨hzη0, hz.2⟩ with ⟨u, hu, w, hw, hsum⟩
  have hnormalz : normalCone M.V z = Set.range A.adjoint :=
    (affine_normalCone_formula A A.adjoint b M.V hAdj hV z).1 hz.2
  rw [← hnormalz] at hw
  unfold operatorAdd
  rw [hscaled hzC0]
  refine ⟨u + w, ⟨u, hu, w, hw, rfl⟩, H z, ?_, ?_⟩
  · simp
  · rw [← hsum]
    simp
