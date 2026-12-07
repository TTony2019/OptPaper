import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.def_6
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_def_1
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.ext_def_4
import TheoremLib.Osher_Sethian_Fronts_Propagating_with_Curvature_Dependent_Speed_1988.items.rem_1

/-!
# Barles' level-set viscosity result

The spatial variable has type `EuclideanSpace ℝ (Fin 2)`, so both distances
and the dual norm in the Hamiltonian are Euclidean. The initial region is the
set `c.interior 0`. For `F = 1`, equation (2.11) is
`v_t - |Dv| = 0`, hence the Hamiltonian is `fun p => -‖p‖`.

The Cauchy problem uses the viscosity definition from `ext_def_4`, not the
classical derivative equation at singular fronts. Solutions are represented
on ambient space-time, with the PDE imposed for positive time; uniqueness is
asserted only for nonnegative time. The evolved burnt region is the strict
superlevel set at `1`, in accordance with `LevelSetInitialData`. In particular
the indicator in the entropy statement is not the real-valued level-set
function. The four conclusions below are separate proof obligations.

Scope limitation: `rem_1` supplies particle persistence, but no class of
nonsmooth geometric weak solutions or definition of ignition curves. Thus
an equivalence with a separately defined geometric weak-solution selection
principle cannot be stated from these dependencies. Nor do we identify the
new nonsmooth fronts with the all-time smooth parametrization `c.γ t`:
only its initial enclosed region is used. The dependencies' normal-motion
sign discrepancy does not change the explicitly stated equation (2.11).
-/

noncomputable section

namespace OsherSethian1988

open scoped Topology

/-- The distance profile for an arbitrary planar region, used to separate
the metric prerequisites from the moving-curve assumptions. -/
def barlesRegionProfile (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  positivePart (1 - Metric.infDist x Ω) + Metric.infDist x Ωᶜ

/-- The prescribed distance profile
`(1 - d(x; Ω))₊ + d(x; Ωᶜ)` on the Euclidean plane.
`Metric.infDist` is the canonical distance used by `distanceToSet`. -/
def barlesInitialProfile (c : PlanarMovingCurveSetting)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  barlesRegionProfile (c.interior 0) x

/-- The unit-speed Hamilton--Jacobi Cauchy problem for Barles' initial
profile. These fields specify the PDE and initial data, not its entropy
or uniqueness conclusions. No graph representation of a front is assumed. -/
structure BarlesLevelSetSolution (c : PlanarMovingCurveSetting)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Prop where
  viscosity : IsFirstOrderHJViscositySolution
    {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2}
    (fun p => -‖p‖) v
  initial : ∀ x, v (x, 0) = barlesInitialProfile c x

/-! Item-local prerequisites for the proposed expanding-ball proof.
These are item-local derivations, not results extracted from Barles's report.
The distance regularity API is `Metric.lipschitz_infDist_pt`; the entropy
conversion API is `burntRegionPersistence_iff_nested`. Neither is duplicated.
-/

/-- Inventory `initial-region`: openness of the initial enclosed region. -/
lemma barles_initialRegion_open (c : PlanarMovingCurveSetting) :
    IsOpen (c.interior 0) := by
  have hcurve : IsClosed (c.γ 0) := by
    rw [c.parametrizes 0 (le_refl 0)]
    exact (isCompact_Icc.image c.initial_smooth.continuous).isClosed
  rw [c.interior_is_enclosed 0 (le_refl 0)]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨connectedComponentIn (c.γ 0)ᶜ x, ?_, hcurve.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx.1⟩
  intro y hy
  exact ⟨connectedComponentIn_subset (c.γ 0)ᶜ x hy,
    (connectedComponentIn_eq hy) ▸ hx.2⟩

/-- Inventory `initial-region`: the local-left assumption supplies an
interior point. -/
lemma barles_initialRegion_nonempty (c : PlanarMovingCurveSetting) :
    (c.interior 0).Nonempty := by
  obtain ⟨ε, hε, hleft⟩ := c.interior_on_left 0 0
    ⟨le_refl 0, c.period_pos.le⟩ (le_refl 0)
  exact ⟨_, hleft (ε / 2) (by linarith) (by linarith)⟩

/-- Inventory `initial-region`: curve points are excluded from the region. -/
lemma barles_initialRegion_compl_nonempty (c : PlanarMovingCurveSetting) :
    (c.interior 0)ᶜ.Nonempty := by
  refine ⟨c.X 0 0, ?_⟩
  have hcurve : c.X 0 0 ∈ c.γ 0 := by
    rw [c.parametrizes 0 (le_refl 0)]
    exact ⟨0, ⟨le_refl 0, c.period_pos.le⟩, rfl⟩
  rw [Set.mem_compl_iff, c.interior_is_enclosed 0 (le_refl 0)]
  exact fun h => h.1 hcurve

/-- Inventory `profile-properties`: sum of two distance-based Lipschitz
terms. Reuse `Metric.lipschitz_infDist_pt` in the proof. -/
lemma barlesRegionProfile_lipschitz
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    LipschitzWith 2 (barlesRegionProfile Ω) := by
  have hd : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) =>
      Metric.infDist x Ω) := Metric.lipschitz_infDist_pt Ω
  have hc : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 2) =>
      Metric.infDist x Ωᶜ) := Metric.lipschitz_infDist_pt Ωᶜ
  have hsub : LipschitzWith 1 (fun x => 1 - Metric.infDist x Ω) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,
      show (1 - Metric.infDist x Ω) - (1 - Metric.infDist y Ω) =
        -(Metric.infDist x Ω - Metric.infDist y Ω) by ring, abs_neg]
    simpa only [Real.dist_eq] using hd.dist_le_mul x y
  simpa only [barlesRegionProfile, positivePart, Function.comp_def,
    one_mul, one_add_one_eq_two] using
    (((lipschitzWith_sup_right (0 : ℝ)).comp hsub).add hc)

/-- Inventory `profile-properties`: the burnt initial strict superlevel. -/
lemma barlesRegionProfile_superlevel
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty) :
    {x | 1 < barlesRegionProfile Ω x} = Ω := by
  ext x
  by_cases hx : x ∈ Ω
  · have hd : 0 < Metric.infDist x Ωᶜ :=
      (Metric.infDist_pos_iff_notMem_closure hcne).mp (by
        simpa [hΩ.isClosed_compl.closure_eq] using hx)
    simp only [Set.mem_setOf_eq, barlesRegionProfile, positivePart,
      Metric.infDist_zero_of_mem hx, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    exact iff_of_true (by linarith) hx
  · have hd : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hx
    have hle : barlesRegionProfile Ω x ≤ 1 := by
      simp only [barlesRegionProfile, positivePart, hd, add_zero]
      exact max_le (by linarith [Metric.infDist_nonneg (x := x) (s := Ω)]) (by norm_num)
    exact iff_of_false (not_lt_of_ge hle) hx

/-- Inventory `profile-properties`: the initial front. -/
lemma barlesRegionProfile_level
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty) :
    {x | barlesRegionProfile Ω x = 1} = frontier Ω := by
  ext x
  by_cases hx : x ∈ Ω
  · have hgt : 1 < barlesRegionProfile Ω x := by
      have : x ∈ {y | 1 < barlesRegionProfile Ω y} := by
        rw [barlesRegionProfile_superlevel Ω hΩ hne hcne]
        exact hx
      exact this
    have hnf : x ∉ frontier Ω := by
      simp [frontier, hΩ.interior_eq, hx]
    exact iff_of_false (ne_of_gt hgt) hnf
  · have hd : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hx
    simp only [Set.mem_setOf_eq, barlesRegionProfile, positivePart, hd, add_zero,
      frontier, Set.mem_diff, hΩ.interior_eq, hx, not_false_eq_true, and_true]
    constructor
    · intro heq
      apply (Metric.mem_closure_iff_infDist_zero hne).mpr
      have hn := Metric.infDist_nonneg (x := x) (s := Ω)
      rcases max_cases (1 - Metric.infDist x Ω) 0 with h | h
      · linarith [h.1]
      · linarith [h.1]
    · intro hcl
      rw [Metric.infDist_zero_of_mem_closure hcl]
      norm_num

/-- Inventory `profile-properties`: strict exterior sign. -/
lemma barlesRegionProfile_outside
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∉ closure Ω) :
    barlesRegionProfile Ω x < 1 := by
  have hnot : x ∉ Ω := fun hxΩ => hx (subset_closure hxΩ)
  have hd : 0 < Metric.infDist x Ω :=
    (Metric.infDist_pos_iff_notMem_closure hne).mp hx
  simp only [barlesRegionProfile, positivePart,
    Metric.infDist_zero_of_mem (show x ∈ Ωᶜ from hnot), add_zero]
  exact max_lt (by linarith) (by norm_num)

/-- Expanding-ball supremum, extended by its time-zero value at negative
times. For continuous data, compact-ball attainment below makes this a maximum.
This is a concrete `sSup`, not a chosen PDE solution. -/
def barlesBallEnvelope (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  sSup (g '' Metric.closedBall z.1 (max z.2 0))

/-- Inventory `ball-envelope`: compact-ball attainment. Continuity suffices,
including for the time slices used in the cone-bound statements. -/
lemma barlesBallEnvelope_attains
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ht : 0 ≤ t) :
    ∃ y ∈ Metric.closedBall x t, g y = barlesBallEnvelope g (x, t) := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x t).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self ht⟩ hg.continuousOn
  refine ⟨y, hy, ?_⟩
  dsimp [barlesBallEnvelope]
  rw [max_eq_left ht]
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩

private lemma barlesBallEnvelope_mem_le
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : Continuous g)
    (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ht : 0 ≤ t)
    (hy : y ∈ Metric.closedBall x t) :
    g y ≤ barlesBallEnvelope g (x, t) := by
  change g y ≤ sSup (g '' Metric.closedBall x (max t 0))
  rw [max_eq_left ht]
  exact le_csSup ((isCompact_closedBall x t).image hg).bddAbove ⟨y, hy, rfl⟩

/-- Inventory `ball-envelope`: initial equality. -/
lemma barlesBallEnvelope_initial (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barlesBallEnvelope g (x, 0) = g x := by
  simp [barlesBallEnvelope]

/-- Inventory `ball-envelope`: increasing radii preserve burnt particles. -/
lemma barlesBallEnvelope_mono
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x : EuclideanSpace ℝ (Fin 2))
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    barlesBallEnvelope g (x, s) ≤ barlesBallEnvelope g (x, t) := by
  obtain ⟨y, hy, heq⟩ := barlesBallEnvelope_attains g hg.continuous x s hs
  have ht : 0 ≤ t := hs.trans hst
  rw [← heq]
  change g y ≤ sSup (g '' Metric.closedBall x (max t 0))
  rw [max_eq_left ht]
  apply le_csSup ((isCompact_closedBall x t).image hg.continuous).bddAbove
  exact ⟨y, Metric.closedBall_subset_closedBall hst hy, rfl⟩

private lemma barlesBallEnvelope_le_add
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x z : EuclideanSpace ℝ (Fin 2))
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    barlesBallEnvelope g (x, t) ≤ barlesBallEnvelope g (z, s) +
      (L : ℝ) * (dist x z + |t - s|) := by
  obtain ⟨y, hy, heq⟩ := barlesBallEnvelope_attains g hg.continuous x t ht
  have hdist : dist z y ≤ (dist x z + |t - s|) + s := by
    have htri := dist_triangle z x y
    have hyt : dist x y ≤ t := by simpa [dist_comm] using hy
    rw [dist_comm z x] at htri
    linarith [le_abs_self (t - s)]
  obtain ⟨w, hzw, hwy⟩ := exists_dist_le_le hs
    (add_nonneg dist_nonneg (abs_nonneg (t - s))) hdist
  have hw := barlesBallEnvelope_mem_le g hg.continuous z w s hs
    (by simpa [Metric.mem_closedBall, dist_comm] using hzw)
  have hgy := hg.dist_le_mul y w
  have hmul : (L : ℝ) * dist y w ≤ (L : ℝ) * (dist x z + |t - s|) :=
    mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hwy) L.coe_nonneg
  rw [Real.dist_eq] at hgy
  rw [← heq]
  linarith [le_abs_self (g y - g w)]

/-- Inventory `ball-envelope`: joint space-time regularity estimate. -/
lemma barlesBallEnvelope_estimate
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x z : EuclideanSpace ℝ (Fin 2))
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |barlesBallEnvelope g (x, t) - barlesBallEnvelope g (z, s)| ≤
      (L : ℝ) * (dist x z + |t - s|) := by
  have h₁ := barlesBallEnvelope_le_add g L hg x z t s ht hs
  have h₂ := barlesBallEnvelope_le_add g L hg z x s t hs ht
  rw [dist_comm z x, abs_sub_comm s t] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Inventory `ball-envelope`: ambient continuity, including across time
zero for the constant negative-time extension. -/
lemma barlesBallEnvelope_continuous
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) : Continuous (barlesBallEnvelope g) := by
  have hLip : LipschitzWith (L + L) (barlesBallEnvelope g) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have he := barlesBallEnvelope_estimate g L hg a.1 b.1
      (max a.2 0) (max b.2 0) (le_max_right _ _) (le_max_right _ _)
    have htime : |max a.2 0 - max b.2 0| ≤ |a.2 - b.2| :=
      abs_max_sub_max_le_abs _ _ _
    have hx : dist a.1 b.1 ≤ dist a b := by
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have ht : |a.2 - b.2| ≤ dist a b := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    have hsum : dist a.1 b.1 + |max a.2 0 - max b.2 0| ≤ 2 * dist a b := by
      linarith
    have hb : barlesBallEnvelope g (a.1, max a.2 0) = barlesBallEnvelope g a := by
      simp [barlesBallEnvelope]
    have hc : barlesBallEnvelope g (b.1, max b.2 0) = barlesBallEnvelope g b := by
      simp [barlesBallEnvelope]
    rw [hb, hc] at he
    rw [Real.dist_eq]
    calc
      _ ≤ (L : ℝ) * (dist a.1 b.1 + |max a.2 0 - max b.2 0|) := he
      _ ≤ (L : ℝ) * (2 * dist a b) := mul_le_mul_of_nonneg_left hsum L.coe_nonneg
      _ = ((L + L : NNReal) : ℝ) * dist a b := by push_cast; ring
  exact hLip.continuous

/-- Inventory `ball-envelope`: dynamic programming for nonnegative times. -/
lemma barlesBallEnvelope_semigroup
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x : EuclideanSpace ℝ (Fin 2))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    barlesBallEnvelope g (x, s + t) =
      barlesBallEnvelope (fun y => barlesBallEnvelope g (y, t)) (x, s) := by
  have hcont : Continuous (fun y => barlesBallEnvelope g (y, t)) :=
    (barlesBallEnvelope_continuous g L hg).comp
      (continuous_id.prodMk continuous_const)
  apply le_antisymm
  · obtain ⟨y, hy, heq⟩ := barlesBallEnvelope_attains g hg.continuous x (s + t)
      (add_nonneg hs ht)
    have hxy : dist x y ≤ t + s := by simpa [Metric.mem_closedBall, dist_comm, add_comm] using hy
    obtain ⟨z, hxz, hzy⟩ := exists_dist_le_le hs ht hxy
    rw [← heq]
    exact (barlesBallEnvelope_mem_le g hg.continuous z y t ht
      (by simpa [Metric.mem_closedBall, dist_comm] using hzy)).trans
      (barlesBallEnvelope_mem_le _ hcont x z s hs
        (by simpa [Metric.mem_closedBall, dist_comm] using hxz))
  · obtain ⟨z, hz, heq⟩ := barlesBallEnvelope_attains _ hcont x s hs
    obtain ⟨y, hy, hey⟩ := barlesBallEnvelope_attains g hg.continuous z t ht
    rw [← heq, ← hey]
    apply barlesBallEnvelope_mem_le g hg.continuous x y (s + t) (add_nonneg hs ht)
    have hxz : dist x z ≤ s := by simpa [Metric.mem_closedBall, dist_comm] using hz
    have hzy : dist z y ≤ t := by simpa [Metric.mem_closedBall, dist_comm] using hy
    rw [Metric.mem_closedBall, dist_comm y x]
    exact (dist_triangle x z y).trans (add_le_add hxz hzy)

/-- Inventory delta `affine-test-derivative`: the chain rule along a
backward space-time segment. Joint differentiability is essential; the two
partial derivatives alone would not suffice. -/
lemma barles_affine_test_derivative
    (φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (x b : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q : ℝ)
    (hφ : DifferentiableAt ℝ φ (x, t))
    (hp : HasFDerivAt (fun y => φ (y, t)) p x)
    (hq : HasDerivAt (fun s => φ (x, s)) q t) :
    HasDerivAt (fun h : ℝ => φ (x - h • b, t - h)) (-p b - q) 0 := by
  let D := fderiv ℝ φ (x, t)
  have hD : HasFDerivAt φ D (x, t) := hφ.hasFDerivAt
  have hi : HasDerivAt (fun h : ℝ => x + h • b) b 0 := by
    simpa only [Pi.add_apply, id_eq, zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const b)
  have hspace : D (b, 0) = p b := by
    have h₁ : HasDerivAt (fun h : ℝ => φ (x + h • b, t)) (D (b, 0)) 0 := by
      simpa using hD.comp_hasDerivAt_of_eq 0
        (hi.prodMk (hasDerivAt_const 0 t)) (by simp)
    have h₂ : HasDerivAt (fun h : ℝ => φ (x + h • b, t)) (p b) 0 := by
      simpa using hp.comp_hasDerivAt_of_eq 0 hi (by simp)
    exact h₁.unique h₂
  have htime : D (0, 1) = q := by
    have h₁ : HasDerivAt (fun s : ℝ => φ (x, s)) (D (0, 1)) t :=
      hD.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    exact h₁.unique hq
  have hpath : HasDerivAt (fun h : ℝ => (x - h • b, t - h)) (-b, -1) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) x).sub ((hasDerivAt_id (0 : ℝ)).smul_const b)).prodMk
      ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ)))
  have hsplit : D (-b, -1) = -p b - q := by
    have he : (-b, (-1 : ℝ)) = -(b, (0 : ℝ)) - (0, (1 : ℝ)) := by
      ext <;> simp
    rw [he, map_sub, map_neg, hspace, htime]
  simpa only [hsplit, Function.comp_def] using
    hD.comp_hasDerivAt_of_eq 0 hpath (by simp)

/-- Inventory delta `right-contact-sign`: a right-hand contact from above
by the initial value gives a nonnegative derivative. This is a contact
condition at zero, without any monotonicity assumption. -/
lemma barles_right_contact_derivative_nonneg
    (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0)
    (hcontact : ∃ ε : ℝ, 0 < ε ∧
      ∀ h : ℝ, 0 ≤ h → h < ε → f 0 ≤ f h) :
    0 ≤ d := by
  obtain ⟨ε, hε, hc⟩ := hcontact
  apply ge_of_tendsto hf.tendsto_slope_zero_right
  filter_upwards [show ∀ᶠ h : ℝ in nhdsWithin 0 (Set.Ioi 0), h < ε from
      nhdsWithin_le_nhds (gt_mem_nhds hε),
    self_mem_nhdsWithin] with h hh hpos
  simpa only [zero_add, smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) (sub_nonneg.mpr (hc h hpos.le hh))

/-- Inventory delta `right-contact-sign`: the reversed right-hand
contact gives a nonpositive derivative. -/
lemma barles_right_contact_derivative_nonpos
    (f : ℝ → ℝ) (d : ℝ) (hf : HasDerivAt f d 0)
    (hcontact : ∃ ε : ℝ, 0 < ε ∧
      ∀ h : ℝ, 0 ≤ h → h < ε → f h ≤ f 0) :
    d ≤ 0 := by
  have hn := barles_right_contact_derivative_nonneg (fun h => -f h) (-d) hf.neg (by
    obtain ⟨ε, hε, hc⟩ := hcontact
    exact ⟨ε, hε, fun h hh hεh => neg_le_neg (hc h hh hεh)⟩)
  linarith

/-- Inventory delta `smooth-test-extension`: a smooth local barrier can
be replaced near its contact point by a globally smooth admissible test.
The neighborhood is retained inside the original open domain.
Here the explicit `ℕ∞` order means C∞; bare `⊤` in the current Mathlib
would mean analytic regularity, for which this extension claim is false.
This C∞ extension alone does not supply the analytic tests required by
the unchanged dependency's `ContDiff ℝ ⊤` predicate. -/
lemma barles_smooth_test_extension
    (O : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (hO : IsOpen O)
    (a : EuclideanSpace ℝ (Fin 2) × ℝ) (ha : a ∈ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ O) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
        IsOpen V ∧ a ∈ V ∧ V ⊆ O ∧ Set.EqOn φ ψ V := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hO a ha
  let c : ContDiffBump a :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupp : tsupport c ⊆ O := by
    rw [c.tsupport_eq]
    intro z hz
    apply hsub
    have hz' : dist z a ≤ δ / 2 := hz
    change dist z a < δ
    linarith
  refine ⟨fun z => c z * ψ z, contDiff_iff_contDiffAt.mpr ?_,
    Metric.ball a (δ / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ tsupport c
    · exact (c.contDiff (n := ⊤)).contDiffAt.mul (hψ.contDiffAt (hO.mem_nhds (hsupp hz)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport c).isOpen_compl.mem_nhds hz] with y hy
      have hy0 : c y = 0 := by
        by_contra hn
        exact hy (subset_closure hn)
      simp only [hy0, zero_mul]
  · intro z hz
    exact hsub (Metric.ball_subset_ball (by linarith) hz)
  · intro z hz
    change c z * ψ z = ψ z
    rw [c.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

/-- Inventory `envelope-test-inequalities`: upper touches use the same
global smooth tests and local maximum predicate as `ext_def_4`. -/
lemma barlesBallEnvelope_upper_test
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q : ℝ)
    (hφ : ContDiff ℝ ⊤ φ)
    (heq : barlesBallEnvelope g (x, t) = φ (x, t))
    (htouch : IsLocalMaxOn (fun z => barlesBallEnvelope g z - φ z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t))
    (hp : HasFDerivAt (fun y => φ (y, t)) p x)
    (hq : HasDerivAt (fun s => φ (x, s)) q t) : q ≤ ‖p‖ := by
  obtain ⟨y, hy, he⟩ := barlesBallEnvelope_attains g hg.continuous x t ht.le
  let b := t⁻¹ • (x - y)
  have htb : t • b = x - y := by simp [b, smul_smul, ht.ne']
  have hb : ‖b‖ ≤ 1 := by
    have hd : ‖x - y‖ ≤ t := by simpa [dist_eq_norm, norm_sub_rev] using hy
    have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr ht.le)
    simpa [b, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht.ne'] using hm
  have hc := htouch.isLocalMax
    ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)
  have hpathcont : Continuous (fun h : ℝ => (x - h • b, t - h)) := by fun_prop
  have hcpath : ∀ᶠ h : ℝ in 𝓝 0,
      barlesBallEnvelope g (x - h • b, t - h) - φ (x - h • b, t - h) ≤
        barlesBallEnvelope g (x, t) - φ (x, t) := by
    have hpt : Filter.Tendsto (fun h : ℝ => (x - h • b, t - h)) (𝓝 0) (𝓝 (x, t)) := by
      simpa using (hpathcont.continuousAt (x := (0 : ℝ))).tendsto
    exact hpt.eventually hc
  have hd := barles_affine_test_derivative φ x b t p q
    (hφ.differentiable (by norm_num)).differentiableAt hp hq
  have hsign : 0 ≤ -p b - q := by
    apply barles_right_contact_derivative_nonneg _ _ hd
    obtain ⟨δ, hδ, hloc⟩ := Metric.eventually_nhds_iff.mp hcpath
    refine ⟨min δ t, lt_min hδ ht, ?_⟩
    intro h hh hsmall
    have hht : h < t := lt_of_lt_of_le hsmall (min_le_right _ _)
    have hlocal := hloc (show dist h 0 < δ by
      simpa [Real.dist_eq, abs_of_nonneg hh] using
        lt_of_lt_of_le hsmall (min_le_left δ t))
    have hymem : y ∈ Metric.closedBall (x - h • b) (t - h) := by
      have heqvec : x - h • b - y = (t - h) • b := by
        rw [sub_smul, htb]
        abel
      rw [Metric.mem_closedBall, dist_comm y, dist_eq_norm, heqvec, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hht.le)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hht.le) hb
    have henv := barlesBallEnvelope_mem_le g hg.continuous (x - h • b) y
      (t - h) (sub_nonneg.mpr hht.le) hymem
    rw [he] at henv
    simp only [zero_smul, sub_zero]
    linarith
  have hpn := p.le_opNorm b
  have hmul : ‖p‖ * ‖b‖ ≤ ‖p‖ := mul_le_of_le_one_right (norm_nonneg p) hb
  rw [Real.norm_eq_abs] at hpn
  linarith [(neg_le_abs (p b))]

/-- Inventory `envelope-test-inequalities`: lower touches, with the
dependency's exact smoothness and touching requirements. -/
lemma barlesBallEnvelope_lower_test
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (L : NNReal)
    (hg : LipschitzWith L g) (x : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q : ℝ)
    (hφ : ContDiff ℝ ⊤ φ)
    (heq : barlesBallEnvelope g (x, t) = φ (x, t))
    (htouch : IsLocalMinOn (fun z => barlesBallEnvelope g z - φ z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t))
    (hp : HasFDerivAt (fun y => φ (y, t)) p x)
    (hq : HasDerivAt (fun s => φ (x, s)) q t) : ‖p‖ ≤ q := by
  have hdir : ∀ b : EuclideanSpace ℝ (Fin 2), ‖b‖ ≤ 1 → -p b ≤ q := by
    intro b hb
    have hc := htouch.isLocalMin
      ((isOpen_lt continuous_const continuous_snd).mem_nhds ht)
    have hpathcont : Continuous (fun h : ℝ => (x - h • b, t - h)) := by fun_prop
    have hcpath : ∀ᶠ h : ℝ in 𝓝 0,
        barlesBallEnvelope g (x, t) - φ (x, t) ≤
          barlesBallEnvelope g (x - h • b, t - h) - φ (x - h • b, t - h) := by
      have hpt : Filter.Tendsto (fun h : ℝ => (x - h • b, t - h)) (𝓝 0) (𝓝 (x, t)) := by
        simpa using (hpathcont.continuousAt (x := (0 : ℝ))).tendsto
      exact hpt.eventually hc
    have hd := barles_affine_test_derivative φ x b t p q
      (hφ.differentiable (by norm_num)).differentiableAt hp hq
    have hsign : -p b - q ≤ 0 := by
      apply barles_right_contact_derivative_nonpos _ _ hd
      obtain ⟨δ, hδ, hloc⟩ := Metric.eventually_nhds_iff.mp hcpath
      refine ⟨min δ t, lt_min hδ ht, ?_⟩
      intro h hh hsmall
      have hht : h < t := lt_of_lt_of_le hsmall (min_le_right _ _)
      have hlocal := hloc (show dist h 0 < δ by
        simpa [Real.dist_eq, abs_of_nonneg hh] using
          lt_of_lt_of_le hsmall (min_le_left δ t))
      obtain ⟨y, hy, he⟩ := barlesBallEnvelope_attains g hg.continuous
        (x - h • b) (t - h) (sub_nonneg.mpr hht.le)
      have hymem : y ∈ Metric.closedBall x t := by
        have hy' : dist y (x - h • b) ≤ t - h := hy
        have hshift : dist (x - h • b) x ≤ h := by
          rw [dist_eq_norm]
          have heqvec : x - h • b - x = -(h • b) := by abel
          rw [heqvec, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
          exact mul_le_of_le_one_right hh hb
        exact (dist_triangle y (x - h • b) x).trans (by linarith)
      have henv := barlesBallEnvelope_mem_le g hg.continuous x y t ht.le hymem
      rw [he] at henv
      simp only [zero_smul, sub_zero]
      linarith
    linarith
  have hq0 : 0 ≤ q := by simpa using hdir 0 (by simp)
  apply p.opNorm_le_bound hq0
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hb : ‖(‖w‖⁻¹ : ℝ) • w‖ ≤ 1 := by
    simp [norm_smul, hwn.ne']
  have h₁ := hdir ((‖w‖⁻¹ : ℝ) • w) hb
  have h₂ := hdir (-((‖w‖⁻¹ : ℝ) • w)) (by simpa using hb)
  simp only [map_neg, neg_neg, map_smul, smul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hm := mul_le_mul_of_nonneg_left h₁ hwn.le
    have he : ‖w‖ * (-(‖w‖⁻¹ * p w)) = -p w := by field_simp
    rw [he] at hm
    nlinarith
  · have hm := mul_le_mul_of_nonneg_left h₂ hwn.le
    have he : ‖w‖ * (‖w‖⁻¹ * p w) = p w := by field_simp
    rw [he] at hm
    nlinarith

/-! Round-3 analytic prerequisites. The quadratic remainder estimate uses
local Lipschitz regularity of the first derivative, obtained from C² regularity,
and the mean value inequality along a segment. Globally analytic quadratic
supports then make local C² barriers admissible under the dependency's test
predicate. The comparison arguments use compact extrema only.
-/

/-- Inventory `quadratic-support`: a joint C² Taylor remainder is bounded
by the Euclidean spatial square plus the temporal square near the base point.
The ordinary product norm is not used as an inner-product norm. -/
lemma barles_quadratic_support
    (O : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (hO : IsOpen O)
    (a : EuclideanSpace ℝ (Fin 2) × ℝ) (ha : a ∈ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hψ : ContDiffOn ℝ 2 ψ O)
    (L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ)
    (hL : HasFDerivAt ψ L a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
        IsOpen V ∧ a ∈ V ∧ V ⊆ O ∧
        ∀ z ∈ V, |ψ z - ψ a - L (z - a)| ≤
          C * (‖z.1 - a.1‖ ^ 2 + (z.2 - a.2) ^ 2) := by
  have hlocal : ContDiffAt ℝ 2 ψ a := hψ.contDiffAt (hO.mem_nhds ha)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ ψ) a :=
    hlocal.fderiv_right (by norm_num)
  obtain ⟨K, U, hU, hLip⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hO.mem_nhds ha))
  refine ⟨K, K.coe_nonneg, Metric.ball a r, Metric.isOpen_ball,
    Metric.mem_ball_self hr, fun z hz => (hrU hz).2, ?_⟩
  intro z hz
  have haU := (hrU (Metric.mem_ball_self hr)).1
  have hza : ∀ w ∈ segment ℝ a z, dist w a ≤ dist z a := by
    intro w hw
    exact (convex_closedBall a (dist z a)).segment_subset
      (Metric.mem_closedBall_self dist_nonneg)
      (by simp [Metric.mem_closedBall, dist_comm]) hw
  have hwball : ∀ w ∈ segment ℝ a z, w ∈ Metric.ball a r := by
    intro w hw
    exact (hza w hw).trans_lt hz
  have hbound : ∀ w ∈ segment ℝ a z,
      ‖fderiv ℝ ψ w - L‖ ≤ (K : ℝ) * ‖z - a‖ := by
    intro w hw
    rw [← hL.fderiv]
    have he := hLip.dist_le_mul w (hrU (hwball w hw)).1 a haU
    rw [dist_eq_norm, dist_eq_norm] at he
    exact he.trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hza w hw) K.coe_nonneg)
  have he := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun w hw => ((hψ.contDiffAt (hO.mem_nhds (hrU (hwball w hw)).2)).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    hbound (convex_segment a z) (left_mem_segment ℝ a z) (right_mem_segment ℝ a z)
  rw [Real.norm_eq_abs] at he
  have hn : ‖z - a‖ ^ 2 ≤ ‖z.1 - a.1‖ ^ 2 + (z.2 - a.2) ^ 2 := by
    rw [Prod.norm_def]
    change max ‖z.1 - a.1‖ ‖z.2 - a.2‖ ^ 2 ≤ _
    rcases le_total ‖z.1 - a.1‖ ‖z.2 - a.2‖ with h | h
    · rw [max_eq_right h, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg ‖z.1 - a.1‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (z.2 - a.2)]
  exact he.trans (by nlinarith [mul_le_mul_of_nonneg_left hn K.coe_nonneg])

/-- Inventory `quadratic-support`, polynomial first jets. Using `k = C`
or `k = -C` gives the globally analytic upper and lower supports. -/
lemma barles_quadratic_analytic_jet
    (a : EuclideanSpace ℝ (Fin 2) × ℝ) (c k : ℝ)
    (L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ) :
    let Q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z =>
      c + L (z - a) + k * (‖z.1 - a.1‖ ^ 2 + (z.2 - a.2) ^ 2)
    ContDiff ℝ ⊤ Q ∧ Q a = c ∧ HasFDerivAt Q L a := by
  dsimp only
  have hspace : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ‖z.1 - a.1‖ ^ 2) := by
    have hf : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => z.1 - a.1) :=
      contDiff_fst.sub contDiff_const
    simpa only [real_inner_self_eq_norm_sq] using (hf.inner ℝ hf)
  refine ⟨(contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))).add
    (contDiff_const.mul (hspace.add ((contDiff_snd.sub contDiff_const).pow 2))), ?_, ?_⟩
  · simp
  · have hs := ((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).sub_const a.1).norm_sq
    have ht := ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).sub_const a.2).pow 2
    have hlin := L.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)
    convert ((hasFDerivAt_const c a).add hlin).add
      ((hs.add ht).const_mul k) using 1 <;> simp

/-- Local C² upper tests are admissible via their quadratic upper supports.
This does not assert an analytic extension of the original test. -/
lemma barles_subsolution_C2_test
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySubsolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (O : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (hO : IsOpen O)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ht : 0 < t) (ha : (x, t) ∈ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ O)
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q : ℝ)
    (heq : v (x, t) = ψ (x, t))
    (htouch : IsLocalMaxOn (fun z => v z - ψ z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t))
    (hp : HasFDerivAt (fun y => ψ (y, t)) p x)
    (hq : HasDerivAt (fun r => ψ (x, r)) q t) : q ≤ ‖p‖ := by
  let D := fderiv ℝ ψ (x, t)
  have hD : HasFDerivAt ψ D (x, t) :=
    ((hψ.contDiffAt (hO.mem_nhds ha)).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨C, hC, V, hV, haV, hVO, hbound⟩ :=
    barles_quadratic_support O hO (x, t) ha ψ hψ D hD
  let Q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z =>
    ψ (x, t) + D (z - (x, t)) + C * (‖z.1 - x‖ ^ 2 + (z.2 - t) ^ 2)
  obtain ⟨hQ, hQa, hDQ⟩ := barles_quadratic_analytic_jet (x, t) (ψ (x, t)) (C) D
  have hpin := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have htin := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hpQ : HasFDerivAt (fun y => Q (y, t)) p x := by
    rw [← (hD.comp x hpin).unique hp]
    exact hDQ.comp x hpin
  have hqQ : HasDerivAt (fun r => Q (x, r)) q t := by
    rw [← (hD.comp_hasDerivAt t htin).unique hq]
    exact hDQ.comp_hasDerivAt t htin
  have htouchQ : IsLocalMaxOn (fun z => v z - Q z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t) := by
    change ∀ᶠ z in nhdsWithin (x, t) {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2}, v z - Q z ≤ v (x, t) - Q (x, t)
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds haV), htouch] with z hz hloc
    have hb := abs_le.mp (hbound z hz)
    change v z - ψ z ≤ v (x, t) - ψ (x, t) at hloc
    change v z - Q z ≤ v (x, t) - Q (x, t)
    rw [show Q (x, t) = ψ (x, t) from hQa]
    dsimp only [Q, Prod.fst, Prod.snd] at *
    linarith
  have hh := hv.2 x t (by
    rw [(isOpen_lt continuous_const continuous_snd).interior_eq]
    exact ht) Q p q hQ (heq.trans hQa.symm) htouchQ hpQ hqQ
  linarith

/-- Local C² lower tests are admissible via their quadratic lower supports. -/
lemma barles_supersolution_C2_test
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySupersolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (O : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) (hO : IsOpen O)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ht : 0 < t) (ha : (x, t) ∈ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ O)
    (p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (q : ℝ)
    (heq : v (x, t) = ψ (x, t))
    (htouch : IsLocalMinOn (fun z => v z - ψ z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t))
    (hp : HasFDerivAt (fun y => ψ (y, t)) p x)
    (hq : HasDerivAt (fun r => ψ (x, r)) q t) : ‖p‖ ≤ q := by
  let D := fderiv ℝ ψ (x, t)
  have hD : HasFDerivAt ψ D (x, t) :=
    ((hψ.contDiffAt (hO.mem_nhds ha)).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨C, hC, V, hV, haV, hVO, hbound⟩ :=
    barles_quadratic_support O hO (x, t) ha ψ hψ D hD
  let Q : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z =>
    ψ (x, t) + D (z - (x, t)) + -C * (‖z.1 - x‖ ^ 2 + (z.2 - t) ^ 2)
  obtain ⟨hQ, hQa, hDQ⟩ := barles_quadratic_analytic_jet (x, t) (ψ (x, t)) (-C) D
  have hpin := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have htin := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hpQ : HasFDerivAt (fun y => Q (y, t)) p x := by
    rw [← (hD.comp x hpin).unique hp]
    exact hDQ.comp x hpin
  have hqQ : HasDerivAt (fun r => Q (x, r)) q t := by
    rw [← (hD.comp_hasDerivAt t htin).unique hq]
    exact hDQ.comp_hasDerivAt t htin
  have htouchQ : IsLocalMinOn (fun z => v z - Q z)
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (x, t) := by
    change ∀ᶠ z in nhdsWithin (x, t) {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2}, v (x, t) - Q (x, t) ≤ v z - Q z
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds haV), htouch] with z hz hloc
    have hb := abs_le.mp (hbound z hz)
    change v (x, t) - ψ (x, t) ≤ v z - ψ z at hloc
    change v (x, t) - Q (x, t) ≤ v z - Q z
    rw [show Q (x, t) = ψ (x, t) from hQa]
    dsimp only [Q, Prod.fst, Prod.snd] at *
    linarith
  have hh := hv.2 x t (by
    rw [(isOpen_lt continuous_const continuous_snd).interior_eq]
    exact ht) Q p q hQ (heq.trans hQa.symm) htouchQ hpQ hqQ
  linarith

/-- Inventory `strict-local-comparison`, upper barrier. Compact closure
already implies boundedness; no bound on v outside this closure is required. -/
lemma barles_strict_subsolution_comparison
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySubsolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (A O : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hA : IsOpen A) (hcompact : IsCompact (closure A))
    (hpositive : A ⊆ {z | 0 < z.2})
    (hO : IsOpen O) (hAO : closure A ⊆ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ O)
    (hboundary : ∀ z ∈ frontier A, v z ≤ ψ z)
    (hstrict : ∀ z ∈ A,
      ‖fderiv ℝ (fun y => ψ (y, z.2)) z.1‖ <
        deriv (fun r => ψ (z.1, r)) z.2) :
    ∀ z ∈ closure A, v z ≤ ψ z := by
  intro z hz
  by_contra hbad
  have hbad' : 0 < v z - ψ z := sub_pos.mpr (lt_of_not_ge hbad)
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨z, hz⟩
    (hv.1.continuousOn.sub (hψ.continuousOn.mono hAO))
  have hypos : 0 < v y - ψ y := hbad'.trans_le (hmax hz)
  have hyA : y ∈ A := by
    by_contra hn
    have hyfront : y ∈ frontier A := by rw [hA.frontier_eq]; exact ⟨hy, hn⟩
    linarith [hboundary y hyfront]
  let ψ' := fun w => ψ w + (v y - ψ y)
  have hD : DifferentiableAt ℝ ψ y :=
    (hψ.contDiffAt (hO.mem_nhds (hAO hy))).differentiableAt (by norm_num)
  have hsp : DifferentiableAt ℝ (fun x => ψ (x, y.2)) y.1 :=
    (hD.hasFDerivAt.comp y.1
      ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))).differentiableAt
  have htm : DifferentiableAt ℝ (fun t => ψ (y.1, t)) y.2 :=
    (hD.hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))).differentiableAt
  have hc : IsLocalMaxOn (fun w => v w - ψ' w)
      {w : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < w.2} y := by
    apply IsLocalMax.on
    filter_upwards [hA.mem_nhds hyA] with w hw
    have hm := hmax (subset_closure hw)
    dsimp only [Set.mem_setOf_eq] at hm
    dsimp [ψ']
    linarith
  have hi := barles_subsolution_C2_test v hv O hO y.1 y.2 (hpositive hyA) (hAO hy)
    ψ' (hψ.add contDiffOn_const) _ _ (by dsimp [ψ']; ring) hc
    (hsp.hasFDerivAt.add_const _) (htm.hasDerivAt.add_const _)
  exact (not_le_of_gt (hstrict y hyA)) hi

/-- Inventory `strict-local-comparison`, lower barrier. -/
lemma barles_strict_supersolution_comparison
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySupersolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (A O : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hA : IsOpen A) (hcompact : IsCompact (closure A))
    (hpositive : A ⊆ {z | 0 < z.2})
    (hO : IsOpen O) (hAO : closure A ⊆ O)
    (ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (hψ : ContDiffOn ℝ 2 ψ O)
    (hboundary : ∀ z ∈ frontier A, ψ z ≤ v z)
    (hstrict : ∀ z ∈ A,
      deriv (fun r => ψ (z.1, r)) z.2 <
        ‖fderiv ℝ (fun y => ψ (y, z.2)) z.1‖) :
    ∀ z ∈ closure A, ψ z ≤ v z := by
  intro z hz
  by_contra hbad
  have hbad' : v z - ψ z < 0 := sub_neg.mpr (lt_of_not_ge hbad)
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMinOn ⟨z, hz⟩
    (hv.1.continuousOn.sub (hψ.continuousOn.mono hAO))
  have hypos : v y - ψ y < 0 := (hmax hz).trans_lt hbad'
  have hyA : y ∈ A := by
    by_contra hn
    have hyfront : y ∈ frontier A := by rw [hA.frontier_eq]; exact ⟨hy, hn⟩
    linarith [hboundary y hyfront]
  let ψ' := fun w => ψ w + (v y - ψ y)
  have hD : DifferentiableAt ℝ ψ y :=
    (hψ.contDiffAt (hO.mem_nhds (hAO hy))).differentiableAt (by norm_num)
  have hsp : DifferentiableAt ℝ (fun x => ψ (x, y.2)) y.1 :=
    (hD.hasFDerivAt.comp y.1
      ((hasFDerivAt_id y.1).prodMk (hasFDerivAt_const y.2 y.1))).differentiableAt
  have htm : DifferentiableAt ℝ (fun t => ψ (y.1, t)) y.2 :=
    (hD.hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))).differentiableAt
  have hc : IsLocalMinOn (fun w => v w - ψ' w)
      {w : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < w.2} y := by
    apply IsLocalMin.on
    filter_upwards [hA.mem_nhds hyA] with w hw
    have hm := hmax (subset_closure hw)
    dsimp only [Set.mem_setOf_eq] at hm
    dsimp [ψ']
    linarith
  have hi := barles_supersolution_C2_test v hv O hO y.1 y.2 (hpositive hyA) (hAO hy)
    ψ' (hψ.add contDiffOn_const) _ _ (by dsimp [ψ']; ring) hc
    (hsp.hasFDerivAt.add_const _) (htm.hasDerivAt.add_const _)
  exact (not_le_of_gt (hstrict y hyA)) hi

/-- The explicit moving-tube lower barrier from the round-3 plan. -/
def barlesTubeBarrier (a ε C η s T : ℝ)
    (y b : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  a - ε * (z.2 - s) - C * ‖z.1 - y - (z.2 - s) • b‖ ^ 2 - η / (T - z.2)

/-- Inventory `barrier-jets`: tube regularity away from its terminal pole. -/
lemma barlesTubeBarrier_C2 (a ε C η s T : ℝ)
    (y b : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 2 (barlesTubeBarrier a ε C η s T y b)
      {z | z.2 < T} := by
  have hn : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ‖z.1 - y - (z.2 - s) • b‖ ^ 2) := by
    apply (contDiff_norm_sq ℝ).comp
    fun_prop
  exact ((contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_snd.sub contDiffOn_const))).sub
    (contDiffOn_const.mul hn.contDiffOn)).sub
    (contDiffOn_const.div (contDiffOn_const.sub contDiffOn_snd)
      (fun z hz => ne_of_gt (sub_pos.mpr hz)))

/-- Inventory `barrier-jets`: the tube barrier is a strict subsolution.
Its directional derivative along (b,1) gives the stated upper bound. -/
lemma barlesTubeBarrier_strict (a ε C η s T : ℝ)
    (hε : 0 < ε) (hC : 0 ≤ C) (hη : 0 < η)
    (y b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ ≤ 1)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) (hz : z.2 < T) :
    let w := barlesTubeBarrier a ε C η s T y b
    (deriv (fun r => w (z.1, r)) z.2 -
      ‖fderiv ℝ (fun x => w (x, z.2)) z.1‖ ≤ -ε - η / (T - z.2) ^ 2) ∧
      -ε - η / (T - z.2) ^ 2 < 0 := by
  dsimp only
  let u := z.1 - y - (z.2 - s) • b
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -C • (2 • innerSL ℝ u)
  have hsp : HasFDerivAt
      (fun x => barlesTubeBarrier a ε C η s T y b (x, z.2)) p z.1 := by
    have hn := (((hasFDerivAt_id (𝕜 := ℝ) z.1).sub_const y).sub_const
      ((z.2 - s) • b)).norm_sq
    convert (((hasFDerivAt_const (a - ε * (z.2 - s)) z.1).sub
      (hn.const_mul C)).sub_const (η / (T - z.2))) using 1 <;>
      simp [barlesTubeBarrier, p, u, neg_smul]
  have htime : HasDerivAt
      (fun r => barlesTubeBarrier a ε C η s T y b (z.1, r))
      (-ε + 2 * C * inner ℝ u b - η / (T - z.2) ^ 2) z.2 := by
    have hn := ((hasDerivAt_const z.2 (z.1 - y)).sub
      (((hasDerivAt_id z.2).sub_const s).smul_const b)).norm_sq
    have hd := (hasDerivAt_const z.2 η).div
      ((hasDerivAt_const z.2 T).sub (hasDerivAt_id z.2)) (sub_ne_zero.mpr hz.ne')
    convert (((hasDerivAt_const z.2 a).sub
      (((hasDerivAt_id z.2).sub_const s).const_mul ε)).sub (hn.const_mul C)).sub hd
      using 1 <;> simp [barlesTubeBarrier, u, inner_neg_right] <;> ring
  have hpb : p b = -2 * C * inner ℝ u b := by simp [p]; ring
  have hnorm : -p b ≤ ‖p‖ := by
    have hp := p.le_opNorm b
    rw [Real.norm_eq_abs] at hp
    exact (neg_le_abs (p b)).trans
      (hp.trans (mul_le_of_le_one_right (norm_nonneg p) hb))
  rw [hsp.fderiv, htime.deriv]
  constructor
  · rw [hpb] at hnorm
    linarith
  · have hn : 0 ≤ η / (T - z.2) ^ 2 := div_nonneg hη.le (sq_nonneg _)
    linarith

/-- The explicit shrinking-cone upper barrier, using its positive
denominator only on the domain in the following two lemmas. -/
def barlesConeBarrier (M ε η s T : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  M + ε * (z.2 - s) + η / ((T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2)

/-- Inventory `barrier-jets`: cone regularity where its denominator is positive. -/
lemma barlesConeBarrier_C2 (M ε η s T : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffOn ℝ 2 (barlesConeBarrier M ε η s T x)
      {z | z.2 < T ∧ 0 < (T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2} := by
  have hn : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      ‖z.1 - x‖ ^ 2) := (contDiff_norm_sq ℝ).comp (contDiff_fst.sub contDiff_const)
  exact (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_snd.sub contDiffOn_const))).add
    (contDiffOn_const.div
      (((contDiffOn_const.sub contDiffOn_snd).pow 2).sub hn.contDiffOn)
      (fun z hz => ne_of_gt hz.2))

/-- Inventory `barrier-jets`: the cone residual has the displayed strictly
positive value. Both the positive denominator and the time orientation are explicit. -/
lemma barlesConeBarrier_strict (M ε η s T : ℝ)
    (hε : 0 < ε) (hη : 0 < η) (x : EuclideanSpace ℝ (Fin 2))
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) (hz : z.2 < T)
    (hD : 0 < (T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2) :
    let ψ := barlesConeBarrier M ε η s T x
    let D := (T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2
    (deriv (fun r => ψ (z.1, r)) z.2 -
      ‖fderiv ℝ (fun y => ψ (y, z.2)) z.1‖ =
        ε + 2 * η * ((T - z.2) - ‖z.1 - x‖) / D ^ 2) ∧
      0 < ε + 2 * η * ((T - z.2) - ‖z.1 - x‖) / D ^ 2 := by
  dsimp only
  let u := z.1 - x
  let D := (T - z.2) ^ 2 - ‖u‖ ^ 2
  have hD0 : D ≠ 0 := ne_of_gt hD
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (η / D ^ 2) • ((2 : ℝ) • innerSL ℝ u)
  have hsp : HasFDerivAt
      (fun y => barlesConeBarrier M ε η s T x (y, z.2)) p z.1 := by
    have hn := ((hasFDerivAt_id (𝕜 := ℝ) z.1).sub_const x).norm_sq
    have hd := ((hasDerivAt_inv hD0).comp_hasFDerivAt z.1
      ((hasFDerivAt_const ((T - z.2) ^ 2) z.1).sub hn)).const_mul η
    convert (hasFDerivAt_const (M + ε * (z.2 - s)) z.1).add hd using 1
    ext w
    simp [p, D, u, div_eq_mul_inv]
    ring
  have htime : HasDerivAt (fun r => barlesConeBarrier M ε η s T x (z.1, r))
      (ε + 2 * η * (T - z.2) / D ^ 2) z.2 := by
    have hd := (hasDerivAt_const z.2 η).div
      ((((hasDerivAt_const z.2 T).sub (hasDerivAt_id z.2)).pow 2).sub_const (‖u‖ ^ 2)) hD0
    convert ((hasDerivAt_const z.2 M).add
      (((hasDerivAt_id z.2).sub_const s).const_mul ε)).add hd using 1 <;>
      simp [barlesConeBarrier, D, u] <;> ring
  have hnorm : ‖p‖ = 2 * η * ‖u‖ / D ^ 2 := by
    dsimp only [p]
    rw [norm_smul, norm_smul, innerSL_apply_norm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hη.le (sq_nonneg D)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  rw [hsp.fderiv, htime.deriv, hnorm]
  constructor
  · dsimp [D, u]
    ring
  · have hr : 0 < (T - z.2) - ‖z.1 - x‖ := by
      nlinarith [norm_nonneg (z.1 - x)]
    have hn : 0 ≤ 2 * η * ((T - z.2) - ‖z.1 - x‖) /
        ((T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2) ^ 2 := by positivity
    linarith

/-- Inventory `radius-right-limit`: for continuous data, enlarging a compact
ball by a sufficiently small radius changes its maximum by at most δ. -/
lemma barlesBallEnvelope_radius_right_limit
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (hg : Continuous g)
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hR : 0 ≤ R)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ h : ℝ, 0 ≤ h → h < ρ →
      barlesBallEnvelope g (x, R + h) ≤ barlesBallEnvelope g (x, R) + δ := by
  have huc := (isCompact_closedBall x (R + 1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  refine ⟨min 1 ρ, lt_min zero_lt_one hρ, ?_⟩
  intro h hh hsmall
  have hh1 : h < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hhρ : h < ρ := lt_of_lt_of_le hsmall (min_le_right _ _)
  obtain ⟨y, hy, he⟩ := barlesBallEnvelope_attains g hg x (R + h) (add_nonneg hR hh)
  obtain ⟨w, hxw, hwy⟩ := exists_dist_le_le hR hh
    (show dist x y ≤ h + R by simpa [Metric.mem_closedBall, dist_comm, add_comm] using hy)
  have hwball : w ∈ Metric.closedBall x R := by
    simpa [Metric.mem_closedBall, dist_comm] using hxw
  have hybig : y ∈ Metric.closedBall x (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hy
  have hwbig : w ∈ Metric.closedBall x (R + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hwball
  have hgy := hu y hybig w hwbig (by simpa [dist_comm] using hwy.trans_lt hhρ)
  have hgw := barlesBallEnvelope_mem_le g hg x w R hR hwball
  rw [Real.dist_eq] at hgy
  rw [← he]
  linarith [le_abs_self (g y - g w)]

/-- Inventory delta `supersolution-segment`: viscosity supersolutions
increase along every forward segment of speed at most one. The endpoint
at time zero is covered by the continuity in the dependency predicate. -/
lemma barles_supersolution_segment
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySupersolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (y b : EuclideanSpace ℝ (Fin 2)) (hb : ‖b‖ ≤ 1)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    v (y, s) ≤ v (y + (t - s) • b, t) := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    simp only [sub_self, zero_smul, add_zero, le_refl]
  have ht : 0 < t := lt_of_le_of_lt hs hlt
  by_contra hbad
  let e := y + (t - s) • b
  let g := v (y, s) - v (e, t)
  have hg : 0 < g := sub_pos.mpr (lt_of_not_ge hbad)
  let a := v (y, s) - g / 4
  have ha : a < v (y, s) := by dsimp [a]; linarith
  obtain ⟨r₀, hr₀, hrball⟩ := Metric.mem_nhds_iff.mp
    ((hv.1.continuousAt (x := (y, s))).preimage_mem_nhds (lt_mem_nhds ha))
  let r := r₀ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  let T := t + 1
  have htT : t < T := by dsimp [T]; linarith
  have hR : 0 < T - s := by linarith
  let ε := g / (4 * (T - s))
  let η := g / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun z =>
    z.1 - y - (z.2 - s) • b
  have hucont : Continuous u := by dsimp [u]; fun_prop
  let K := (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
    (y + (z.2 - s) • b + z.1, z.2)) ''
      (Metric.closedBall 0 r ×ˢ Set.Icc s T)
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r).prod isCompact_Icc).image
      (by fun_prop)
  obtain ⟨B, hB⟩ := (hK.image hv.1).bddBelow
  let N := |a| + |B| + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let C := N / r ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCr : C * r ^ 2 = N := by dsimp [C]; field_simp [hr.ne']
  let d := min ((T - t) / 2) (η / N)
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hd : 0 < d := by dsimp [d]; positivity
  have hdT : d < T - t := by
    have hh := min_le_left ((T - t) / 2) (η / N)
    dsimp [d]; linarith
  have hηd : N ≤ η / d := by
    apply (le_div_iff₀ hd).mpr
    have hh := (le_div_iff₀ hN).mp (min_le_right ((T - t) / 2) (η / N))
    dsimp [d] at *
    nlinarith
  let U := T - d
  have htU : t < U := by dsimp [U]; linarith
  have hUT : U < T := by dsimp [U]; linarith
  let A := {z : EuclideanSpace ℝ (Fin 2) × ℝ |
    s < z.2 ∧ z.2 < U ∧ ‖u z‖ < r}
  let O := {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.2 < T}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt hucont.norm continuous_const))
  have hO : IsOpen O := isOpen_lt continuous_snd continuous_const
  have hcl : ∀ z ∈ closure A, s ≤ z.2 ∧ z.2 ≤ U ∧ ‖u z‖ ≤ r := by
    apply closure_minimal
    · intro z hz
      exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
    · exact (isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter (isClosed_le hucont.norm continuous_const))
  have hclK : closure A ⊆ K := by
    intro z hz
    have hc := hcl z hz
    refine ⟨(u z, z.2), ⟨?_, hc.1, hc.2.1.trans hUT.le⟩, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hc.2.2
    · dsimp [u]
      ext
      · dsimp; abel
      · rfl
  have hcompact : IsCompact (closure A) := hK.of_isClosed_subset isClosed_closure hclK
  have hclO : closure A ⊆ O := fun z hz => (hcl z hz).2.1.trans_lt hUT
  have hboundary : ∀ z ∈ frontier A,
      barlesTubeBarrier a ε C η s T y b z ≤ v z := by
    intro z hz
    rw [hA.frontier_eq] at hz
    have hc := hcl z hz.1
    have hzT := hclO hz.1
    have hvB : B ≤ v z := hB ⟨z, hclK hz.1, rfl⟩
    have htime : 0 ≤ ε * (z.2 - s) := mul_nonneg hε.le (sub_nonneg.mpr hc.1)
    have hspace : 0 ≤ C * ‖u z‖ ^ 2 := mul_nonneg hC (sq_nonneg _)
    have hpole : 0 ≤ η / (T - z.2) := div_nonneg hη.le (sub_nonneg.mpr hzT.le)
    change a - ε * (z.2 - s) - C * ‖u z‖ ^ 2 - η / (T - z.2) ≤ v z
    by_cases hbottom : z.2 = s
    · have hdist : dist z (y, s) < r₀ := by
        rw [Prod.dist_eq, hbottom, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
        have hu : u z = z.1 - y := by simp [u, hbottom]
        rw [hu] at hc
        dsimp [r] at hc
        linarith [hc.2.2]
      have hav : a < v z := hrball hdist
      linarith
    · by_cases htop : z.2 = U
      · have hden : T - z.2 = d := by rw [htop]; dsimp [U]; ring
        rw [hden]
        dsimp [N] at hηd
        linarith [le_abs_self a, neg_le_abs B]
      · have hside : ‖u z‖ = r := by
          apply le_antisymm hc.2.2
          apply le_of_not_gt
          intro hside
          exact hz.2 ⟨lt_of_le_of_ne hc.1 (Ne.symm hbottom),
            lt_of_le_of_ne hc.2.1 htop, hside⟩
        rw [hside, hCr]
        dsimp [N]
        linarith [le_abs_self a, neg_le_abs B]
  have hcomp := barles_strict_supersolution_comparison v hv A O hA hcompact
    (fun z hz => lt_of_le_of_lt hs hz.1) hO hclO
    (barlesTubeBarrier a ε C η s T y b) (barlesTubeBarrier_C2 a ε C η s T y b)
    hboundary (by
      intro z hz
      have hj := barlesTubeBarrier_strict a ε C η s T hε hC hη y b hb z
        (hz.2.1.trans hUT)
      linarith [hj.1, hj.2])
  have he : u (e, t) = 0 := by dsimp [u, e]; abel
  have het : (e, t) ∈ A := ⟨hlt, htU, by simpa [he] using hr⟩
  have hh := hcomp (e, t) (subset_closure het)
  change a - ε * (t - s) - C * ‖u (e, t)‖ ^ 2 - η / (T - t) ≤ v (e, t) at hh
  rw [he] at hh
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hh
  have hεeq : ε * (T - s) = g / 4 := by dsimp [ε]; field_simp [hR.ne']
  have hηeq : η / (T - t) = g / 4 := by simp [η, T]
  have hεlt : ε * (t - s) < ε * (T - s) := mul_lt_mul_of_pos_left (by linarith) hε
  rw [hηeq] at hh
  dsimp [a] at hh
  dsimp [g] at *
  linarith

/-- Inventory `one-sided-cone-bounds`: subsolutions lie below the maximum
of their earlier time slice on the backward-cone base. Ambient continuity is
already part of the dependency predicate. -/
lemma barles_subsolution_cone_bound
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySubsolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (x : EuclideanSpace ℝ (Fin 2)) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    v (x, t) ≤ barlesBallEnvelope (fun y => v (y, s)) (x, t - s) := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    simp only [sub_self, barlesBallEnvelope_initial, le_refl]
  have ht : 0 < t := lt_of_le_of_lt hs hlt
  have hg : Continuous (fun y => v (y, s)) :=
    hv.1.comp (continuous_id.prodMk continuous_const)
  have henlarge : ∀ T : ℝ, t < T →
      v (x, t) ≤ barlesBallEnvelope (fun y => v (y, s)) (x, T - s) := by
    intro T htT
    let M := barlesBallEnvelope (fun y => v (y, s)) (x, T - s)
    by_contra hbad
    have hgap : 0 < v (x, t) - M := sub_pos.mpr (lt_of_not_ge hbad)
    have hR : 0 < T - s := by linarith
    have hTt : 0 < T - t := sub_pos.mpr htT
    let ε := (v (x, t) - M) / (4 * (T - s))
    let η := (v (x, t) - M) * (T - t) ^ 2 / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hη : 0 < η := by dsimp [η]; positivity
    let D : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z =>
      (T - z.2) ^ 2 - ‖z.1 - x‖ ^ 2
    have hDcont : Continuous D := by dsimp [D]; fun_prop
    let Bx := Metric.closedBall x (T - s) ×ˢ Set.Icc s T
    have hBx : IsCompact Bx := (isCompact_closedBall x (T - s)).prod isCompact_Icc
    obtain ⟨B, hB⟩ := (hBx.image hv.1).bddAbove
    let N := |B| + |M| + 1
    have hN : 0 < N := by dsimp [N]; positivity
    let d := min ((T - t) ^ 2 / 2) (η / N)
    have hd : 0 < d := by dsimp [d]; positivity
    have hdT : d < (T - t) ^ 2 := by
      have := min_le_left ((T - t) ^ 2 / 2) (η / N)
      dsimp [d]; nlinarith [sq_pos_of_pos (sub_pos.mpr htT)]
    have hηd : N ≤ η / d := by
      apply (le_div_iff₀ hd).mpr
      have hh := (le_div_iff₀ hN).mp (min_le_right ((T - t) ^ 2 / 2) (η / N))
      dsimp [d] at *
      nlinarith
    let A := {z : EuclideanSpace ℝ (Fin 2) × ℝ |
      s < z.2 ∧ z.2 < T ∧ d < D z}
    let O := {z : EuclideanSpace ℝ (Fin 2) × ℝ |
      z.2 < T ∧ 0 < D z}
    have hA : IsOpen A := (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter (isOpen_lt continuous_const hDcont))
    have hO : IsOpen O := (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const hDcont)
    have hcl : ∀ z ∈ closure A, s ≤ z.2 ∧ z.2 ≤ T ∧ d ≤ D z := by
      apply closure_minimal
      · intro z hz
        exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
      · exact (isClosed_le continuous_const continuous_snd).inter
          ((isClosed_le continuous_snd continuous_const).inter (isClosed_le continuous_const hDcont))
    have hclO : closure A ⊆ O := by
      intro z hz
      have hc := hcl z hz
      have hDz : 0 < D z := hd.trans_le hc.2.2
      have hzT : z.2 < T := by dsimp [D] at hDz; nlinarith [sq_nonneg ‖z.1 - x‖]
      exact ⟨hzT, hDz⟩
    have hclBx : closure A ⊆ Bx := by
      intro z hz
      have hc := hcl z hz
      have hDz := (hclO hz).2
      have hn : ‖z.1 - x‖ ≤ T - s := by
        dsimp [D] at hDz
        nlinarith [norm_nonneg (z.1 - x)]
      exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hn, hc.1, hc.2.1⟩
    have hcompact : IsCompact (closure A) := hBx.of_isClosed_subset isClosed_closure hclBx
    have hboundary : ∀ z ∈ frontier A,
        v z ≤ barlesConeBarrier M ε η s T x z := by
      intro z hz
      rw [hA.frontier_eq] at hz
      have hc := hcl z hz.1
      have hzO := hclO hz.1
      have hzBx := hclBx hz.1
      by_cases hbottom : z.2 = s
      · have hi := barlesBallEnvelope_mem_le (fun y => v (y, s)) hg x z.1 (T - s) hR.le hzBx.1
        have hnonneg : 0 ≤ η / D z := div_nonneg hη.le hzO.2.le
        change v z ≤ M + ε * (z.2 - s) + η / D z
        have hzs : z = (z.1, s) := by ext <;> simp [hbottom]
        rw [hzs] at hi ⊢ hnonneg
        dsimp only [Prod.snd]
        rw [sub_self, mul_zero, add_zero]
        exact hi.trans (le_add_of_nonneg_right hnonneg)
      · have hDeq : D z = d := by
          apply le_antisymm _ hc.2.2
          apply le_of_not_gt
          intro hltD
          exact hz.2 ⟨lt_of_le_of_ne hc.1 (Ne.symm hbottom), hzO.1, hltD⟩
        have hvB : v z ≤ B := hB ⟨z, hzBx, rfl⟩
        have htime : 0 ≤ ε * (z.2 - s) := mul_nonneg hε.le (sub_nonneg.mpr hc.1)
        change v z ≤ M + ε * (z.2 - s) + η / D z
        rw [hDeq]
        dsimp [N] at hηd
        linarith [le_abs_self B, neg_le_abs M]
    have hcomp := barles_strict_subsolution_comparison v hv A O hA hcompact
      (fun z hz => lt_of_le_of_lt hs hz.1) hO hclO
      (barlesConeBarrier M ε η s T x) (barlesConeBarrier_C2 M ε η s T x)
      hboundary (by
        intro z hz
        have hj := barlesConeBarrier_strict M ε η s T hε hη x z hz.2.1 (hd.trans hz.2.2)
        linarith [hj.1, hj.2])
    have hxt : (x, t) ∈ A := by
      refine ⟨hlt, htT, ?_⟩
      simpa [D] using hdT
    have hh := hcomp (x, t) (subset_closure hxt)
    have hηeq : η / (T - t) ^ 2 = (v (x, t) - M) / 4 := by
      dsimp [η]; field_simp [hTt.ne']
    have hεeq : ε * (T - s) = (v (x, t) - M) / 4 := by
      dsimp [ε]; field_simp [hR.ne']
    have hεlt : ε * (t - s) < ε * (T - s) := mul_lt_mul_of_pos_left (by linarith) hε
    change v (x, t) ≤ M + ε * (t - s) + η / ((T - t) ^ 2 - ‖x - x‖ ^ 2) at hh
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hh
    rw [hηeq] at hh
    linarith
  by_contra hbad
  let δ := (v (x, t) - barlesBallEnvelope (fun y => v (y, s)) (x, t - s)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [lt_of_not_ge hbad]
  obtain ⟨ρ, hρ, hradius⟩ := barlesBallEnvelope_radius_right_limit
    (fun y => v (y, s)) hg x (t - s) (sub_nonneg.mpr hst) δ hδ
  have hlarge := henlarge (t + ρ / 2) (by linarith)
  have hsmall := hradius (ρ / 2) (by linarith) (by linarith)
  have heq : t + ρ / 2 - s = (t - s) + ρ / 2 := by ring
  rw [heq] at hlarge
  dsimp [δ] at hsmall
  linarith

/-- Inventory `one-sided-cone-bounds`: supersolutions dominate the earlier
slice's maximum. No representation or comparison is assumed in `hv`. -/
lemma barles_supersolution_cone_bound
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : IsFirstOrderHJViscositySupersolution
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2} (fun p => -‖p‖) v)
    (x : EuclideanSpace ℝ (Fin 2)) (s t : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    barlesBallEnvelope (fun y => v (y, s)) (x, t - s) ≤ v (x, t) := by
  rcases hst.eq_or_lt with heq | hlt
  · subst t
    simp only [sub_self, barlesBallEnvelope_initial, le_refl]
  · have hR : 0 < t - s := sub_pos.mpr hlt
    have hcont : Continuous (fun y => v (y, s)) :=
      hv.1.comp (continuous_id.prodMk continuous_const)
    obtain ⟨y, hy, he⟩ := barlesBallEnvelope_attains _ hcont x (t - s) hR.le
    let b := (t - s)⁻¹ • (x - y)
    have hb : ‖b‖ ≤ 1 := by
      have hd : ‖x - y‖ ≤ t - s := by simpa [dist_eq_norm, norm_sub_rev] using hy
      have hm := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hR.le)
      simpa [b, norm_smul, Real.norm_eq_abs, abs_of_pos hR, hR.ne'] using hm
    have hseg := barles_supersolution_segment v hv y b hb s t hs hst
    have hend : y + (t - s) • b = x := by
      simp [b, smul_smul, hR.ne']
    rw [hend, he] at hseg
    exact hseg

/-- Inventory `parallel-set-front`: positive-time strict superlevel. -/
lemma barlesBallEnvelope_profile_superlevel
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty)
    (t : ℝ) (ht : 0 < t) :
    {x | 1 < barlesBallEnvelope (barlesRegionProfile Ω) (x, t)} =
      {x | Metric.infDist x Ω < t} := by
  have hg := barlesRegionProfile_lipschitz Ω
  have hinit := barlesRegionProfile_superlevel Ω hΩ hne hcne
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, heq⟩ := barlesBallEnvelope_attains _ hg.continuous x t ht.le
    have hyΩ : y ∈ Ω := by
      rw [← hinit]
      change 1 < barlesRegionProfile Ω y
      rw [heq]
      exact hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ y hyΩ
    have hxy : dist x y ≤ t := by simpa [Metric.mem_closedBall, dist_comm] using hy
    obtain ⟨w, hxw, hwy⟩ := exists_dist_lt_lt ht hε
      (show dist x y < ε + t by linarith)
    have hwΩ : w ∈ Ω := hball (by simpa [Metric.mem_ball] using hwy)
    exact (Metric.infDist_le_dist_of_mem hwΩ).trans_lt hxw
  · intro hx
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).mp hx
    have hygt : 1 < barlesRegionProfile Ω y := by
      have : y ∈ {z | 1 < barlesRegionProfile Ω z} := by rw [hinit]; exact hy
      exact this
    exact hygt.trans_le (barlesBallEnvelope_mem_le _ hg.continuous x y t ht.le
      (by simpa [Metric.mem_closedBall, dist_comm] using hxy.le))

/-- Inventory `parallel-set-front`: positive-time level equals the distance
level, independently of any arbitrary viscosity solution. -/
lemma barlesBallEnvelope_profile_level
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty)
    (t : ℝ) (ht : 0 < t) :
    {x | barlesBallEnvelope (barlesRegionProfile Ω) (x, t) = 1} =
      {x | Metric.infDist x Ω = t} := by
  have hg := barlesRegionProfile_lipschitz Ω
  have hs := barlesBallEnvelope_profile_superlevel Ω hΩ hne hcne t ht
  have hi := barlesRegionProfile_level Ω hΩ hne hcne
  ext x
  constructor
  · intro hx
    have hnlt : ¬ Metric.infDist x Ω < t := by
      intro hlt
      have : x ∈ {z | 1 < barlesBallEnvelope (barlesRegionProfile Ω) (z, t)} := by
        rw [hs]; exact hlt
      change 1 < barlesBallEnvelope (barlesRegionProfile Ω) (x, t) at this
      rw [hx] at this
      exact lt_irrefl _ this
    obtain ⟨y, hy, heq⟩ := barlesBallEnvelope_attains _ hg.continuous x t ht.le
    have hyfront : y ∈ frontier Ω := by
      rw [← hi]
      exact heq.trans hx
    have hd := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := Ω)
    rw [Metric.infDist_zero_of_mem_closure (frontier_subset_closure hyfront), zero_add] at hd
    have hxy : dist x y ≤ t := by simpa [Metric.mem_closedBall, dist_comm] using hy
    exact le_antisymm (hd.trans hxy) (le_of_not_gt hnlt)
  · intro hx
    have hle : barlesBallEnvelope (barlesRegionProfile Ω) (x, t) ≤ 1 := by
      apply le_of_not_gt
      intro hgt
      have : x ∈ {z | Metric.infDist z Ω < t} := by rw [← hs]; exact hgt
      change Metric.infDist x Ω < t at this
      rw [hx] at this
      exact lt_irrefl _ this
    obtain ⟨y, hy, hxy⟩ := isClosed_closure.exists_infDist_eq_dist hne.closure x
    rw [Metric.infDist_closure, hx] at hxy
    have hyge : 1 ≤ barlesRegionProfile Ω y := by
      by_cases hyΩ : y ∈ Ω
      · have : y ∈ {z | 1 < barlesRegionProfile Ω z} := by
          rw [barlesRegionProfile_superlevel Ω hΩ hne hcne]; exact hyΩ
        exact this.le
      · have hyfront : y ∈ frontier Ω := by
          rw [hΩ.frontier_eq]
          exact ⟨hy, hyΩ⟩
        have : y ∈ {z | barlesRegionProfile Ω z = 1} := by rw [hi]; exact hyfront
        exact this.ge
    apply le_antisymm hle
    exact hyge.trans (barlesBallEnvelope_mem_le _ hg.continuous x y t ht.le
      (by rw [Metric.mem_closedBall, dist_comm, ← hxy]))

/-- Inventory `parallel-set-front`: the boundary of an open offset is its
positive distance level. -/
lemma barles_parallelSet_frontier
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hcne : Ωᶜ.Nonempty)
    (t : ℝ) (ht : 0 < t) :
    frontier {x | Metric.infDist x Ω < t} =
      {x | Metric.infDist x Ω = t} := by
  have hopen : IsOpen {x | Metric.infDist x Ω < t} :=
    isOpen_lt (Metric.continuous_infDist_pt Ω) continuous_const
  have hclosed : IsClosed {x | Metric.infDist x Ω ≤ t} :=
    isClosed_le (Metric.continuous_infDist_pt Ω) continuous_const
  rw [hopen.frontier_eq]
  ext x
  constructor
  · intro hx
    have hsub : closure {y | Metric.infDist y Ω < t} ⊆
        {y | Metric.infDist y Ω ≤ t} :=
      closure_minimal (by
        intro y hy
        exact le_of_lt (show Metric.infDist y Ω < t from hy)) hclosed
    have hle : Metric.infDist x Ω ≤ t := hsub hx.1
    exact le_antisymm hle (le_of_not_gt hx.2)
  · intro hx
    refine ⟨Metric.mem_closure_iff.mpr ?_, ?_⟩
    · intro ε hε
      obtain ⟨z, hz, hxz⟩ := (Metric.infDist_lt_iff hne).mp
        (show Metric.infDist x Ω < t + ε by change Metric.infDist x Ω = t at hx; linarith)
      obtain ⟨y, hxy, hyz⟩ := exists_dist_lt_lt hε ht hxz
      exact ⟨y, (Metric.infDist_le_dist_of_mem hz).trans_lt hyz, hxy⟩
    · change ¬ Metric.infDist x Ω < t
      change Metric.infDist x Ω = t at hx
      rw [hx]
      exact lt_irrefl t

private lemma barlesLevelSetSolution_envelope
    (c : PlanarMovingCurveSetting)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : BarlesLevelSetSolution c v)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (ht : 0 ≤ t) :
    v (x, t) = barlesBallEnvelope (barlesInitialProfile c) (x, t) := by
  have hi : (fun y => v (y, 0)) = barlesInitialProfile c := funext hv.initial
  apply le_antisymm
  · simpa only [hi, sub_zero] using
      barles_subsolution_cone_bound v hv.viscosity.1 x 0 t (le_refl 0) ht
  · simpa only [hi, sub_zero] using
      barles_supersolution_cone_bound v hv.viscosity.2 x 0 t (le_refl 0) ht

/-- Existence of the viscosity evolution from the specified profile. -/
theorem barles_levelSet_exists (c : PlanarMovingCurveSetting) :
    ∃ v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
      BarlesLevelSetSolution c v := by
  have hg : LipschitzWith 2 (barlesInitialProfile c) :=
    barlesRegionProfile_lipschitz (c.interior 0)
  have hcont := barlesBallEnvelope_continuous _ 2 hg
  refine ⟨barlesBallEnvelope (barlesInitialProfile c), ?_⟩
  constructor
  · constructor
    · refine ⟨hcont, ?_⟩
      intro x t ht φ p q hφ heq htouch hp hq
      have hpos : 0 < t := (interior_subset ht : (x, t) ∈ {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2})
      have hineq := barlesBallEnvelope_upper_test _ 2 hg x t hpos φ p q
        hφ heq htouch hp hq
      linarith
    · refine ⟨hcont, ?_⟩
      intro x t ht φ p q hφ heq htouch hp hq
      have hpos : 0 < t := (interior_subset ht : (x, t) ∈ {z : EuclideanSpace ℝ (Fin 2) × ℝ | 0 < z.2})
      have hineq := barlesBallEnvelope_lower_test _ 2 hg x t hpos φ p q
        hφ heq htouch hp hq
      linarith
  · exact barlesBallEnvelope_initial _

/-- Uniqueness of the viscosity solution of the initial-value problem,
on the physical time half-line. -/
theorem barles_levelSet_unique (c : PlanarMovingCurveSetting)
    (v w : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : BarlesLevelSetSolution c v) (hw : BarlesLevelSetSolution c w) :
    ∀ x t, 0 ≤ t → v (x, t) = w (x, t) := by
  intro x t ht
  exact (barlesLevelSetSolution_envelope c v hv x t ht).trans
    (barlesLevelSetSolution_envelope c w hw x t ht).symm

/-- The resulting burnt regions obey the particle-persistence entropy
rule in `rem_1`, including when their fronts have no graph parametrization. -/
theorem barles_levelSet_burnt_persists (c : PlanarMovingCurveSetting)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : BarlesLevelSetSolution c v) :
    ∀ (x : EuclideanSpace ℝ (Fin 2)) (tStar t : ℝ),
      0 ≤ tStar → tStar < t →
      ({y | 1 < v (y, tStar)}.indicator (fun _ => (1 : ℝ))) x = 1 →
      ({y | 1 < v (y, t)}.indicator (fun _ => (1 : ℝ))) x = 1 := by
  change BurntRegionPersistence (fun t => {y | 1 < v (y, t)})
  apply (burntRegionPersistence_iff_nested _).mpr
  intro a b ha hab x hx
  have hg : LipschitzWith 2 (barlesInitialProfile c) :=
    barlesRegionProfile_lipschitz (c.interior 0)
  have hm := barlesBallEnvelope_mono _ 2 hg x a b ha hab
  rw [← barlesLevelSetSolution_envelope c v hv x a ha,
    ← barlesLevelSetSolution_envelope c v hv x b (ha.trans hab)] at hm
  exact lt_of_lt_of_le hx hm

/-- The front `γ(t) = ∂Ω_t` is the `1`-level set of the viscosity
evolution; here `Ω_t` is its burnt strict superlevel set. -/
theorem barles_levelSet_front (c : PlanarMovingCurveSetting)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (hv : BarlesLevelSetSolution c v) :
    ∀ t, 0 ≤ t →
      frontier {x | 1 < v (x, t)} = {x | v (x, t) = 1} := by
  intro t ht
  have ho := barles_initialRegion_open c
  have hn := barles_initialRegion_nonempty c
  have hc := barles_initialRegion_compl_nonempty c
  rcases ht.eq_or_lt with heq | hpos
  · subst t
    simp_rw [hv.initial, barlesInitialProfile]
    rw [barlesRegionProfile_superlevel _ ho hn hc, barlesRegionProfile_level _ ho hn hc]
  · have hvrep : (fun x => v (x, t)) =
        (fun x => barlesBallEnvelope (barlesRegionProfile (c.interior 0)) (x, t)) :=
      funext (fun x => barlesLevelSetSolution_envelope c v hv x t hpos.le)
    change frontier {x | 1 < (fun x => v (x, t)) x} =
      {x | (fun x => v (x, t)) x = 1}
    rw [hvrep, barlesBallEnvelope_profile_superlevel _ ho hn hc t hpos,
      barlesBallEnvelope_profile_level _ ho hn hc t hpos]
    exact barles_parallelSet_frontier _ ho hn hc t hpos

end OsherSethian1988
