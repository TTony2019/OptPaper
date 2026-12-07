import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_3
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_5
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_thm_2

open Filter
open scoped ContDiff

/-! The paper only considers the forward half-line.  We retain total functions
for convenient use with filters, but impose the differential equation only on
`[0, ∞)`. -/
def IsHBFSystemOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v a : ℝ → H) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasDerivWithinAt x (v t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt v (a t) S t) ∧
    ∀ t ∈ S, a t + lambda • v t + g • data.gradPhi (x t) = 0

def HasHBFAsymptotics {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (g : ℝ) (x v a : ℝ → H) : Prop :=
  ∃ E_inf : ℝ, (∀ s t, 0 ≤ s → s ≤ t → hbfEnergy data.Phi g x v t ≤ hbfEnergy data.Phi g x v s) ∧
    Tendsto (hbfEnergy data.Phi g x v) Filter.atTop (nhds E_inf) ∧
    BddAbove ((fun t : ℝ => ‖v t‖) '' Set.Ici 0) ∧
    MeasureTheory.IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0) ∧
    (Bornology.IsBounded (x '' Set.Ici 0) → Tendsto v Filter.atTop (nhds 0) ∧
      BddAbove ((fun t => ‖a t‖) '' Set.Ici 0) ∧ Tendsto a Filter.atTop (nhds 0) ∧
      Tendsto (fun t => data.gradPhi (x t)) Filter.atTop (nhds 0) ∧
      Tendsto (fun t => data.Phi (x t)) Filter.atTop (nhds (E_inf / g)))

private theorem hbf_phi_comp_hasDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (x : ℝ → H) {t : ℝ} {v : H}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => data.Phi (x s)) (inner ℝ (data.gradPhi (x t)) v) t := by
  have hphi : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t) :=
    ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hcomp := hphi.comp_hasDerivAt t hx
  have hlinear : HasDerivAt (fun s : ℝ => x t + s • v) v 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add (x t))
  have hphi' : HasFDerivAt data.Phi (fderiv ℝ data.Phi (x t)) (x t + (0 : ℝ) • v) := by
    simpa using hphi
  have hline : HasDerivAt (fun s : ℝ => data.Phi (x t + s • v))
      (fderiv ℝ data.Phi (x t) v) 0 := by
    simpa [Function.comp_def] using hphi'.comp_hasDerivAt 0 hlinear
  have hgradient := data.gradPhi_is_gradient (x t) v
  have hderiv : fderiv ℝ data.Phi (x t) v = inner ℝ (data.gradPhi (x t)) v :=
    hline.unique hgradient
  simpa [Function.comp_def, hderiv] using hcomp

private theorem hbf_energy_hasDeriv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v a : ℝ → H) {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v (a t) t)
    (hode : a t + lambda • v t + g • data.gradPhi (x t) = 0) :
    HasDerivAt (hbfEnergy data.Phi g x v) (-lambda * ‖v t‖ ^ 2) t := by
  have hnorm := hv.norm_sq
  have hphi := hbf_phi_comp_hasDeriv data x hx
  have hsum := (hnorm.const_mul (1 / 2 : ℝ)).add (hphi.const_mul g)
  have ha : a t = -lambda • v t - g • data.gradPhi (x t) := by
    calc
      a t = (a t + lambda • v t + g • data.gradPhi (x t)) -
          (lambda • v t + g • data.gradPhi (x t)) := by abel
      _ = -lambda • v t - g • data.gradPhi (x t) := by rw [hode]; module
  have hscalar :
      (1 / 2 : ℝ) * (2 * inner ℝ (v t) (a t)) +
          g * inner ℝ (data.gradPhi (x t)) (v t) = -lambda * ‖v t‖ ^ 2 := by
    rw [ha, inner_sub_right, inner_smul_right, inner_smul_right,
      ← real_inner_comm (data.gradPhi (x t)) (v t), real_inner_self_eq_norm_sq]
    ring
  convert hsum.congr_deriv hscalar using 1

private theorem hbf_firstOrder_radial_lipschitz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) :
    ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ p q : H × H, ‖p‖ ≤ R → ‖q‖ ≤ R →
        ‖hbfFirstOrderField data lambda g p - hbfFirstOrderField data lambda g q‖ ≤
          L * ‖p - q‖ := by
  intro R hR
  obtain ⟨C, hC0, hC⟩ := data.grad_lipschitz_on_bounded R hR
  refine ⟨1 + |lambda| + |g| * C, by positivity, ?_⟩
  intro p q hp hq
  have hp1 : ‖p.1‖ ≤ R := by
    rw [Prod.norm_def] at hp
    exact le_trans (le_max_left _ _) hp
  have hp2 : ‖p.2‖ ≤ R := by
    rw [Prod.norm_def] at hp
    exact le_trans (le_max_right _ _) hp
  have hq1 : ‖q.1‖ ≤ R := by
    rw [Prod.norm_def] at hq
    exact le_trans (le_max_left _ _) hq
  have hq2 : ‖q.2‖ ≤ R := by
    rw [Prod.norm_def] at hq
    exact le_trans (le_max_right _ _) hq
  have hgrad : ‖data.gradPhi p.1 - data.gradPhi q.1‖ ≤ C * ‖p.1 - q.1‖ :=
    hC p.1 q.1 hp1 hq1
  have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hd2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  rw [show hbfFirstOrderField data lambda g p - hbfFirstOrderField data lambda g q =
      (p.2 - q.2, -lambda • (p.2 - q.2) - g • (data.gradPhi p.1 - data.gradPhi q.1)) by
        simp [hbfFirstOrderField]; module, Prod.norm_def]
  apply max_le
  · calc
      ‖p.2 - q.2‖ ≤ ‖p - q‖ := hd2
      _ = 1 * ‖p - q‖ := by ring
      _ ≤ (1 + |lambda| + |g| * C) * ‖p - q‖ := by
        have hn : 0 ≤ ‖p - q‖ := norm_nonneg _
        apply mul_le_mul_of_nonneg_right _ hn
        have hgc : 0 ≤ |g| * C := mul_nonneg (abs_nonneg g) hC0
        linarith [abs_nonneg lambda]
  · calc
      ‖-lambda • (p.2 - q.2) - g • (data.gradPhi p.1 - data.gradPhi q.1)‖ ≤
          ‖-lambda • (p.2 - q.2)‖ + ‖g • (data.gradPhi p.1 - data.gradPhi q.1)‖ :=
        norm_sub_le _ _
      _ = |lambda| * ‖p.2 - q.2‖ + |g| * ‖data.gradPhi p.1 - data.gradPhi q.1‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |lambda| * ‖p - q‖ + |g| * (C * ‖p - q‖) := by
        gcongr
        exact le_trans hgrad (mul_le_mul_of_nonneg_left hd1 hC0)
      _ ≤ (1 + |lambda| + |g| * C) * ‖p - q‖ := by
        have hn : 0 ≤ ‖p - q‖ := norm_nonneg _
        nlinarith [abs_nonneg lambda, abs_nonneg g, hC0]

/-- The energy is bounded below by the lower bound of the potential. -/
theorem hbf_energy_lower_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (g m : ℝ) (hg : 0 ≤ g)
    (hm : ∀ z : H, m ≤ data.Phi z) (x v : ℝ → H) (t : ℝ) :
    g * m ≤ hbfEnergy data.Phi g x v t := by
  dsimp [hbfEnergy]
  have hphi : g * m ≤ g * data.Phi (x t) :=
    mul_le_mul_of_nonneg_left (hm (x t)) hg
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by positivity
  linarith

/-- Finite-time energy dissipation, separated from the continuation argument.
This is the form used to turn the pointwise energy derivative into the
forward estimates in `hbf_global_existence_energy`. -/
theorem hbf_energy_interval_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v : ℝ → H) {s t : ℝ}
    (hst : s ≤ t)
    (hcont : ContinuousOn (hbfEnergy data.Phi g x v) (Set.Icc s t))
    (hderiv : ∀ u ∈ Set.Ioo s t,
      HasDerivAt (hbfEnergy data.Phi g x v) (-lambda * ‖v u‖ ^ 2) u)
    (hint : IntervalIntegrable (fun u : ℝ => ‖v u‖ ^ 2) MeasureTheory.volume s t) :
    hbfEnergy data.Phi g x v t - hbfEnergy data.Phi g x v s =
      -lambda * ∫ u in s..t, ‖v u‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont hderiv
    (hint.const_mul (-lambda))

/-- The finite-time displacement formula for a differentiable HBF position. -/
theorem hbf_position_interval_identity
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x v : ℝ → H) {s t : ℝ} (hst : s ≤ t)
    (hcont : ContinuousOn x (Set.Icc s t))
    (hderiv : ∀ u ∈ Set.Ioo s t, HasDerivAt x (v u) u)
    (hint : IntervalIntegrable v MeasureTheory.volume s t) :
    x t - x s = ∫ u in s..t, v u := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont hderiv hint

private theorem hbf_ode_eqOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {u w : ℝ → E} {s t : ℝ} (hst : s ≤ t)
    (hu : ∀ r ∈ Set.Icc s t, HasDerivWithinAt u (F (u r)) (Set.Ici r) r)
    (hw : ∀ r ∈ Set.Icc s t, HasDerivWithinAt w (F (w r)) (Set.Ici r) r)
    (huc : ContinuousOn u (Set.Icc s t)) (hwc : ContinuousOn w (Set.Icc s t))
    (hinit : u s = w s) : Set.EqOn u w (Set.Icc s t) := by
  have hb := (isCompact_Icc.image_of_continuousOn huc).isBounded.union
    (isCompact_Icc.image_of_continuousOn hwc).isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : E)
  have hmemu (r) (hr : r ∈ Set.Icc s t) : u r ∈ Metric.closedBall (0 : E) R :=
    hR (Or.inl ⟨r, hr, rfl⟩)
  have hmemw (r) (hr : r ∈ Set.Icc s t) : w r ∈ Metric.closedBall (0 : E) R :=
    hR (Or.inr ⟨r, hr, rfl⟩)
  have hR0 : 0 ≤ R := le_trans (norm_nonneg (u s))
    (by simpa using Metric.mem_closedBall.mp (hmemu s ⟨le_rfl, hst⟩))
  obtain ⟨L, hL0, hL⟩ := hF R hR0
  have hLip : LipschitzOnWith ⟨L, hL0⟩ F (Metric.closedBall (0 : E) R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm_sub] using
      hL x y (by simpa using Metric.mem_closedBall.mp hx)
        (by simpa using Metric.mem_closedBall.mp hy)
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hLip) huc
    (fun r hr => hu r (Set.Ico_subset_Icc_self hr))
    (fun r hr => hmemu r (Set.Ico_subset_Icc_self hr)) hwc
    (fun r hr => hw r (Set.Ico_subset_Icc_self hr))
    (fun r hr => hmemw r (Set.Ico_subset_Icc_self hr)) hinit

private theorem hbf_uniform_local_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    (R : ℝ) (hR : 0 ≤ R) : ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (z : E), ‖z‖ ≤ R →
      ∃ w : ℝ → E, w s = z ∧
        ∀ t ∈ Set.Ioo (s - ε) (s + ε), HasDerivAt w (F (w t)) t := by
  obtain ⟨L, hL0, hL⟩ := hF (R + 1) (by positivity)
  let B := L * (R + 1) + ‖F 0‖
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  let ε := 1 / (B + 1) / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, fun s z hz => ?_⟩
  have hnorm (u : E) (hu : u ∈ Metric.closedBall z 1) : ‖u‖ ≤ R + 1 := by
    have hu' : ‖u - z‖ ≤ 1 := by simpa [dist_eq_norm_sub] using hu
    linarith [norm_le_norm_sub_add u z]
  have hbound (u : E) (hu : u ∈ Metric.closedBall z 1) : ‖F u‖ ≤ B := by
    calc
      ‖F u‖ ≤ ‖F u - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖u‖ + ‖F 0‖ := by
        gcongr
        simpa using hL u 0 (hnorm u hu) (by simpa using (show 0 ≤ R + 1 by positivity))
      _ ≤ B := by dsimp [B]; gcongr; exact hnorm u hu
  have hlip : LipschitzOnWith ⟨L, hL0⟩ F (Metric.closedBall z 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    simpa only [dist_eq_norm_sub] using hL u v (hnorm u hu) (hnorm v hv)
  have htime : B * max ((s + ε) - s) (s - (s - ε)) ≤ 1 := by
    rw [show (s + ε) - s = ε by ring, show s - (s - ε) = ε by ring, max_self]
    dsimp [ε]
    field_simp
    nlinarith
  let pl := IsPicardLindelof.of_time_independent (tmin := s - ε) (tmax := s + ε)
    (t₀ := ⟨s, by constructor <;> linarith⟩)
    (a := 1) (r := 0) (L := ⟨B, hB0⟩) (K := ⟨L, hL0⟩) hbound hlip
    (by simpa using htime)
  obtain ⟨w, hw, hderiv⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨w, hw, fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

private theorem hbf_maximal_contains_forward
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} (hF : ∀ R : ℝ, 0 ≤ R → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F x - F y‖ ≤ L * ‖x - y‖)
    {y0 : E} {y : ℝ → E} {I : Set ℝ} (hmax : IsMaximalODESolution F y0 y I)
    (hbounded : ∀ b : ℝ, 0 ≤ b → ∃ R, 0 ≤ R ∧
      ∀ t ∈ I ∩ Set.Icc 0 b, ‖y t‖ ≤ R) : Set.Ici 0 ⊆ I := by
  classical
  obtain ⟨hopen, hconn, hzero, hy0, hy⟩ := hmax.1
  intro b hb
  by_contra hbI
  let S := I ∩ Set.Icc (0 : ℝ) b
  have hS : S.Nonempty := ⟨0, hzero, le_rfl, hb⟩
  have hSb : BddAbove S := ⟨b, fun _ ht => ht.2.2⟩
  let B := sSup S
  have hBb : B ≤ b := csSup_le hS (fun _ ht => ht.2.2)
  obtain ⟨R, hR, hbound⟩ := hbounded b hb
  obtain ⟨ε, hε, hlocal⟩ := hbf_uniform_local_solution hF R hR
  obtain ⟨s, hs, hsB⟩ := exists_lt_of_lt_csSup hS (show B - ε < B by linarith)
  have hBend : B < s + ε := by linarith
  obtain ⟨w, hw, hw'⟩ := hlocal s (y s) (hbound s hs)
  let J := Set.Ioo s (s + ε)
  let z : ℝ → E := fun t => if t ∈ I then y t else w t
  have hJopen : IsOpen J := isOpen_Ioo
  have hslice : Set.EqOn y w (I ∩ J) := by
    intro t ht
    have hst : s ≤ t := le_of_lt ht.2.1
    have hIccI := hconn.Icc_subset hs.1 ht.1
    have hIccW : Set.Icc s t ⊆ Set.Ioo (s - ε) (s + ε) := by
      intro r hr
      exact ⟨by linarith [hr.1], lt_of_le_of_lt hr.2 ht.2.2⟩
    exact hbf_ode_eqOn_Icc hF hst
      (fun r hr => (hy r (hIccI hr)).hasDerivWithinAt)
      (fun r hr => (hw' r (hIccW hr)).hasDerivWithinAt)
      (HasDerivAt.continuousOn fun r hr => hy r (hIccI hr))
      (HasDerivAt.continuousOn fun r hr => hw' r (hIccW hr))
      hw.symm ⟨hst, le_rfl⟩
  have hzI : Set.EqOn z y I := fun t ht => if_pos ht
  have hzJ : Set.EqOn z w J := by
    intro t ht
    by_cases h : t ∈ I
    · simpa only [z, if_pos h] using hslice ⟨h, ht⟩
    · exact if_neg h
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hopen s hs.1
  let r := s + min d ε / 2
  have hsr : s < r := by dsimp [r]; have := lt_min hd hε; linarith
  have hrJ : r ∈ J := ⟨hsr, by dsimp [r]; linarith [min_le_right d ε]⟩
  have hrI : r ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsr)]
    dsimp [r]
    linarith [min_le_left d ε])
  have hsol : IsODESolutionOn F y0 z (I ∪ J) := by
    refine ⟨hopen.union hJopen, IsPreconnected.union' ⟨r, hrI, hrJ⟩ hconn
      (convex_Ioo s (s + ε)).isPreconnected, Or.inl hzero, (hzI hzero).trans hy0, ?_⟩
    intro t ht
    rcases ht with ht | ht
    · rw [hzI ht]
      exact (hy t ht).congr_of_eventuallyEq (Filter.mem_of_superset (hopen.mem_nhds ht)
        fun _ hu => hzI hu)
    · rw [hzJ ht]
      exact (hw' t ⟨by linarith [ht.1], ht.2⟩).congr_of_eventuallyEq
        (Filter.mem_of_superset (hJopen.mem_nhds ht) fun _ hu => hzJ hu)
  have hJI := hmax.2 z (I ∪ J) hsol Set.subset_union_left hzI
  have hsleB : s ≤ B := le_csSup hSb hs
  by_cases h : b < s + ε
  · exact hbI (hJI (Or.inr ⟨lt_of_le_of_ne hs.2.2 (fun e => hbI (e ▸ hs.1)), h⟩))
  · let t := (B + (s + ε)) / 2
    have htJ : t ∈ J := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have htS : t ∈ S := ⟨hJI (Or.inr htJ), by linarith [htJ.1, hs.2.1],
      le_trans (le_of_lt htJ.2) (le_of_not_gt h)⟩
    have htB := le_csSup hSb htS
    dsimp [t] at htB
    linarith

/-- A velocity with a uniform modulus of continuity cannot carry a fixed
positive amount of kinetic energy on arbitrarily late intervals. -/
private theorem hbf_velocity_decay
    {H : Type*} [NormedAddCommGroup H] {v : ℝ → H} {E : ℝ → ℝ} {l e L : ℝ}
    (hl : 0 < l) (hL : 0 ≤ L) (hE : Tendsto E atTop (nhds e))
    (hK : ContinuousOn (fun t => ‖v t‖ ^ 2) (Set.Ici 0))
    (hLip : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖v t - v s‖ ≤ L * (t - s))
    (hId : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      E t - E s = -l * ∫ r in s..t, ‖v r‖ ^ 2) : Tendsto v atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  let δ := η / (2 * (1 + L))
  have hden : 0 < 2 * (1 + L) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδeq : δ * (2 * (1 + L)) = η := div_mul_cancel₀ _ hden.ne'
  have hLδ : L * δ ≤ η / 2 := by nlinarith
  have hshift : Tendsto (fun t : ℝ => t + δ) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b - δ)] with t ht
    linarith
  have htail : Tendsto (fun t => E t - E (t + δ)) atTop (nhds 0) := by
    simpa only [sub_self, Function.comp_def] using hE.sub (hE.comp hshift)
  have hmass : 0 < l * ((η / 2) ^ 2 * δ) := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 htail _ hmass
  refine ⟨max T 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have htt : t ≤ t + δ := by linarith
  rw [dist_zero_right]
  by_contra! hbig
  have hpt (r : ℝ) (hr : r ∈ Set.Icc t (t + δ)) : (η / 2) ^ 2 ≤ ‖v r‖ ^ 2 := by
    have hdist := hLip t r ht0 hr.1
    have hmul := mul_le_mul_of_nonneg_left (show r - t ≤ δ by linarith [hr.2]) hL
    have htri := norm_le_norm_sub_add (v t) (v r)
    rw [norm_sub_rev] at htri
    have : η / 2 ≤ ‖v r‖ := by linarith
    nlinarith
  have hcont : ContinuousOn (fun r => ‖v r‖ ^ 2) (Set.uIcc t (t + δ)) := by
    rw [Set.uIcc_of_le htt]
    exact hK.mono fun r hr => ht0.trans hr.1
  have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) htt
    (intervalIntegrable_const (c := (η / 2) ^ 2)) hcont.intervalIntegrable hpt
  have hlow' : (η / 2) ^ 2 * δ ≤ ∫ r in t..t + δ, ‖v r‖ ^ 2 := by
    simpa [mul_comm] using hlow
  have hid := hId t (t + δ) ht0 htt
  have hlt := hT t htT
  change dist (E t - E (t + δ)) 0 < _ at hlt
  rw [Real.dist_eq, sub_zero] at hlt
  linarith [mul_le_mul_of_nonneg_left hlow' hl.le, le_abs_self (E t - E (t + δ))]

/-- A function converging to zero has vanishing derivative when the derivative
has a uniform Lipschitz bound on the forward half-line. -/
private theorem hbf_derivative_decay
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {v a : ℝ → H} {L : ℝ}
    (hL : 0 ≤ L) (hv : Tendsto v atTop (nhds 0))
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt v (a t) t)
    (hLip : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ‖a t - a s‖ ≤ L * (t - s)) :
    Tendsto a atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro η hη
  let δ := η / (2 * (1 + L))
  have hden : 0 < 2 * (1 + L) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδeq : δ * (2 * (1 + L)) = η := div_mul_cancel₀ _ hden.ne'
  have hLδ : L * δ ≤ η / 2 := by nlinarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hv (η * δ / 4) (by positivity)
  refine ⟨max T 0, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have htt : t ≤ t + δ := by linarith
  let w := fun r : ℝ => v r - r • a t
  have hw (r : ℝ) (hr : r ∈ Set.Icc t (t + δ)) :
      HasDerivWithinAt w (a r - a t) (Set.Icc t (t + δ)) r := by
    simpa [w] using ((hd r (ht0.trans hr.1)).sub
      ((hasDerivAt_id r).smul_const (a t))).hasDerivWithinAt
  have hwb (r : ℝ) (hr : r ∈ Set.Icc t (t + δ)) : ‖a r - a t‖ ≤ L * δ :=
    (hLip t r ht0 hr.1).trans
      (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hL)
  have herr := (convex_Icc t (t + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hw hwb ⟨le_rfl, htt⟩ ⟨htt, le_rfl⟩
  have heq : w (t + δ) - w t = (v (t + δ) - v t) - δ • a t := by
    dsimp [w]
    module
  rw [heq, add_sub_cancel_left, Real.norm_of_nonneg hδ.le] at herr
  have h1 := hT t htT
  have h2 := hT (t + δ) (htT.trans htt)
  rw [dist_zero_right] at h1 h2 ⊢
  have habs : δ * ‖a t‖ < δ * η := by
    calc
      δ * ‖a t‖ = ‖δ • a t‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
      _ ≤ ‖δ • a t - (v (t + δ) - v t)‖ + ‖v (t + δ) - v t‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ L * δ * δ + (‖v (t + δ)‖ + ‖v t‖) := by
        rw [norm_sub_rev (δ • a t)]
        exact add_le_add herr (norm_sub_le _ _)
      _ < δ * η := by linarith [mul_le_mul_of_nonneg_right hLδ hδ.le]
  exact lt_of_mul_lt_mul_left habs hδ.le

/-- Agreement of the initial position and velocity determines the trajectory
and its two derivatives on the forward half-line. -/
theorem hbf_forward_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} {lambda g : ℝ} {x v a y w b : ℝ → H}
    (hx : IsHBFSystemOn data lambda g x v a (Set.Ici 0))
    (hy : IsHBFSystemOn data lambda g y w b (Set.Ici 0))
    (hx0 : x 0 = y 0) (hv0 : v 0 = w 0) :
    Set.EqOn x y (Set.Ici 0) ∧ Set.EqOn v w (Set.Ici 0) ∧ Set.EqOn a b (Set.Ici 0) := by
  let F := hbfFirstOrderField data lambda g
  have hacc {u U A : ℝ → H} (h : IsHBFSystemOn data lambda g u U A (Set.Ici 0))
      {t : ℝ} (ht : 0 ≤ t) : A t = -lambda • U t - g • data.gradPhi (u t) := by
    calc
      A t = (A t + lambda • U t + g • data.gradPhi (u t)) -
          (lambda • U t + g • data.gradPhi (u t)) := by abel
      _ = _ := by rw [h.2.2 t ht]; module
  have hderiv {u U A : ℝ → H} (h : IsHBFSystemOn data lambda g u U A (Set.Ici 0))
      {t : ℝ} (ht : 0 ≤ t) :
      HasDerivWithinAt (fun r => (u r, U r)) (F (u t, U t)) (Set.Ici 0) t := by
    simpa only [F, hbfFirstOrderField, hacc h ht] using (h.1 t ht).prodMk (h.2.1 t ht)
  have hp (t : ℝ) (ht : 0 ≤ t) : (x t, v t) = (y t, w t) := by
    exact hbf_ode_eqOn_Icc (hbf_firstOrder_radial_lipschitz data lambda g) ht
      (fun r hr => (hderiv hx hr.1).mono (Set.Ici_subset_Ici.mpr hr.1))
      (fun r hr => (hderiv hy hr.1).mono (Set.Ici_subset_Ici.mpr hr.1))
      (fun r hr => (hderiv hx hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (fun r hr => (hderiv hy hr.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
      (Prod.ext hx0 hv0) (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)
  refine ⟨fun t ht => congrArg Prod.fst (hp t ht), fun t ht => congrArg Prod.snd (hp t ht),
    fun t ht => ?_⟩
  have hs : x t = y t := congrArg Prod.fst (hp t ht)
  have hv : v t = w t := congrArg Prod.snd (hp t ht)
  rw [hacc hx ht, hacc hy ht, hs, hv]

/-- The differential equation and continuity of the gradient give forward
`C²` regularity, with right derivatives at the initial time. -/
theorem hbf_forward_contDiffOn
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} {lambda g : ℝ} {x v a : ℝ → H}
    (h : IsHBFSystemOn data lambda g x v a (Set.Ici 0)) :
    ContDiffOn ℝ 2 x (Set.Ici 0) := by
  have hgrad : Continuous data.gradPhi := by
    rw [continuous_iff_continuousAt]
    intro z
    let R := ‖z‖ + 1
    obtain ⟨L, hL, hLip⟩ := data.grad_lipschitz_on_bounded R (by dsimp [R]; positivity)
    have hl : LipschitzOnWith ⟨L, hL⟩ data.gradPhi (Metric.closedBall 0 R) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro p hp q hq
      simpa only [dist_eq_norm_sub] using
        hLip p q (by simpa using Metric.mem_closedBall.mp hp)
          (by simpa using Metric.mem_closedBall.mp hq)
    have hb : Metric.closedBall (0 : H) R ∈ nhds z :=
      Metric.closedBall_mem_nhds_of_mem (by simp [R])
    exact (hl.continuousOn z (mem_of_mem_nhds hb)).continuousAt hb
  have hxc : ContinuousOn x (Set.Ici 0) := fun t ht => (h.1 t ht).continuousWithinAt
  have hvc : ContinuousOn v (Set.Ici 0) := fun t ht => (h.2.1 t ht).continuousWithinAt
  have hac : ContinuousOn a (Set.Ici 0) := by
    refine ((hvc.const_smul (-lambda)).sub
      ((hgrad.comp_continuousOn hxc).const_smul g)).congr fun t ht => ?_
    change a t = -lambda • v t - g • data.gradPhi (x t)
    have he := h.2.2 t ht
    calc
      a t = (a t + lambda • v t + g • data.gradPhi (x t)) -
          (lambda • v t + g • data.gradPhi (x t)) := by abel
      _ = _ := by rw [he]; module
  have hv : ContDiffOn ℝ 1 v (Set.Ici 0) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).2
      ⟨fun t ht => (h.2.1 t ht).differentiableWithinAt, hac.congr fun t ht => ?_⟩
    exact (h.2.1 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht => (h.1 t ht).differentiableWithinAt, by simp,
    hv.congr fun t ht => ?_⟩
  exact (h.1 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)


theorem hbf_global_existence_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda g : ℝ) (hlambda : 0 < lambda) (hg : 0 < g)
    (x0 v0 : H) : ∃! x : ℝ → H, (∀ t, t ≤ 0 → x t = x0) ∧ x 0 = x0 ∧
      ∃ v a : ℝ → H, (∀ t, t ≤ 0 → v t = v0) ∧ (∀ t, t < 0 → a t = 0) ∧
        v 0 = v0 ∧ IsHBFSystemOn data lambda g x v a (Set.Ici 0) ∧
        HasHBFAsymptotics data g x v a := by
  have hCL :=
    cauchy_lipschitz_banach (hbfFirstOrderField data lambda g)
      (hbf_firstOrder_radial_lipschitz data lambda g) (x0, v0)
  obtain ⟨y, I, hmax, _, _⟩ := hCL
  let X : ℝ → H := fun t => (y t).1
  let V : ℝ → H := fun t => (y t).2
  let A : ℝ → H := fun t => -lambda • V t - g • data.gradPhi (X t)
  have hIconn : IsPreconnected I := hmax.1.2.1
  have h0I : (0 : ℝ) ∈ I := hmax.1.2.2.1
  have hy0 : y 0 = (x0, v0) := hmax.1.2.2.2.1
  have hyderiv : ∀ t ∈ I,
      HasDerivAt y (hbfFirstOrderField data lambda g (y t)) t :=
    hmax.1.2.2.2.2
  have hXderiv : ∀ t ∈ I, HasDerivAt X (V t) t := by
    intro t ht
    simpa [X, V, hbfFirstOrderField] using
      ((ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp t (hyderiv t ht))
  have hVderiv : ∀ t ∈ I, HasDerivAt V (A t) t := by
    intro t ht
    simpa [V, A, X, hbfFirstOrderField] using
      ((ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp t (hyderiv t ht))
  have hAode : ∀ t ∈ I,
      A t + lambda • V t + g • data.gradPhi (X t) = 0 := by
    intro t ht
    dsimp [A]
    module
  have hEderiv : ∀ t ∈ I,
      HasDerivAt (hbfEnergy data.Phi g X V) (-lambda * ‖V t‖ ^ 2) t := by
    intro t ht
    exact hbf_energy_hasDeriv data lambda g X V A (hXderiv t ht) (hVderiv t ht)
      (hAode t ht)
  obtain ⟨m, hm⟩ := data.bounded_below
  have hF := hbf_firstOrder_radial_lipschitz data lambda g
  have hEmono : ∀ s t, s ∈ I → t ∈ I → s ≤ t →
      hbfEnergy data.Phi g X V t ≤ hbfEnergy data.Phi g X V s := by
    intro s t hs ht hst
    have hsub := hIconn.Icc_subset hs ht
    have hderiv : ∀ r ∈ Set.Icc s t,
        HasDerivAt (hbfEnergy data.Phi g X V) (-lambda * ‖V r‖ ^ 2) r :=
      fun r hr => hEderiv r (hsub hr)
    have hmono := antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (HasDerivAt.continuousOn hderiv)
      (fun r hr => (hderiv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => by
        rw [(hderiv r (interior_subset hr)).deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlambda.le) (sq_nonneg _))
    exact hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  let D := hbfEnergy data.Phi g X V 0 - g * m
  have hD : 0 ≤ D :=
    sub_nonneg.mpr (hbf_energy_lower_bound data g m hg.le hm X V 0)
  let C := 2 * D + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hVbound (t : ℝ) (htI : t ∈ I) (ht : 0 ≤ t) : ‖V t‖ ≤ C := by
    have hpot := mul_le_mul_of_nonneg_left (hm (X t)) hg.le
    have henergy := hEmono 0 t h0I htI ht
    dsimp [hbfEnergy] at henergy
    dsimp [C, D, hbfEnergy]
    nlinarith [sq_nonneg (‖V t‖ - 1)]
  have hforward : Set.Ici 0 ⊆ I := by
    apply hbf_maximal_contains_forward hF hmax
    intro b hb
    refine ⟨‖X 0‖ + C * b + C, by positivity, ?_⟩
    intro t ht
    have hs := hIconn.Icc_subset h0I ht.1
    have hdisp := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hXderiv r (hs hr)).hasDerivWithinAt)
      (fun r hr => hVbound r (hs hr) hr.1) ⟨le_rfl, ht.2.1⟩ ⟨ht.2.1, le_rfl⟩
    simp only [sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.2.1] at hdisp
    have hx : ‖X t‖ ≤ ‖X 0‖ + C * b := by
      have hCb := mul_le_mul_of_nonneg_left ht.2.2 hC
      linarith [norm_le_norm_sub_add (X t) (X 0)]
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by dsimp [X] at hx; linarith, by
      have := hVbound t ht.1 ht.2.1
      dsimp [V] at this
      linarith [norm_nonneg (X 0), mul_nonneg hC hb]⟩
  let x : ℝ → H := fun t => if 0 ≤ t then X t else x0
  let v : ℝ → H := fun t => if 0 ≤ t then V t else v0
  let a : ℝ → H := fun t => if 0 ≤ t then A t else 0
  have hx (t : ℝ) (ht : 0 ≤ t) : x t = X t := if_pos ht
  have hv (t : ℝ) (ht : 0 ≤ t) : v t = V t := if_pos ht
  have ha (t : ℝ) (ht : 0 ≤ t) : a t = A t := if_pos ht
  have hx0 : x 0 = x0 := by rw [hx _ le_rfl]; exact congrArg Prod.fst hy0
  have hv0 : v 0 = v0 := by rw [hv _ le_rfl]; exact congrArg Prod.snd hy0
  have hsys : IsHBFSystemOn data lambda g x v a (Set.Ici 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [hv t ht]
      exact (hXderiv t (hforward ht)).hasDerivWithinAt.congr
        (fun r hr => hx r hr) (hx t ht)
    · intro t ht
      rw [ha t ht]
      exact (hVderiv t (hforward ht)).hasDerivWithinAt.congr
        (fun r hr => hv r hr) (hv t ht)
    · intro t ht
      rw [hx t ht, hv t ht, ha t ht]
      exact hAode t (hforward ht)
  refine ⟨x, ⟨?_, hx0, v, a, ?_, ?_, hv0, hsys, ?_⟩, ?_⟩
  · intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · exact if_neg (not_le.mpr h)
    · exact hx0
  · intro t ht
    rcases lt_or_eq_of_le ht with h | rfl
    · exact if_neg (not_le.mpr h)
    · exact hv0
  · intro t ht
    exact if_neg (not_le.mpr ht)
  · let energy := hbfEnergy data.Phi g X V
    let kinetic := fun r : ℝ => ‖V r‖ ^ 2
    have hmono : ∀ s t, 0 ≤ s → s ≤ t → energy t ≤ energy s :=
      fun s t hs hst => hEmono s t (hforward hs) (hforward (hs.trans hst)) hst
    let Eplus : ℝ → ℝ := fun t => energy (max 0 t)
    have hplus : Antitone Eplus := fun s t hst =>
      hmono _ _ (le_max_left _ _) (max_le_max le_rfl hst)
    have hbelow : BddBelow (Set.range Eplus) := ⟨g * m, by
      rintro _ ⟨t, rfl⟩
      exact hbf_energy_lower_bound data g m hg.le hm X V _⟩
    let E_inf : ℝ := ⨅ t, Eplus t
    have hlarge : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
    have hElim : Tendsto energy atTop (nhds E_inf) :=
      (tendsto_atTop_ciInf hplus hbelow).congr' (hlarge.mono fun t ht => by
        simp [Eplus, max_eq_right ht])
    have henergy (t : ℝ) (ht : 0 ≤ t) : hbfEnergy data.Phi g x v t = energy t := by
      simp only [energy, hbfEnergy, hx t ht, hv t ht]
    have hKcont : ContinuousOn kinetic (Set.Ici 0) :=
      (HasDerivAt.continuousOn fun t ht => hVderiv t (hforward ht)).norm.pow 2
    have hKseg (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
        ContinuousOn kinetic (Set.uIcc s t) :=
      hKcont.mono fun _ hr => (le_min hs ht).trans hr.1
    have hintegral (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
        energy t - energy s = -lambda * ∫ r in s..t, kinetic r := by
      have hsub : Set.Icc s t ⊆ I := fun r hr => hforward (hs.trans hr.1)
      exact hbf_energy_interval_identity data lambda g X V hst
        (HasDerivAt.continuousOn fun r hr => hEderiv r (hsub hr))
        (fun r hr => hEderiv r (hsub (Set.Ioo_subset_Icc_self hr)))
        ((hKseg s t hs (hs.trans hst)).intervalIntegrable)
    have hKint : MeasureTheory.IntegrableOn kinetic (Set.Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded
        (D / lambda) 0 (b := fun t : ℝ => t) ?_ tendsto_id ?_
      · intro t
        by_cases ht : 0 ≤ t
        · exact ((hKseg 0 t le_rfl ht).intervalIntegrable).1
        · rw [Set.Ioc_eq_empty (fun h => ht h.le)]
          exact MeasureTheory.integrableOn_empty
      · filter_upwards [hlarge] with t ht
        have he := hintegral 0 t le_rfl ht
        have hb := hbf_energy_lower_bound data g m hg.le hm X V t
        have hnorm : (fun r => ‖kinetic r‖) = kinetic := by
          funext r
          exact Real.norm_of_nonneg (sq_nonneg _)
        rw [hnorm, le_div_iff₀ hlambda]
        dsimp [D, energy] at *
        nlinarith
    refine ⟨E_inf, ?_, ?_, ⟨C, ?_⟩, ?_, ?_⟩
    · intro s t hs hst
      rw [henergy s hs, henergy t (hs.trans hst)]
      exact hmono s t hs hst
    · exact hElim.congr' (hlarge.mono fun t ht => (henergy t ht).symm)
    · rintro _ ⟨t, ht, rfl⟩
      change ‖v t‖ ≤ C
      rw [hv t ht]
      exact hVbound t (hforward ht) ht
    · exact hKint.congr_fun (fun t ht => by simp only [kinetic, hv t ht]) measurableSet_Ici
    · intro hbx
      obtain ⟨R, hR⟩ := hbx.subset_closedBall (0 : H)
      have hXbound (t : ℝ) (ht : 0 ≤ t) : ‖X t‖ ≤ R := by
        have hmem := Metric.mem_closedBall.mp (hR ⟨t, ht, rfl⟩)
        simpa only [hx t ht, dist_zero_right] using hmem
      have hR0 := (norm_nonneg (X 0)).trans (hXbound 0 le_rfl)
      obtain ⟨K, hK0, hK⟩ := data.grad_lipschitz_on_bounded R hR0
      let G := K * R + ‖data.gradPhi 0‖
      have hG : 0 ≤ G := by dsimp [G]; positivity
      have hgrad (t : ℝ) (ht : 0 ≤ t) : ‖data.gradPhi (X t)‖ ≤ G := by
        calc
          ‖data.gradPhi (X t)‖ ≤ ‖data.gradPhi (X t) - data.gradPhi 0‖ +
              ‖data.gradPhi 0‖ := norm_le_norm_sub_add _ _
          _ ≤ K * ‖X t‖ + ‖data.gradPhi 0‖ := by
            gcongr
            simpa using hK (X t) 0 (hXbound t ht) (by simpa using hR0)
          _ ≤ G := by dsimp [G]; gcongr; exact hXbound t ht
      let M := |lambda| * C + |g| * G
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hAbound (t : ℝ) (ht : 0 ≤ t) : ‖A t‖ ≤ M := by
        dsimp [A, M]
        calc
          _ ≤ ‖-lambda • V t‖ + ‖g • data.gradPhi (X t)‖ := norm_sub_le _ _
          _ = |lambda| * ‖V t‖ + |g| * ‖data.gradPhi (X t)‖ := by
            simp [norm_smul, Real.norm_eq_abs]
          _ ≤ _ := by
            gcongr
            · exact hVbound t (hforward ht) ht
            · exact hgrad t ht
      have hspeed {f f' : ℝ → H} {B : ℝ}
          (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
          (hb : ∀ t : ℝ, 0 ≤ t → ‖f' t‖ ≤ B)
          (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ‖f t - f s‖ ≤ B * (t - s) := by
        have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r hr => (hd r (hs.trans hr.1)).hasDerivWithinAt)
          (fun r hr => hb r (hs.trans hr.1)) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
        simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hst)] using h
      have hXlip := hspeed (fun t ht => hXderiv t (hforward ht))
        (fun t ht => hVbound t (hforward ht) ht)
      have hVlip := hspeed (fun t ht => hVderiv t (hforward ht)) hAbound
      let N := |lambda| * M + |g| * (K * C)
      have hN : 0 ≤ N := by dsimp [N]; positivity
      have hAlip (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
          ‖A t - A s‖ ≤ N * (t - s) := by
        let grad := fun r => data.gradPhi (X r)
        have hgrad' : ‖grad t - grad s‖ ≤ K * (C * (t - s)) :=
          (hK (X t) (X s) (hXbound t (hs.trans hst)) (hXbound s hs)).trans
            (mul_le_mul_of_nonneg_left (hXlip s t hs hst) hK0)
        rw [show A t - A s = -lambda • (V t - V s) - g • (grad t - grad s) by
          dsimp [A, grad]
          module]
        calc
          _ ≤ ‖-lambda • (V t - V s)‖ + ‖g • (grad t - grad s)‖ := norm_sub_le _ _
          _ = |lambda| * ‖V t - V s‖ + |g| * ‖grad t - grad s‖ := by
            simp [norm_smul, Real.norm_eq_abs]
          _ ≤ |lambda| * (M * (t - s)) + |g| * (K * (C * (t - s))) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hVlip s t hs hst) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hgrad' (abs_nonneg _))
          _ = N * (t - s) := by dsimp [N]; ring
      have hVlim := hbf_velocity_decay hlambda hM hElim hKcont hVlip hintegral
      have hAlim := hbf_derivative_decay hN hVlim
        (fun t ht => hVderiv t (hforward ht)) hAlip
      have hglim : Tendsto (fun t => data.gradPhi (X t)) atTop (nhds 0) := by
        have h := (hAlim.add (hVlim.const_smul lambda)).const_smul (-g⁻¹)
        simp only [smul_zero, add_zero] at h
        refine h.congr fun t => ?_
        have heq : A t + lambda • V t = (-g) • data.gradPhi (X t) := by
          dsimp [A]
          module
        rw [heq, smul_smul, show -g⁻¹ * -g = 1 by field_simp, one_smul]
      have hPlim : Tendsto (fun t => data.Phi (X t)) atTop (nhds (E_inf / g)) := by
        have hkin : Tendsto (fun t => (1 / 2 : ℝ) * ‖V t‖ ^ 2) atTop (nhds 0) := by
          simpa using (hVlim.norm.pow 2).const_mul (1 / 2 : ℝ)
        have hp := (hElim.sub hkin).div_const g
        rw [sub_zero] at hp
        refine hp.congr fun t => ?_
        dsimp [energy, hbfEnergy]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hg.ne']
      refine ⟨hVlim.congr' (hlarge.mono fun t ht => (hv t ht).symm), ⟨M, ?_⟩,
        hAlim.congr' (hlarge.mono fun t ht => (ha t ht).symm),
        hglim.congr' (hlarge.mono fun t ht => congrArg data.gradPhi (hx t ht).symm),
        hPlim.congr' (hlarge.mono fun t ht => congrArg data.Phi (hx t ht).symm)⟩
      rintro _ ⟨t, ht, rfl⟩
      change ‖a t‖ ≤ M
      rw [ha t ht]
      exact hAbound t ht
  · intro z hz
    obtain ⟨hzneg, hz0, w, c, _, _, hw0, hzw, _⟩ := hz
    have heq := (hbf_forward_unique hzw hsys (hz0.trans hx0.symm) (hw0.trans hv0.symm)).1
    ext t
    by_cases ht : 0 ≤ t
    · exact heq ht
    · rw [hzneg t (le_of_lt (lt_of_not_ge ht))]
      exact (if_neg ht).symm

/-- The three assertions of Theorem 3.1 on the forward half-line. -/
theorem hbf_theorem_3_1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda g : ℝ) (hlambda : 0 < lambda) (hg : 0 < g) :
    (∀ x0 v0 : H, ∃! x : ℝ → H, (∀ t, t ≤ 0 → x t = x0) ∧
      ContDiffOn ℝ 2 x (Set.Ici 0) ∧
      ∃ v a : ℝ → H, v 0 = v0 ∧ IsHBFSystemOn data lambda g x v a (Set.Ici 0)) ∧
    (∀ x v a : ℝ → H, IsHBFSystemOn data lambda g x v a (Set.Ici 0) →
      BddBelow (hbfEnergy data.Phi g x v '' Set.Ici 0) ∧ HasHBFAsymptotics data g x v a) := by
  constructor
  · intro x0 v0
    obtain ⟨x, ⟨hxneg, hx0, v, a, _, _, hv0, hsys, _⟩, _⟩ :=
      hbf_global_existence_energy data lambda g hlambda hg x0 v0
    refine ⟨x, ⟨hxneg, hbf_forward_contDiffOn hsys, v, a, hv0, hsys⟩, ?_⟩
    rintro z ⟨hzneg, _, w, b, hw0, hz⟩
    have hforward := (hbf_forward_unique hz hsys
      ((hzneg 0 le_rfl).trans hx0.symm) (hw0.trans hv0.symm)).1
    funext t
    by_cases ht : 0 ≤ t
    · exact hforward ht
    · have ht' := (lt_of_not_ge ht).le
      exact (hzneg t ht').trans (hxneg t ht').symm
  · intro x v a hsys
    obtain ⟨m, hm⟩ := data.bounded_below
    refine ⟨⟨g * m, ?_⟩, ?_⟩
    · rintro _ ⟨t, _, rfl⟩
      exact hbf_energy_lower_bound data g m hg.le hm x v t
    obtain ⟨y, ⟨_, hy0, w, b, _, _, hw0, hy, hlim⟩, _⟩ :=
      hbf_global_existence_energy data lambda g hlambda hg (x 0) (v 0)
    obtain ⟨hxy, hvw, hab⟩ := hbf_forward_unique hsys hy hy0.symm hw0.symm
    have henergy : Set.EqOn (hbfEnergy data.Phi g x v) (hbfEnergy data.Phi g y w)
        (Set.Ici 0) := fun t ht => by simp only [hbfEnergy, hxy ht, hvw ht]
    have hlarge : ∀ᶠ t : ℝ in atTop, t ∈ Set.Ici 0 := eventually_ge_atTop 0
    obtain ⟨e, hmono, he, hvb, hi, hbounded⟩ := hlim
    refine ⟨e, ?_, he.congr' (hlarge.mono fun _ ht => (henergy ht).symm), ?_, ?_, ?_⟩
    · intro s t hs hst
      rw [henergy hs, henergy (hs.trans hst)]
      exact hmono s t hs hst
    · rw [show (fun t => ‖v t‖) '' Set.Ici 0 = (fun t => ‖w t‖) '' Set.Ici 0 from
        (show Set.EqOn (fun t => ‖v t‖) (fun t => ‖w t‖) (Set.Ici 0) from
          fun _ ht => congrArg norm (hvw ht)).image_eq]
      exact hvb
    · exact hi.congr_fun (fun _ ht => by simp only [hvw ht]) measurableSet_Ici
    · intro hbx
      rw [hxy.image_eq] at hbx
      obtain ⟨hwlim, hbb, hblim, hgrad, hPhi⟩ := hbounded hbx
      refine ⟨hwlim.congr' (hlarge.mono fun _ ht => (hvw ht).symm), ?_,
        hblim.congr' (hlarge.mono fun _ ht => (hab ht).symm),
        hgrad.congr' (hlarge.mono fun _ ht => congrArg data.gradPhi (hxy ht).symm),
        hPhi.congr' (hlarge.mono fun _ ht => congrArg data.Phi (hxy ht).symm)⟩
      rw [show (fun t => ‖a t‖) '' Set.Ici 0 = (fun t => ‖b t‖) '' Set.Ici 0 from
        (show Set.EqOn (fun t => ‖a t‖) (fun t => ‖b t‖) (Set.Ici 0) from
          fun _ ht => congrArg norm (hab ht)).image_eq]
      exact hbb
