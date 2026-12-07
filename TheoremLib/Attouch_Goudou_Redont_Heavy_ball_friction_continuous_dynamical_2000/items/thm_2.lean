import Foundation.Differentiation.ODE
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_4
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_6
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_prop_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_2

open Filter
open scoped Gradient

private def hbfField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) (p : H × H) : H × H :=
  (p.2, -(lambda • p.2) - data.gradPhi p.1)

private theorem hbfField_lipschitzOn_balls
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda R : ℝ) (hR : 0 ≤ R) :
    ∃ K : NNReal, LipschitzOnWith K (hbfField data lambda) (Metric.closedBall 0 R) := by
  obtain ⟨C, hC, hgrad⟩ := data.grad_lipschitz_on_bounded R hR
  refine ⟨⟨1 + |lambda| + C, by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  have hp' : ‖p‖ ≤ R := by simpa using Metric.mem_closedBall.mp hp
  have hq' : ‖q‖ ≤ R := by simpa using Metric.mem_closedBall.mp hq
  have hp1 : ‖p.1‖ ≤ R := (norm_fst_le _).trans hp'
  have hq1 : ‖q.1‖ ≤ R := (norm_fst_le _).trans hq'
  have hd1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
  have hd2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
  simp only [dist_eq_norm_sub]
  rw [show hbfField data lambda p - hbfField data lambda q =
      (p.2 - q.2, -(lambda • (p.2 - q.2)) - (data.gradPhi p.1 - data.gradPhi q.1)) by
        simp [hbfField]; module, Prod.norm_def]
  apply max_le
  · calc
      ‖p.2 - q.2‖ ≤ ‖p - q‖ := hd2
      _ ≤ (1 + |lambda| + C) * ‖p - q‖ := by
        simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 1 + |lambda| + C by
          linarith [abs_nonneg lambda]) (norm_nonneg (p - q))
  · calc
      ‖-(lambda • (p.2 - q.2)) - (data.gradPhi p.1 - data.gradPhi q.1)‖ ≤
          |lambda| * ‖p.2 - q.2‖ + ‖data.gradPhi p.1 - data.gradPhi q.1‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using
          norm_sub_le (-(lambda • (p.2 - q.2))) (data.gradPhi p.1 - data.gradPhi q.1)
      _ ≤ |lambda| * ‖p - q‖ + C * ‖p - q‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hd2 (abs_nonneg lambda))
          ((hgrad p.1 q.1 hp1 hq1).trans (mul_le_mul_of_nonneg_left hd1 hC))
      _ ≤ (1 + |lambda| + C) * ‖p - q‖ := by
        rw [add_mul, add_mul, one_mul]
        linarith [norm_nonneg (p - q)]

private theorem hbf_energy_derivative_of_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) (Y : ℝ → H × H) {t : ℝ}
    (hY : HasDerivAt Y (hbfField data lambda (Y t)) t) :
    HasDerivAt (hbfEnergy data.Phi 1 (fun s => (Y s).1) (fun s => (Y s).2))
      (-lambda * ‖(Y t).2‖ ^ 2) t := by
  have hx : HasDerivAt (fun s => (Y s).1) (Y t).2 t := hY.fst
  have hv : HasDerivAt (fun s => (Y s).2) (-(lambda • (Y t).2) - data.gradPhi (Y t).1) t :=
    hY.snd
  have hp : HasFDerivAt data.Phi (fderiv ℝ data.Phi (Y t).1) (Y t).1 :=
    ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => (Y t).1 + s • (Y t).2) (Y t).2 0 := by
    simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (Y t).2).const_add (Y t).1)
  have hp' : HasFDerivAt data.Phi (fderiv ℝ data.Phi (Y t).1) ((Y t).1 + (0 : ℝ) • (Y t).2) := by
    simpa using hp
  have hscalar := (hp'.comp_hasDerivAt 0 hline).unique
    (data.gradPhi_is_gradient (Y t).1 (Y t).2)
  have hpotential := (hp.comp_hasDerivAt t hx).congr_deriv hscalar
  have hderiv := (hv.norm_sq.const_mul (1 / 2 : ℝ)).add hpotential
  convert hderiv using 1
  · ext s
    simp [hbfEnergy, Function.comp_def]
  · rw [inner_sub_right, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (Y t).2 (data.gradPhi (Y t).1)]
    ring

private theorem hbfField_locallyLipschitz
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) : LocallyLipschitz (hbfField data lambda) := by
  intro p
  let R := ‖p‖ + 1
  obtain ⟨K, hK⟩ := hbfField_lipschitzOn_balls data lambda R (by dsimp [R]; positivity)
  have hp : p ∈ Metric.ball 0 R := by simp [Metric.mem_ball, R]
  exact ⟨K, Metric.closedBall 0 R,
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hp) Metric.ball_subset_closedBall, hK⟩

private theorem hbf_global_forward_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda) (y0 : H × H) :
    ∃ Y : ℝ → H × H, IsClassicalSolutionOn (hbfField data lambda) y0 (Set.Ici 0) Y := by
  let F := hbfField data lambda
  have hF : ∀ p, ∃ U ∈ nhds p, ∃ L : ℝ, 0 ≤ L ∧
      ∀ q ∈ U, ∀ r ∈ U, ‖F q - F r‖ ≤ L * ‖q - r‖ := by
    intro p
    obtain ⟨K, U, hU, hK⟩ := hbfField_locallyLipschitz data lambda p
    exact ⟨U, hU, K, K.coe_nonneg, fun q hq r hr => hK.norm_sub_le hq hr⟩
  obtain ⟨Tmax, Y, hmax, _, hcontinue⟩ := cauchy_lipschitz_continuation F y0 hF
  induction Tmax using WithTop.recTopCoe with
  | top =>
      exact ⟨Y, by simpa using hmax.2.1⟩
  | coe T =>
      have hT : 0 < T := by simpa using hmax.1
      have hY (t : ℝ) (ht : t ∈ Set.Ico 0 T) : HasDerivAt Y (F (Y t)) t :=
        hmax.2.1.2.2 t ⟨ht.1, by exact_mod_cast ht.2⟩
      let E := hbfEnergy data.Phi 1 (fun s => (Y s).1) (fun s => (Y s).2)
      have hE (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
          HasDerivAt E (-lambda * ‖(Y t).2‖ ^ 2) t :=
        hbf_energy_derivative_of_state data lambda Y (hY t ht)
      have hanti : AntitoneOn E (Set.Ico 0 T) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
          (fun t ht => (hE t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hE t (interior_subset ht)).hasDerivWithinAt)
          (fun t _ => by have := sq_nonneg ‖(Y t).2‖; nlinarith)
      obtain ⟨m, hm⟩ := data.bounded_below
      let C := 2 * (E 0 - m) + 1
      have hvel (t : ℝ) (ht : t ∈ Set.Ico 0 T) : ‖(Y t).2‖ ≤ C := by
        have hEt := hanti (show (0 : ℝ) ∈ Set.Ico 0 T from ⟨le_rfl, hT⟩) ht ht.1
        simp only [E, hbfEnergy, one_mul] at hEt
        dsimp [C, E, hbfEnergy]
        simp only [one_mul]
        nlinarith [hm (Y t).1, sq_nonneg (‖(Y t).2‖ - 1)]
      have hC : 0 ≤ C := (norm_nonneg _).trans (hvel 0 ⟨le_rfl, hT⟩)
      have hpos (t : ℝ) (ht : t ∈ Set.Ico 0 T) :
          ‖(Y t).1 - (Y 0).1‖ ≤ C * t := by
        have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T :=
          fun r hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
        have hderiv (r : ℝ) (hr : r ∈ Set.Icc 0 t) :
            HasDerivWithinAt (fun s => (Y s).1) (Y r).2 (Set.Icc 0 t) r := by
          have hd : HasDerivAt (fun s => (Y s).1) (Y r).2 r := (hY r (hsub hr)).fst
          exact hd.hasDerivWithinAt
        simpa [abs_of_nonneg ht.1] using
          (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
            (fun r hr => hvel r (hsub hr)) (Set.left_mem_Icc.mpr ht.1)
            (Set.right_mem_Icc.mpr ht.1)
      let R := max (‖(Y 0).1‖ + C * T) C
      have hR : 0 ≤ R := hC.trans (le_max_right _ _)
      have hstate (t : ℝ) (ht : t ∈ Set.Ico 0 T) : ‖Y t‖ ≤ R := by
        rw [Prod.norm_def]
        exact max_le
          ((norm_le_norm_sub_add (Y t).1 (Y 0).1).trans
            ((by linarith [hpos t ht, mul_le_mul_of_nonneg_left ht.2.le hC] :
              ‖(Y t).1 - (Y 0).1‖ + ‖(Y 0).1‖ ≤ ‖(Y 0).1‖ + C * T).trans
              (le_max_left _ _)))
          ((hvel t ht).trans (le_max_right _ _))
      obtain ⟨K, hK⟩ := hbfField_lipschitzOn_balls data lambda R hR
      obtain ⟨l, hl⟩ := tendsto_at_right_of_norm_deriv_le hT
        (show 0 ≤ (K : ℝ) * R + ‖F 0‖ by positivity)
        (fun t ht0 htT => hY t ⟨ht0, htT⟩) (by
          intro t ht0 htT
          have ht := hstate t ⟨ht0, htT⟩
          have hdiff := hK.norm_sub_le
            (show Y t ∈ Metric.closedBall 0 R by simpa [Metric.mem_closedBall, dist_zero_right])
            (Metric.mem_closedBall_self hR)
          have hdiff' : ‖F (Y t) - F 0‖ ≤ (K : ℝ) * ‖Y t‖ := by simpa using hdiff
          exact (norm_le_norm_sub_add (F (Y t)) (F 0)).trans
            (add_le_add (hdiff'.trans (mul_le_mul_of_nonneg_left ht K.coe_nonneg)) le_rfl))
      have hl' : Tendsto Y (nhdsWithin T {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)})
          (nhds l) := by simpa [Set.Ico] using hl
      obtain ⟨S, hTS, Z, hZ, hZY⟩ := hcontinue T rfl l hl'
      have hsub : {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < (T : WithTop ℝ)} ⊆ Set.Ico 0 S :=
        fun t ht => ⟨ht.1, (show t < T by exact_mod_cast ht.2).trans hTS⟩
      have hcontra := hmax.2.2 (Set.Ico 0 S) Z Set.ordConnected_Ico hZ.1 hZ hsub
        (fun t ht0 htT => (hZY t ht0 (by exact_mod_cast htT)).symm)
        (show T ∈ Set.Ico 0 S ∩ Set.Ici 0 from ⟨⟨hT.le, hTS⟩, hT.le⟩)
      exact ((lt_irrefl (T : WithTop ℝ)) hcontra.2).elim

private theorem hbf_states_agree
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) {y0 : H × H} {D J : Set ℝ} {Y Z : ℝ → H × H}
    (hD : D.OrdConnected) (hJ : J.OrdConnected)
    (hY : IsClassicalSolutionOn (hbfField data lambda) y0 D Y)
    (hZ : IsClassicalSolutionOn (hbfField data lambda) y0 J Z) :
    Set.EqOn Y Z (D ∩ J) := by
  intro t ht
  let a := min 0 t
  let b := max 0 t
  have hinterval : Set.Icc a b ⊆ D ∩ J := by
    rcases le_total 0 t with h | h
    · rw [show a = 0 from min_eq_left h, show b = t from max_eq_right h]
      exact (hD.inter hJ).out ⟨hY.1, hZ.1⟩ ht
    · rw [show a = t from min_eq_right h, show b = 0 from max_eq_left h]
      exact (hD.inter hJ).out ht ⟨hY.1, hZ.1⟩
  have ht' : t ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hYc : ContinuousOn Y (Set.Icc a b) :=
    fun r hr => (hY.2.2 r (hinterval hr).1).continuousAt.continuousWithinAt
  have hZc : ContinuousOn Z (Set.Icc a b) :=
    fun r hr => (hZ.2.2 r (hinterval hr).2).continuousAt.continuousWithinAt
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn hYc).isBounded.union
    (isCompact_Icc.image_of_continuousOn hZc).isBounded).subset_closedBall (0 : H × H)
  have hmemY (r) (hr : r ∈ Set.Icc a b) : Y r ∈ Metric.closedBall 0 R :=
    hR (Or.inl ⟨r, hr, rfl⟩)
  have hmemZ (r) (hr : r ∈ Set.Icc a b) : Z r ∈ Metric.closedBall 0 R :=
    hR (Or.inr ⟨r, hr, rfl⟩)
  have hR0 : 0 ≤ R := (dist_nonneg (x := Y t) (y := 0)).trans
    (Metric.mem_closedBall.mp (hmemY t ht'))
  obtain ⟨K, hK⟩ := hbfField_lipschitzOn_balls data lambda R hR0
  have hinitial := hY.2.1.trans hZ.2.1.symm
  have heq : Set.EqOn Y Z (Set.Icc a b) := by
    by_cases h : 0 ≤ t
    · apply ODE_solution_unique_of_mem_Icc_right (fun _ _ => hK) hYc
        (fun r hr => (hY.2.2 r (hinterval (Set.Ico_subset_Icc_self hr)).1).hasDerivWithinAt)
        (fun r hr => hmemY r (Set.Ico_subset_Icc_self hr)) hZc
        (fun r hr => (hZ.2.2 r (hinterval (Set.Ico_subset_Icc_self hr)).2).hasDerivWithinAt)
        (fun r hr => hmemZ r (Set.Ico_subset_Icc_self hr))
      simpa [a, min_eq_left h] using hinitial
    · apply ODE_solution_unique_of_mem_Icc_left (fun _ _ => hK) hYc
        (fun r hr => (hY.2.2 r (hinterval (Set.Ioc_subset_Icc_self hr)).1).hasDerivWithinAt)
        (fun r hr => hmemY r (Set.Ioc_subset_Icc_self hr)) hZc
        (fun r hr => (hZ.2.2 r (hinterval (Set.Ioc_subset_Icc_self hr)).2).hasDerivWithinAt)
        (fun r hr => hmemZ r (Set.Ioc_subset_Icc_self hr))
      simpa [b, max_eq_left (le_of_not_ge h)] using hinitial
  exact heq ht'

private theorem hbf_open_forward_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda) (y0 : H × H) :
    ∃ D : Set ℝ, ∃ Y : ℝ → H × H, IsOpen D ∧ D.OrdConnected ∧
      Set.Ici 0 ⊆ D ∧ IsClassicalSolutionOn (hbfField data lambda) y0 D Y := by
  obtain ⟨Y, hY⟩ := hbf_global_forward_state data lambda hlambda y0
  obtain ⟨ε, hε, Z, hZ0, hZ⟩ := exists_local_solution_of_locally_lipschitz (H × H)
    (hbfField data lambda) y0 (hbfField_locallyLipschitz data lambda)
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have heq := hbf_states_agree data lambda Set.ordConnected_Ici Set.ordConnected_Ioo
    hY ⟨h0, hZ0, hZ⟩
  let W := fun t : ℝ => if 0 ≤ t then Y t else Z t
  refine ⟨Set.Ioi (-ε), W, isOpen_Ioi, Set.ordConnected_Ioi,
    fun t ht => (neg_lt_zero.mpr hε).trans_le ht, ⟨h0.1, ?_, ?_⟩⟩
  · simpa [W] using hY.2.1
  · intro t ht
    by_cases hpos : 0 < t
    · have hWY : W =ᶠ[nhds t] Y := by
        filter_upwards [Ioi_mem_nhds hpos] with r hr using if_pos (le_of_lt hr)
      rw [hWY.eq_of_nhds]
      exact (hY.2.2 t hpos.le).congr_of_eventuallyEq hWY
    · have ht' : t ∈ Set.Ioo (-ε) ε := ⟨ht, (le_of_not_gt hpos).trans_lt hε⟩
      have hWZ : W =ᶠ[nhds t] Z := by
        filter_upwards [isOpen_Ioo.mem_nhds ht'] with r hr
        by_cases hr0 : 0 ≤ r
        · exact (if_pos hr0).trans (heq ⟨hr0, hr⟩)
        · exact if_neg hr0
      rw [hWZ.eq_of_nhds]
      exact (hZ t ht').congr_of_eventuallyEq hWZ

/-- Pasting all compatible pointed solutions gives the largest open solution domain. -/
private theorem hbf_largest_open_state
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda) (y0 : H × H) :
    ∃ D : Set ℝ, ∃ Y : ℝ → H × H, IsOpen D ∧ D.OrdConnected ∧
      Set.Ici 0 ⊆ D ∧ IsClassicalSolutionOn (hbfField data lambda) y0 D Y ∧
      ∀ (J : Set ℝ) (Z : ℝ → H × H), IsOpen J → J.OrdConnected →
        IsClassicalSolutionOn (hbfField data lambda) y0 J Z → J ⊆ D ∧ Set.EqOn Y Z J := by
  classical
  let Sol := {p : Set ℝ × (ℝ → H × H) //
    IsOpen p.1 ∧ p.1.OrdConnected ∧ IsClassicalSolutionOn (hbfField data lambda) y0 p.1 p.2}
  let D : Set ℝ := ⋃ p : Sol, p.val.1
  obtain ⟨J, Z, hJopen, hJconn, hforward, hZ⟩ := hbf_open_forward_state data lambda hlambda y0
  have hsub (p : Sol) : p.val.1 ⊆ D := Set.subset_iUnion (fun q : Sol => q.val.1) p
  have hDforward : Set.Ici 0 ⊆ D := hforward.trans (hsub ⟨(J, Z), hJopen, hJconn, hZ⟩)
  have hD0 : (0 : ℝ) ∈ D := hDforward (Set.mem_Ici.mpr le_rfl)
  have hex (t : ℝ) (ht : t ∈ D) : ∃ p : Sol, t ∈ p.val.1 := Set.mem_iUnion.mp ht
  let Y : ℝ → H × H := fun t => if ht : t ∈ D then ((hex t ht).choose.val.2 t) else 0
  have hEq (p : Sol) : Set.EqOn Y p.val.2 p.val.1 := by
    intro t ht
    have htD := hsub p ht
    let q := (hex t htD).choose
    have hq : t ∈ q.val.1 := (hex t htD).choose_spec
    simpa only [Y, dif_pos htD] using
      hbf_states_agree data lambda q.property.2.1 p.property.2.1
        q.property.2.2 p.property.2.2 (show t ∈ q.val.1 ∩ p.val.1 from ⟨hq, ht⟩)
  refine ⟨D, Y, isOpen_iUnion (fun p : Sol => p.property.1), ?_, hDforward,
    ⟨hD0, ?_, ?_⟩, ?_⟩
  · exact (isPreconnected_iUnion ⟨0, Set.mem_iInter.mpr (fun p : Sol => p.property.2.2.1)⟩
      (fun p : Sol => p.property.2.1.isPreconnected)).ordConnected
  · exact (hEq ⟨(J, Z), hJopen, hJconn, hZ⟩ hZ.1).trans hZ.2.1
  · intro t ht
    obtain ⟨p, hp⟩ := hex t ht
    have hlocal : Y =ᶠ[nhds t] p.val.2 := by
      filter_upwards [p.property.1.mem_nhds hp] with r hr using hEq p hr
    rw [hEq p hp]
    exact (p.property.2.2.2.2 t hp).congr_of_eventuallyEq hlocal
  · intro J' Z' hJ'open hJ'conn hZ'
    exact ⟨hsub ⟨(J', Z'), hJ'open, hJ'conn, hZ'⟩, hEq ⟨(J', Z'), hJ'open, hJ'conn, hZ'⟩⟩

private theorem classical_state_of_hbf
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {data : HBFSetup H} {lambda : ℝ} {y0 : H × H}
    {x v a : ℝ → H} {D : Set ℝ} (h : IsHBFStateSolutionOn data lambda y0 x v a D) :
    IsClassicalSolutionOn (hbfField data lambda) y0 D (fun t => (x t, v t)) := by
  obtain ⟨_, _, h0, hx0, hv0, hode⟩ := h
  refine ⟨h0, Prod.ext hx0 hv0, ?_⟩
  intro t ht
  obtain ⟨hx, hv, heq⟩ := hode t ht
  have ha : a t = -(lambda • v t) - data.gradPhi (x t) := by
    calc
      a t = (a t + lambda • v t + data.gradPhi (x t)) -
          (lambda • v t + data.gradPhi (x t)) := by abel
      _ = -(lambda • v t) - data.gradPhi (x t) := by rw [heq]; abel
  exact hx.prodMk (ha ▸ hv)

private theorem hbf_has_unique_maximal_forward_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda) (y0 : H × H) :
    ∃ solution : UniqueMaximalHBFSolution data lambda y0,
      Set.Ici 0 ⊆ solution.timeDomain := by
  obtain ⟨D, Y, hDopen, hDconn, hforward, hY, hlargest⟩ :=
    hbf_largest_open_state data lambda hlambda y0
  let x := fun t => (Y t).1
  let v := fun t => (Y t).2
  let a := fun t => (hbfField data lambda (Y t)).2
  have hsol : IsHBFStateSolutionOn data lambda y0 x v a D := by
    refine ⟨hDopen, hDconn.isPreconnected, hY.1, congrArg Prod.fst hY.2.1,
      congrArg Prod.snd hY.2.1, ?_⟩
    intro t ht
    have hderiv := hY.2.2 t ht
    refine ⟨hderiv.fst, hderiv.snd, ?_⟩
    dsimp [a, hbfField, x, v]
    abel
  refine ⟨⟨D, x, v, a, ⟨hsol, ?_⟩, ?_⟩, hforward⟩
  · intro z w b J hJ _ _
    exact (hlargest J _ hJ.1 hJ.2.1.ordConnected (classical_state_of_hbf hJ)).1
  · intro z w b J hJ
    obtain ⟨hsub, heq⟩ :=
      hlargest J _ hJ.1.1 hJ.1.2.1.ordConnected (classical_state_of_hbf hJ.1)
    have hsup : D ⊆ J := hJ.2 x v a D hsol hsub
      (fun t ht => ⟨congrArg Prod.fst (heq ht), congrArg Prod.snd (heq ht)⟩)
    exact ⟨Set.Subset.antisymm hsub hsup,
      fun t ht => congrArg Prod.fst (heq (hsup ht)).symm,
      fun t ht => congrArg Prod.snd (heq (hsup ht)).symm⟩

private theorem criticalSet_isDiscrete_of_morse
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (hmorse : IsMorseFunction data.Phi) :
    IsDiscrete (criticalSet data) := by
  have hgrad : data.gradPhi = gradient data.Phi := by
    funext p
    change data.gradPhi p = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ data.Phi p)
    apply (InnerProductSpace.toDual ℝ H).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext v
    rw [InnerProductSpace.toDual_apply_apply]
    have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using (((hasDerivAt_id (𝕜 := ℝ) 0).smul_const v).const_add p)
    have hp : HasFDerivAt data.Phi (fderiv ℝ data.Phi p) (p + (0 : ℝ) • v) := by
      simpa using ((data.phi_contDiff.differentiable (by norm_num)).differentiableAt
        (x := p)).hasFDerivAt
    exact (data.gradPhi_is_gradient p v).unique (hp.comp_hasDerivAt 0 hline)
  rw [isDiscrete_iff_forall_exists_isOpen]
  intro z hz
  have hzgrad : gradient data.Phi z = 0 := by
    simpa only [criticalSet, Set.mem_setOf_eq, hgrad] using hz
  obtain ⟨U, hzU, hUopen, hUzero⟩ :=
    morse_critical_points_are_isolated data.Phi hmorse z hzgrad
  refine ⟨U, hUopen, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, criticalSet, Set.mem_setOf_eq, hgrad]
  constructor
  · rintro ⟨hyU, hyzero⟩
    exact hUzero y hyU hyzero
  · intro hy
    subst y
    exact ⟨hzU, hzgrad⟩

private theorem hbf_converges_of_maximal_solution
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda)
    (hmorse : IsMorseFunction data.Phi)
    (y0 : H × H) (solution : UniqueMaximalHBFSolution data lambda y0)
    (hforward : Set.Ici 0 ⊆ solution.timeDomain)
    (hprecompact : IsNormPrecompactTrajectory (fun t => solution.x (t : ℝ))) :
    ∃ z : H, data.gradPhi z = 0 ∧ Tendsto solution.x atTop (nhds z) := by
  let S := omegaLimitSet data lambda y0 solution
  obtain ⟨_, hωconn, _, hωcrit, hdistω, _⟩ :=
    hbf_omega_limit_properties data lambda hlambda y0 solution hforward hprecompact
  change IsConnected S at hωconn
  have hSdisc : IsDiscrete (criticalSet data) :=
    criticalSet_isDiscrete_of_morse data hmorse
  have hωdisc : IsDiscrete S := hSdisc.mono hωcrit
  obtain ⟨z, hzω⟩ := hωconn.1
  have hωsub : S.Subsingleton := by
    letI : DiscreteTopology (↥S) := hωdisc.1
    letI : TotallySeparatedSpace (↥S) := TotallySeparatedSpace.of_discrete (↥S)
    letI : TotallyDisconnectedSpace (↥S) :=
      TotallySeparatedSpace.totallyDisconnectedSpace (↥S)
    letI : PreconnectedSpace (↥S) := Subtype.preconnectedSpace hωconn.2
    have huniv : (Set.univ : Set (↥S)).Subsingleton :=
      isPreconnected_univ.subsingleton
    exact (Set.subsingleton_coe S).1 ⟨fun a b => huniv trivial trivial⟩
  have hωeq : S = {z} := hωsub.eq_singleton_of_mem hzω
  have hdistz : Tendsto (fun t => dist (solution.x t) z) atTop (nhds 0) := by
    change Tendsto (fun t => Metric.infDist (solution.x t) S) atTop (nhds 0) at hdistω
    simpa only [hωeq, Metric.infDist_singleton] using hdistω
  have hxtoz : Tendsto solution.x atTop (nhds z) := by
    rw [Metric.tendsto_nhds]
    rw [Metric.tendsto_nhds] at hdistz
    simpa [dist_nonneg] using hdistz
  refine ⟨z, ?_, hxtoz⟩
  exact hωcrit hzω

theorem hbf_converges_at_morse_precompact_trajectory
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda)
    (hmorse : IsMorseFunction data.Phi) (y0 : H × H) :
    ∃ solution : UniqueMaximalHBFSolution data lambda y0,
      Set.Ici 0 ⊆ solution.timeDomain ∧
      (IsNormPrecompactTrajectory (fun t => solution.x (t : ℝ)) →
        ∃ z : H, data.gradPhi z = 0 ∧ Tendsto solution.x atTop (nhds z)) := by
  obtain ⟨solution, hforward⟩ := hbf_has_unique_maximal_forward_solution data lambda hlambda y0
  exact ⟨solution, hforward,
    hbf_converges_of_maximal_solution data lambda hlambda hmorse y0 solution hforward⟩
