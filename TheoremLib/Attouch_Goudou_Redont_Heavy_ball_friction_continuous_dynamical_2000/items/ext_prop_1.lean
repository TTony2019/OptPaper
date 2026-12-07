import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_4
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_5
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_2

open Filter

/-! The bounded-set Lipschitz assumption on the gradient is enough for global
continuity: around each point, a unit ball is contained in one of the balls
appearing in the assumption. -/
private theorem gradPhi_continuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (data : HBFSetup H) : Continuous data.gradPhi := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨L, hL, hLip⟩ := data.grad_lipschitz_on_bounded (‖z‖ + 1) (by positivity)
  refine ⟨min 1 (ε / (L + 1)), lt_min (by norm_num) (div_pos hε (by linarith)), ?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  have hyz : ‖y - z‖ < 1 := lt_of_lt_of_le hy (min_le_left _ _)
  have hyR : ‖y‖ ≤ ‖z‖ + 1 := by
    calc
      ‖y‖ = ‖z + (y - z)‖ := by
        congr 1
        abel
      _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by linarith
  have hzR : ‖z‖ ≤ ‖z‖ + 1 := by linarith
  have hh := hLip y z hyR hzR
  calc
    ‖data.gradPhi y - data.gradPhi z‖ ≤ L * ‖y - z‖ := hh
    _ ≤ (L + 1) * ‖y - z‖ := by nlinarith [norm_nonneg (y - z)]
    _ < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le hy (min_le_right _ _)) (by linarith)
    _ = ε := by field_simp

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

private theorem omegaLimitSet_eq_iInter_nat_tailClosure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {data : HBFSetup H} {lambda : ℝ} {y0 : H × H}
    (solution : UniqueMaximalHBFSolution data lambda y0)
    (hforward : Set.Ici 0 ⊆ solution.timeDomain) :
    omegaLimitSet data lambda y0 solution =
      ⋂ n : ℕ, closure (solution.x '' Set.Ici (n : ℝ)) := by
  let x := solution.x
  ext z
  constructor
  · rintro ⟨t, ht, _, hxt⟩
    refine Set.mem_iInter.2 fun n => ?_
    apply mem_closure_of_tendsto hxt
    filter_upwards [ht.eventually (eventually_ge_atTop (n : ℝ))] with j hj
    exact ⟨t j, hj, rfl⟩
  · intro hz
    have hmem : ∀ n : ℕ, z ∈ closure (x '' Set.Ici (n : ℝ)) :=
      fun n => Set.mem_iInter.1 hz n
    choose y hymem hyclose using fun n : ℕ =>
      Metric.mem_closure_iff.1 (hmem n) (1 / ((n : ℝ) + 1)) (by positivity)
    have htime : ∀ n : ℕ, ∃ r : ℝ, (n : ℝ) ≤ r ∧ x r = y n :=
      fun n => hymem n
    choose t htge htx using htime
    have htclose' (n : ℕ) : dist (x (t n)) z < 1 / ((n : ℝ) + 1) :=
      by simpa [htx n, dist_comm] using hyclose n
    refine ⟨t, ?_, fun n => hforward ((Nat.cast_nonneg n).trans (htge n)), ?_⟩
    · refine tendsto_atTop.2 fun R => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge R
      filter_upwards [eventually_ge_atTop N] with n hn
      exact le_trans hN (le_trans (by exact_mod_cast hn) (htge n))
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      calc
        dist (x (t n)) z < 1 / ((n : ℝ) + 1) := htclose' n
        _ ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le
          · positivity
          · exact_mod_cast (Nat.add_le_add_right hn 1)
        _ < ε := by simpa using hN

private theorem nested_isPreconnected_iInter {X : Type*} [TopologicalSpace X] [T2Space X]
    [NormalSpace X]
    (K : ℕ → Set X) (hstep : ∀ n, K (n + 1) ⊆ K n)
    (hcompact : ∀ n, IsCompact (K n)) (hclosed : ∀ n, IsClosed (K n))
    (_hnonempty : ∀ n, (K n).Nonempty) (hpre : ∀ n, IsPreconnected (K n)) :
    IsPreconnected (⋂ n : ℕ, K n) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcover hinter
  by_contra h
  have hnotU : ¬ (⋂ n : ℕ, K n) ⊆ u := fun hs => h (Or.inl hs)
  have hnotV : ¬ (⋂ n : ℕ, K n) ⊆ v := fun hs => h (Or.inr hs)
  rcases Set.not_subset.mp hnotU with ⟨zu, hzu, hzuu⟩
  rcases Set.not_subset.mp hnotV with ⟨zv, hzv, hzvv⟩
  have hzuV : zu ∈ v := (hcover hzu).resolve_left hzuu
  have hzvU : zv ∈ u := (hcover hzv).resolve_right hzvv
  let A : Set X := ⋂ n : ℕ, K n
  let P : Set X := A ∩ u
  let Q : Set X := A ∩ v
  have hAclosed : IsClosed A := isClosed_iInter hclosed
  have hPclosed : IsClosed P := hAclosed.inter hu
  have hQclosed : IsClosed Q := hAclosed.inter hv
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro y hyP hyQ
    have hy : y ∈ (⋂ n : ℕ, K n) ∩ (u ∩ v) := ⟨hyP.1, ⟨hyP.2, hyQ.2⟩⟩
    rw [hinter] at hy
    exact hy.elim
  obtain ⟨U, V, hUopen, hVopen, hPU, hQV, hUV⟩ := normal_separation hPclosed hQclosed hPQ
  have hcover_tail : ∃ N, K N ⊆ U ∪ V := by
    by_contra hn
    have hn' : ∀ n, ¬ K n ⊆ U ∪ V := fun n hsub => hn ⟨n, hsub⟩
    have hn'' : ∀ n, ∃ y, y ∈ K n ∧ y ∉ U ∪ V := fun n => Set.not_subset.mp (hn' n)
    choose q hqK hq using hn''
    let R : ℕ → Set X := fun n => K n ∩ (U ∪ V)ᶜ
    have hRnonempty : ∀ n, (R n).Nonempty := fun n => ⟨q n, hqK n, hq n⟩
    have hRstep : ∀ n, R (n + 1) ⊆ R n := by
      intro n y hy
      exact ⟨hstep n hy.1, hy.2⟩
    have hRclosed : ∀ n, IsClosed (R n) := fun n => (hclosed n).inter (hUopen.union hVopen).isClosed_compl
    have hRcompact : IsCompact (R 0) :=
      (hcompact 0).of_isClosed_subset (hRclosed 0) Set.inter_subset_left
    obtain ⟨r, hr⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed R hRstep
      hRnonempty hRcompact hRclosed
    have hrA : r ∈ A := Set.mem_iInter.2 fun n => (Set.mem_iInter.1 hr n).1
    have hrUV : r ∈ U ∪ V := by
      rcases hcover hrA with hru | hrv
      · exact Or.inl (hPU ⟨hrA, hru⟩)
      · exact Or.inr (hQV ⟨hrA, hrv⟩)
    exact (Set.mem_compl_iff (U ∪ V) r).mp (Set.mem_iInter.1 hr 0).2 hrUV
  rcases hcover_tail with ⟨N, hN⟩
  have hPmem : zv ∈ P := ⟨hzv, hzvU⟩
  have hQmem : zu ∈ Q := ⟨hzu, hzuV⟩
  have hKN_U : K N ⊆ U := (hpre N).subset_left_of_subset_union hUopen hVopen hUV hN
    ⟨zv, Set.mem_iInter.1 hzv N, hPU hPmem⟩
  exact hUV.le_bot ⟨hKN_U (Set.mem_iInter.1 hzu N), hQV hQmem⟩

private theorem tendsto_infDist_omegaLimitSet_of_compact_closure {H : Type*} [MetricSpace H]
    (x : ℝ → H) (S : Set H)
    (hcompact : IsCompact (closure (x '' Set.Ici 0)))
    (hcluster : ∀ (t : ℕ → ℝ) (z : H), Tendsto t atTop atTop →
      (∀ n, 0 ≤ t n) → Tendsto (fun n => x (t n)) atTop (nhds z) → z ∈ S) :
    Tendsto (fun t => Metric.infDist (x t) S) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra h
  push Not at h
  choose t ht hbad using fun n : ℕ => h (n : ℝ)
  have hbad' (n : ℕ) : ε ≤ Metric.infDist (x (t n)) S := by
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hbad n
  have htop : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact hN.trans (hcast.trans (ht n))
  have ht0 (n : ℕ) : 0 ≤ t n := (Nat.cast_nonneg n).trans (ht n)
  have hx : ∀ n, x (t n) ∈ closure (x '' Set.Ici 0) :=
    fun n => subset_closure ⟨t n, ht0 n, rfl⟩
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hx
  have htime : Tendsto (t ∘ φ) atTop atTop := htop.comp hφ.tendsto_atTop
  have hzomega : z ∈ S :=
    hcluster (t ∘ φ) z htime (fun n => ht0 (φ n)) (by simpa [Function.comp_def] using hconv)
  have hdist : Tendsto (fun n => Metric.infDist (x (t (φ n))) S) atTop (nhds 0) := by
    simpa [Function.comp_def, Metric.infDist_zero_of_mem hzomega] using
      ((Metric.continuous_infDist_pt S).tendsto z).comp hconv
  have hle : ε ≤ 0 := ge_of_tendsto hdist (Eventually.of_forall fun n => hbad' (φ n))
  linarith

theorem hbf_omega_limit_properties
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda) (y0 : H × H)
    (solution : UniqueMaximalHBFSolution data lambda y0)
    (hforward : Set.Ici 0 ⊆ solution.timeDomain)
    (hprecompact : IsNormPrecompactTrajectory (fun t => solution.x (t : ℝ))) :
    let S := omegaLimitSet data lambda y0 solution
    IsCompact S ∧ IsConnected S ∧
    (∃ c : ℝ, ∀ z ∈ S, data.Phi z = c) ∧ S ⊆ criticalSet data ∧
    Tendsto (fun t => Metric.infDist (solution.x t) S) atTop (nhds 0) ∧
    Tendsto (fun t => Metric.infDist (solution.x t) (criticalSet data)) atTop (nhds 0) := by
  dsimp only
  let S := omegaLimitSet data lambda y0 solution
  let x := solution.x
  let v := solution.v
  let a := solution.acceleration
  have hsys (t : ℝ) (ht : 0 ≤ t) :=
    solution.isMaximal.1.2.2.2.2.2 t (hforward ht)
  have hcompact : IsCompact (closure (x '' Set.Ici 0)) := by
    unfold IsNormPrecompactTrajectory at hprecompact
    convert hprecompact using 2
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.property, rfl⟩
  have hxcont : ContinuousOn x (Set.Ici 0) :=
    HasDerivAt.continuousOn fun t ht => (hsys t ht).1
  have hvcont : ContinuousOn v (Set.Ici 0) :=
    HasDerivAt.continuousOn fun t ht => (hsys t ht).2.1
  let E := hbfEnergy data.Phi 1 x v
  have hdE (t : ℝ) (ht : 0 ≤ t) : HasDerivAt E (-lambda * ‖v t‖ ^ 2) t := by
    obtain ⟨hx, hv, hode⟩ := hsys t ht
    exact hbf_energy_hasDeriv data lambda 1 x v a hx hv (by simpa using hode)
  have hId (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      E t - E s = -lambda * ∫ r in s..t, ‖v r‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    · exact HasDerivAt.continuousOn fun r hr => hdE r (hs.trans hr.1)
    · exact fun r hr => hdE r (hs.trans hr.1.le)
    · exact (((hvcont.norm.pow 2).mono
        (fun r hr => hs.trans hr.1)).intervalIntegrable_of_Icc hst).const_mul _
  have hmono (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : E t ≤ E s := by
    have h := hId s t hs hst
    have hi := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hst
      (fun r _ => sq_nonneg ‖v r‖)
    linarith [mul_nonneg hlambda.le hi]
  obtain ⟨m, hm⟩ := data.bounded_below
  have hElower (t : ℝ) : m ≤ E t := by
    have hh := hm (x t)
    dsimp [E, hbfEnergy]
    nlinarith [sq_nonneg ‖v t‖]
  let Eplus (t : ℝ) := E (max 0 t)
  have hplus : Antitone Eplus :=
    fun _ _ hst => hmono _ _ (le_max_left _ _) (max_le_max le_rfl hst)
  have hbelow : BddBelow (Set.range Eplus) := ⟨m, by
    rintro _ ⟨t, rfl⟩
    exact hElower _⟩
  let c : ℝ := ⨅ t, Eplus t
  have hlarge : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
  have hElim : Tendsto E atTop (nhds c) :=
    (tendsto_atTop_ciInf hplus hbelow).congr' (hlarge.mono fun t ht => by
      simp [Eplus, max_eq_right ht])
  let V := 2 * (E 0 - m) + 1
  have hV0 : 0 ≤ V := by dsimp [V]; linarith [hElower 0]
  have hV (t : ℝ) (ht : 0 ≤ t) : ‖v t‖ ≤ V := by
    have h := hmono 0 t le_rfl ht
    have hm' := hm (x t)
    change (1 / 2 : ℝ) * ‖v t‖ ^ 2 + 1 * data.Phi (x t) ≤ E 0 at h
    dsimp [V]
    nlinarith [sq_nonneg (‖v t‖ - 1)]
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (hcompact.isBounded.subset (subset_closure : x '' Set.Ici 0 ⊆ _))
  have hX (t : ℝ) (ht : 0 ≤ t) : ‖x t‖ ≤ R := hR _ ⟨t, ht, rfl⟩
  have hR0 := (norm_nonneg (x 0)).trans (hX 0 le_rfl)
  obtain ⟨L, hL, hLip⟩ := data.grad_lipschitz_on_bounded R hR0
  let G := L * R + ‖data.gradPhi 0‖
  have hG (t : ℝ) (ht : 0 ≤ t) : ‖data.gradPhi (x t)‖ ≤ G := by
    calc
      _ ≤ ‖data.gradPhi (x t) - data.gradPhi 0‖ + ‖data.gradPhi 0‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ G := by
        dsimp [G]
        apply add_le_add_left
        exact (by simpa using hLip (x t) 0 (hX t ht) (by simpa using hR0) :
          ‖data.gradPhi (x t) - data.gradPhi 0‖ ≤ L * ‖x t‖).trans
          (mul_le_mul_of_nonneg_left (hX t ht) hL)
  have ha (t : ℝ) (ht : 0 ≤ t) : a t = -lambda • v t - data.gradPhi (x t) := by
    have hh := (hsys t ht).2.2
    change a t + lambda • v t + data.gradPhi (x t) = 0 at hh
    calc
      a t = (a t + lambda • v t + data.gradPhi (x t)) -
        (lambda • v t + data.gradPhi (x t)) := by abel
      _ = _ := by rw [hh]; module
  let A := lambda * V + G
  have hA0 : 0 ≤ A := by dsimp [A, G]; positivity
  have hA (t : ℝ) (ht : 0 ≤ t) : ‖a t‖ ≤ A := by
    rw [ha t ht]
    calc
      _ ≤ ‖-lambda • v t‖ + ‖data.gradPhi (x t)‖ := norm_sub_le _ _
      _ ≤ A := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hlambda.le]
        exact add_le_add (mul_le_mul_of_nonneg_left (hV t ht) hlambda.le) (hG t ht)
  have hspeed {f f' : ℝ → H} {B : ℝ}
      (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
      (hb : ∀ t : ℝ, 0 ≤ t → ‖f' t‖ ≤ B)
      (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ‖f t - f s‖ ≤ B * (t - s) := by
    have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r (hs.trans hr.1)).hasDerivWithinAt)
      (fun r hr => hb r (hs.trans hr.1)) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hst)] using h
  have hXlip := hspeed (fun t ht => (hsys t ht).1) hV
  have hVlip := hspeed (fun t ht => (hsys t ht).2.1) hA
  have hvzero := hbf_velocity_decay hlambda hA0 hElim (hvcont.norm.pow 2) hVlip hId
  let B := lambda * A + L * V
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAlip (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ‖a t - a s‖ ≤ B * (t - s) := by
    rw [ha t (hs.trans hst), ha s hs]
    rw [show -lambda • v t - data.gradPhi (x t) - (-lambda • v s - data.gradPhi (x s)) =
      -lambda • (v t - v s) - (data.gradPhi (x t) - data.gradPhi (x s)) by module]
    have hd := (hLip (x t) (x s) (hX t (hs.trans hst)) (hX s hs)).trans
      (mul_le_mul_of_nonneg_left (hXlip s t hs hst) hL)
    calc
      _ ≤ ‖-lambda • (v t - v s)‖ + ‖data.gradPhi (x t) - data.gradPhi (x s)‖ :=
        norm_sub_le _ _
      _ ≤ lambda * (A * (t - s)) + L * (V * (t - s)) := by
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hlambda.le]
        exact add_le_add (mul_le_mul_of_nonneg_left (hVlip s t hs hst) hlambda.le) hd
      _ = B * (t - s) := by dsimp [B]; ring
  have hazero := hbf_derivative_decay hB hvzero (fun t ht => (hsys t ht).2.1) hAlip
  have hgrad : Tendsto (fun t => data.gradPhi (x t)) atTop (nhds 0) := by
    have hh := (hvzero.const_smul (-lambda)).sub hazero
    simp only [smul_zero, sub_zero] at hh
    apply hh.congr'
    filter_upwards [hlarge] with t ht
    change -lambda • v t - a t = data.gradPhi (x t)
    rw [ha t ht]
    module
  have hphi : Tendsto (fun t => data.Phi (x t)) atTop (nhds c) := by
    have hk := (hvzero.norm.pow 2).const_mul (1 / 2 : ℝ)
    simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hk
    have hsub := hElim.sub hk
    have heq : ∀ t, E t - (1 / 2 : ℝ) * ‖v t‖ ^ 2 = data.Phi (x t) := by
      intro t
      dsimp [E, hbfEnergy]
      ring
    simpa only [sub_zero, heq] using hsub
  let K : ℕ → Set H := fun n => closure (x '' Set.Ici (n : ℝ))
  have hKn : ∀ n : ℕ, (K n).Nonempty := by
    intro n
    refine ⟨x (n : ℝ), ?_⟩
    change x (n : ℝ) ∈ closure (x '' Set.Ici (n : ℝ))
    apply subset_closure
    refine ⟨n, ?_, rfl⟩
    show (n : ℝ) ≤ (n : ℝ)
    rfl
  have hKsub : ∀ n : ℕ, K n ⊆ closure (x '' Set.Ici 0) := by
    intro n
    change closure (x '' Set.Ici (n : ℝ)) ⊆ closure (x '' Set.Ici 0)
    apply closure_mono
    rintro y ⟨t, ht, hxy⟩
    exact ⟨t, (Nat.cast_nonneg n).trans (show (n : ℝ) ≤ t from ht), hxy⟩
  have hKcompact : ∀ n : ℕ, IsCompact (K n) := by
    intro n
    exact hcompact.of_isClosed_subset isClosed_closure (hKsub n)
  have hKstep : ∀ n : ℕ, K (n + 1) ⊆ K n := by
    intro n
    change closure (x '' Set.Ici ((n + 1 : ℕ) : ℝ)) ⊆ closure (x '' Set.Ici (n : ℝ))
    apply closure_mono
    rintro y ⟨t, ht, hxy⟩
    refine ⟨t, ?_, hxy⟩
    show (n : ℝ) ≤ t
    exact le_trans (by exact_mod_cast Nat.le_succ n) ht
  have hKpre : ∀ n : ℕ, IsPreconnected (K n) := by
    intro n
    exact (isPreconnected_Ici.image x (hxcont.mono (fun t ht => (Nat.cast_nonneg n).trans ht))).closure
  have homega : S = ⋂ n : ℕ, K n :=
    omegaLimitSet_eq_iInter_nat_tailClosure solution hforward
  have hOmegaNonempty : S.Nonempty := by
    rw [homega]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hKstep hKn
      (hKcompact 0) fun n => (hKcompact n).isClosed
  have hOmegaCompact : IsCompact S := by
    rw [homega]
    apply (hKcompact 0).of_isClosed_subset
    · exact isClosed_iInter fun n => (hKcompact n).isClosed
    · exact Set.iInter_subset _ 0
  have hPhiConstant : ∀ z ∈ S, data.Phi z = c := by
    rintro z ⟨t, ht, _, hxt⟩
    have h1 : Tendsto (fun n : ℕ => data.Phi (x (t n))) atTop (nhds (c)) := by
      simpa [Function.comp_def] using hphi.comp ht
    have h2 : Tendsto (fun n : ℕ => data.Phi (x (t n))) atTop (nhds (data.Phi z)) := by
      simpa [Function.comp_def] using (data.phi_contDiff.continuous.tendsto z).comp hxt
    exact tendsto_nhds_unique h2 h1
  have hCritical : S ⊆ criticalSet data := by
    rintro z ⟨t, ht, _, hxt⟩
    simp only [criticalSet, Set.mem_setOf_eq]
    have h1 : Tendsto (fun n : ℕ => data.gradPhi (x (t n))) atTop (nhds 0) := by
      simpa [Function.comp_def] using hgrad.comp ht
    have h2 : Tendsto (fun n : ℕ => data.gradPhi (x (t n))) atTop (nhds (data.gradPhi z)) := by
      simpa [Function.comp_def] using (gradPhi_continuous data).tendsto z |>.comp hxt
    exact tendsto_nhds_unique h2 h1
  have hOmegaPreconnected : IsPreconnected S := by
    rw [homega]
    exact nested_isPreconnected_iInter K hKstep hKcompact
      (fun n => (hKcompact n).isClosed) hKn hKpre
  have hDistOmega : Tendsto (fun t => Metric.infDist (x t) S)
      Filter.atTop (nhds 0) := by
    exact tendsto_infDist_omegaLimitSet_of_compact_closure x S hcompact
      (fun t z ht ht0 hz => ⟨t, ht, fun n => hforward (ht0 n), hz⟩)
  refine ⟨hOmegaCompact, ⟨hOmegaNonempty, hOmegaPreconnected⟩, ⟨c, hPhiConstant⟩,
    hCritical, hDistOmega, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases Metric.tendsto_atTop.mp hDistOmega ε hε with ⟨T, hT⟩
    refine ⟨T, fun t ht => ?_⟩
    have hω : Metric.infDist (x t) S < ε := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using hT t ht
    have hle : Metric.infDist (x t) (criticalSet data) ≤
        Metric.infDist (x t) S :=
      Metric.infDist_le_infDist_of_subset hCritical hOmegaNonempty
    simpa [Real.dist_eq, abs_of_nonneg Metric.infDist_nonneg] using lt_of_le_of_lt hle hω
