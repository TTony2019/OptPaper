import Mathlib
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.def_3
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_def_4
import TheoremLib.Attouch_Asymptotic_stabilization_of_inertial_gradient_dynamics_with_time_dependent_viscosity_2017.items.ext_thm_1

private theorem deriv_comp_time {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℝ → H) (τ : ℝ → ℝ) (hx : ContDiff ℝ 2 x) (hτ : ContDiff ℝ 2 τ) (s : ℝ) :
    deriv (x ∘ τ) s = deriv τ s • deriv x (τ s) := by
  have hx' : HasDerivAt x (deriv x (τ s)) (τ s) :=
    (hx.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hτ' : HasDerivAt τ (deriv τ s) s :=
    (hτ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  simpa only [Function.comp_apply] using
    ((hx'.scomp s hτ').deriv)

private theorem deriv_deriv_comp_time {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℝ → H) (τ : ℝ → ℝ) (hx : ContDiff ℝ 2 x) (hτ : ContDiff ℝ 2 τ) (s : ℝ) :
    deriv (deriv (x ∘ τ)) s = (deriv τ s)^2 • deriv (deriv x) (τ s) +
      deriv (deriv τ) s • deriv x (τ s) := by
  have hfirst : deriv (x ∘ τ) = fun u => deriv τ u • deriv x (τ u) := by
    funext u
    exact deriv_comp_time x τ hx hτ u
  rw [hfirst]
  have hτ' : HasDerivAt (deriv τ) (deriv (deriv τ) s) s :=
    hτ.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hx' : HasDerivAt (deriv x) (deriv (deriv x) (τ s)) (τ s) :=
    hx.differentiable_deriv_two.differentiableAt.hasDerivAt
  have hτ₀ : HasDerivAt τ (deriv τ s) s :=
    (hτ.differentiable (by norm_num)).differentiableAt.hasDerivAt
  have hcomp := hx'.scomp s hτ₀
  simpa only [Function.comp_apply, smul_smul, pow_two] using (hτ'.smul hcomp).deriv

private lemma rpow_three_halves {z : ℝ} (hz : 0 < z) : z ^ (3 / 2 : ℝ) = z * Real.sqrt z := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hz, Real.rpow_one]
  rw [← Real.sqrt_eq_rpow]

/-- The subsequent change of time variable for equation (27). -/
private theorem time_change_equation {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (t₀ smax : ℝ) (p q r : ℝ → ℝ) (x y : ℝ → H) (τ γ : ℝ → ℝ) (gradPhi : H → H)
    (hgeneral : ∀ t ≥ t₀, p t • deriv (deriv x) t + q t • deriv x t + r t • gradPhi (x t) = 0)
    (hxC2 : ContDiff ℝ 2 x)
    (hpos : ∀ t ≥ t₀, 0 < p t ∧ 0 < r t)
    (hpC1 : ContDiff ℝ 1 p) (hrC1 : ContDiff ℝ 1 r) (hτC2 : ContDiff ℝ 2 τ)
    (hsmax : 0 < smax)
    (hτrange : ∀ s, 0 ≤ s → s < smax → t₀ ≤ τ s)
    (hτ : ∀ s, 0 ≤ s → s < smax → deriv τ s = Real.sqrt (p (τ s) / r (τ s)))
    (hy : y = x ∘ τ)
    (hτ₂ : ∀ s, 0 ≤ s → s < smax → deriv (deriv τ) s =
      (deriv p (τ s) * r (τ s) - p (τ s) * deriv r (τ s)) / (2 * (r (τ s)) ^ 2))
    (hγ : ∀ s, 0 ≤ s → s < smax → γ s =
      (2 * q (τ s) * r (τ s) - deriv p (τ s) * r (τ s) + p (τ s) * deriv r (τ s)) /
        (2 * Real.sqrt (p (τ s)) * (r (τ s)) ^ (3 / 2 : ℝ))) :
    (∀ s, 0 ≤ s → s < smax → γ s = (2 * q (τ s) * r (τ s) - deriv p (τ s) * r (τ s) + p (τ s) * deriv r (τ s)) /
      (2 * Real.sqrt (p (τ s)) * (r (τ s)) ^ (3 / 2 : ℝ))) ∧
    ∀ s, 0 ≤ s → s < smax → deriv (deriv y) s + γ s • deriv y s + gradPhi (y s) = 0 := by
  constructor
  · exact hγ
  intro s hs0 hss
  have hT : t₀ ≤ τ s := hτrange s hs0 hss
  rcases hpos (τ s) hT with ⟨hp, hr⟩
  have hv_sq : (deriv τ s) ^ 2 = p (τ s) / r (τ s) := by
    rw [hτ s hs0 hss]
    exact Real.sq_sqrt (div_nonneg hp.le hr.le)
  have hcoef : deriv (deriv τ) s + γ s * deriv τ s = q (τ s) / r (τ s) := by
    rw [hτ₂ s hs0 hss, hγ s hs0 hss, hτ s hs0 hss, Real.sqrt_div hp.le,
      rpow_three_halves hr]
    have hsp : 0 < Real.sqrt (p (τ s)) := Real.sqrt_pos.2 hp
    have hsr : 0 < Real.sqrt (r (τ s)) := Real.sqrt_pos.2 hr
    field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  have hnorm : (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) +
      (q (τ s) / r (τ s)) • deriv x (τ s) + gradPhi (x (τ s)) = 0 := by
    have hg := congrArg (fun z : H => (r (τ s))⁻¹ • z) (hgeneral (τ s) hT)
    simpa [smul_add, smul_smul, div_eq_mul_inv, mul_comm, hr.ne'] using hg
  rw [hy, deriv_deriv_comp_time x τ hxC2 hτC2, deriv_comp_time x τ hxC2 hτC2]
  simp only [Function.comp_apply, smul_smul]
  rw [hv_sq]
  calc
    (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) + deriv (deriv τ) s • deriv x (τ s) +
        (γ s * deriv τ s) • deriv x (τ s) + gradPhi (x (τ s)) =
        (p (τ s) / r (τ s)) • deriv (deriv x) (τ s) +
          (deriv (deriv τ) s + γ s * deriv τ s) • deriv x (τ s) + gradPhi (x (τ s)) := by module
    _ = 0 := by rw [hcoef]; exact hnorm

open Set Filter Metric
open scoped Topology NNReal

private def rightInterval (a : ℝ) (T : WithTop ℝ) : Set ℝ :=
  {t | a ≤ t ∧ (t : WithTop ℝ) < T}

private theorem rightInterval_eventually (a : ℝ) {T : WithTop ℝ} {t : ℝ}
    (ht : t ∈ rightInterval a T) : rightInterval a T =ᶠ[𝓝 t] Ici a := by
  by_cases hT : T = ⊤
  · subst T
    refine Filter.Eventually.of_forall (fun s => propext ?_)
    change (a ≤ s ∧ (s : WithTop ℝ) < ⊤) ↔ a ≤ s
    simp
  · obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hT
    have htb : t < b := WithTop.coe_lt_coe.mp ht.2
    filter_upwards [Iio_mem_nhds htb] with s hs
    apply propext
    change (a ≤ s ∧ (s : WithTop ℝ) < (b : WithTop ℝ)) ↔ a ≤ s
    exact ⟨And.left, fun ha => ⟨ha, WithTop.coe_lt_coe.mpr hs⟩⟩

private theorem rightInterval_uniqueDiff (a : ℝ) (T : WithTop ℝ) :
    UniqueDiffOn ℝ (rightInterval a T) := by
  by_cases hT : T = ⊤
  · subst T
    simpa [rightInterval] using uniqueDiffOn_Ici a
  · obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp hT
    simpa [rightInterval, Set.Ico] using uniqueDiffOn_Ico a b

private theorem rightInterval_hasDeriv_ici {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a t : ℝ} {T : WithTop ℝ} {u : ℝ → E} {v : E}
    (ht : t ∈ rightInterval a T) (h : HasDerivWithinAt u v (rightInterval a T) t) :
    HasDerivWithinAt u v (Ici t) t :=
  (h.congr_set (rightInterval_eventually a ht)).mono (Ici_subset_Ici.mpr ht.1)

private theorem phase_agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E}
    (hLip : ∀ t z, ∃ (δ R : ℝ) (K : ℝ≥0), 0 < δ ∧ 0 < R ∧
      ∀ s ∈ ball t δ, LipschitzOnWith K (F s) (closedBall z R))
    {a : ℝ} {S T : WithTop ℝ} {u v : ℝ → E}
    (hu : ∀ t ∈ rightInterval a S, HasDerivWithinAt u (F t (u t)) (rightInterval a S) t)
    (hv : ∀ t ∈ rightInterval a T, HasDerivWithinAt v (F t (v t)) (rightInterval a T) t)
    (he : u a = v a) : EqOn u v (rightInterval a S ∩ rightInterval a T) := by
  intro b hb
  have subS : Icc a b ⊆ rightInterval a S := fun _ hs =>
    ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hb.1.2⟩
  have subT : Icc a b ⊆ rightInterval a T := fun _ hs =>
    ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt hb.2.2⟩
  have cu : ContinuousOn u (Icc a b) :=
    fun t ht => ((hu t (subS ht)).mono subS).continuousWithinAt
  have cv : ContinuousOn v (Icc a b) :=
    fun t ht => ((hv t (subT ht)).mono subT).continuousWithinAt
  let A : Set ℝ := {t ∈ Icc a b | u t = v t}
  have ha : a ∈ A := ⟨⟨le_rfl, hb.1.1⟩, he⟩
  have hA : IsClosed A := isClosed_Icc.isClosed_eq cu cv
  have bound : BddAbove A := ⟨b, fun _ ht => ht.1.2⟩
  let c := sSup A
  have hc : c ∈ A := hA.csSup_mem ⟨a, ha⟩ bound
  by_cases hcb : c = b
  · exact hcb ▸ hc.2
  have hcb' : c < b := lt_of_le_of_ne hc.1.2 hcb
  obtain ⟨δ, R, K, hδ, hR, hL⟩ := hLip c (u c)
  have hue : ∀ᶠ s in 𝓝[Icc a b] c, u s ∈ ball (u c) R :=
    (cu c hc.1).eventually (ball_mem_nhds _ hR)
  have hve : ∀ᶠ s in 𝓝[Icc a b] c, v s ∈ ball (u c) R :=
    (cv c hc.1).eventually (by rw [← hc.2]; exact ball_mem_nhds _ hR)
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hue.and hve)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hU
  let d := c + min (min (ε / 2) (δ / 2)) ((b - c) / 2)
  have hcd : c < d := by
    dsimp [d]
    exact lt_add_of_pos_right _ (lt_min (lt_min (half_pos hε) (half_pos hδ))
      (half_pos (sub_pos.mpr hcb')))
  have hdε : d - c ≤ ε / 2 := by dsimp [d]; linarith [min_le_left (min (ε / 2) (δ / 2)) ((b - c) / 2), min_le_left (ε / 2) (δ / 2)]
  have hdδ : d - c ≤ δ / 2 := by dsimp [d]; linarith [min_le_left (min (ε / 2) (δ / 2)) ((b - c) / 2), min_le_right (ε / 2) (δ / 2)]
  have hdb : d ≤ b := by dsimp [d]; linarith [min_le_right (min (ε / 2) (δ / 2)) ((b - c) / 2)]
  have hsub : Icc c d ⊆ Icc a b := fun _ hs =>
    ⟨hc.1.1.trans hs.1, hs.2.trans hdb⟩
  have near {s : ℝ} (hs : s ∈ Icc c d) : u s ∈ ball (u c) R ∧ v s ∈ ball (u c) R := by
    apply hUs ⟨hεU (mem_ball.mpr ?_), hsub hs⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have equal := ODE_solution_unique_of_mem_Icc_right (v := F) (K := K)
    (s := fun _ => closedBall (u c) R)
    (fun s hs => hL s (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]))
    (cu.mono hsub)
    (fun s hs => rightInterval_hasDeriv_ici (subS (hsub (Ico_subset_Icc_self hs)))
      (hu s (subS (hsub (Ico_subset_Icc_self hs)))))
    (fun s hs => ball_subset_closedBall (near (Ico_subset_Icc_self hs)).1)
    (cv.mono hsub)
    (fun s hs => rightInterval_hasDeriv_ici (subT (hsub (Ico_subset_Icc_self hs)))
      (hv s (subT (hsub (Ico_subset_Icc_self hs)))))
    (fun s hs => ball_subset_closedBall (near (Ico_subset_Icc_self hs)).2) hc.2
  have hd : d ∈ A := ⟨hsub ⟨hcd.le, le_rfl⟩, equal ⟨hcd.le, le_rfl⟩⟩
  exact False.elim (hcd.not_ge (le_csSup bound hd))

private theorem phase_maximal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E}
    (hLip : ∀ t z, ∃ (δ R : ℝ) (K : ℝ≥0), 0 < δ ∧ 0 < R ∧
      ∀ s ∈ ball t δ, LipschitzOnWith K (F s) (closedBall z R))
    {a : ℝ} {z : E}
    (localSol : ∃ (T : WithTop ℝ) (u : ℝ → E), (a : WithTop ℝ) < T ∧ u a = z ∧
      ∀ t ∈ rightInterval a T, HasDerivWithinAt u (F t (u t)) (rightInterval a T) t) :
    ∃ (T : WithTop ℝ) (u : ℝ → E), (a : WithTop ℝ) < T ∧ u a = z ∧
      (∀ t ∈ rightInterval a T, HasDerivWithinAt u (F t (u t)) (rightInterval a T) t) ∧
      ∀ (S : WithTop ℝ) (v : ℝ → E), (a : WithTop ℝ) < S → v a = z →
        (∀ t ∈ rightInterval a S, HasDerivWithinAt v (F t (v t)) (rightInterval a S) t) →
        S ≤ T ∧ EqOn u v (rightInterval a S) := by
  classical
  let Sol (S : WithTop ℝ) (u : ℝ → E) := (a : WithTop ℝ) < S ∧ u a = z ∧
    ∀ t ∈ rightInterval a S, HasDerivWithinAt u (F t (u t)) (rightInterval a S) t
  let A : Set (WithTop ℝ) := {S | ∃ u, Sol S u}
  obtain ⟨S₀, u₀, h₀⟩ := localSol
  have nonempty : A.Nonempty := ⟨S₀, u₀, h₀⟩
  have bound : BddAbove A := ⟨⊤, fun _ _ => le_top⟩
  let T := sSup A
  have hT : (a : WithTop ℝ) < T := h₀.1.trans_le (le_csSup bound ⟨u₀, h₀⟩)
  let u (t : ℝ) : E :=
    if h : ∃ S v, Sol S v ∧ t ∈ rightInterval a S then h.choose_spec.choose t else z
  have agrees {S v} (hv : Sol S v) : EqOn u v (rightInterval a S) := by
    intro t ht
    have h : ∃ L w, Sol L w ∧ t ∈ rightInterval a L := ⟨S, v, hv, ht⟩
    change u t = v t
    simp only [u, dif_pos h]
    exact phase_agree hLip h.choose_spec.choose_spec.1.2.2 hv.2.2
      (h.choose_spec.choose_spec.1.2.1.trans hv.2.1.symm) ⟨h.choose_spec.choose_spec.2, ht⟩
  refine ⟨T, u, hT, (agrees h₀ ⟨le_rfl, h₀.1⟩).trans h₀.2.1, ?_, ?_⟩
  · intro t ht
    have hex : ∃ S ∈ A, (t : WithTop ℝ) < S := by
      by_contra! hf
      exact (not_le_of_gt ht.2) (csSup_le nonempty hf)
    obtain ⟨S, ⟨v, hv⟩, htS⟩ := hex
    have htS' : t ∈ rightInterval a S := ⟨ht.1, htS⟩
    have he := agrees hv htS'
    rw [he]
    have hsets := (rightInterval_eventually a htS').trans (rightInterval_eventually a ht).symm
    apply ((hv.2.2 t htS').congr_set hsets).congr_of_eventuallyEq _ he
    filter_upwards [nhdsWithin_le_nhds hsets, self_mem_nhdsWithin] with s hs hst
    exact agrees hv (Eq.mpr hs hst)
  · intro S v hS hv hd
    exact ⟨le_csSup bound ⟨v, hS, hv, hd⟩, agrees ⟨hS, hv, hd⟩⟩



private theorem phase_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E}
    (hF : Continuous (fun p : ℝ × E => F p.1 p.2))
    (hLip : ∀ t z, ∃ (δ R : ℝ) (K : ℝ≥0), 0 < δ ∧ 0 < R ∧
      ∀ s ∈ ball t δ, LipschitzOnWith K (F s) (closedBall z R))
    (a : ℝ) (z : E) :
    ∃ (T : WithTop ℝ) (u : ℝ → E), (a : WithTop ℝ) < T ∧ u a = z ∧
      ∀ t ∈ rightInterval a T, HasDerivWithinAt u (F t (u t)) (rightInterval a T) t := by
  obtain ⟨δ, R, K, hδ, hR, hL⟩ := hLip a z
  have near : {p : ℝ × E | F p.1 p.2 ∈ ball (F a z) 1} ∈ 𝓝 (a, z) :=
    hF.continuousAt.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp near
  let A : ℝ≥0 := ⟨min R (ρ / 2), by positivity⟩
  let M : ℝ≥0 := ⟨‖F a z‖ + 1, by positivity⟩
  have hA : 0 < (A : ℝ) := by
    change 0 < min R (ρ / 2)
    exact lt_min hR (half_pos hρ)
  have hM : 0 < (M : ℝ) := by
    change 0 < ‖F a z‖ + 1
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let ε := min (min (δ / 2) (ρ / 2)) ((A : ℝ) / M)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεA : (M : ℝ) * ε ≤ A := by
    calc
      _ ≤ (M : ℝ) * ((A : ℝ) / M) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = A := by field_simp
  let a₀ : Icc a (a + ε) := ⟨a, le_rfl, by linarith⟩
  have hpicard : IsPicardLindelof F a₀ z A 0 M K := by
    constructor
    · intro t ht
      apply (hL t (mem_ball.mpr ?_)).mono (closedBall_subset_closedBall (min_le_left _ _))
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    · intro x _
      exact (hF.comp (continuous_id.prodMk continuous_const)).continuousOn
    · intro t ht x hx
      have hp : (t, x) ∈ ball (a, z) ρ := by
        change max (dist t a) (dist x z) < ρ
        refine max_lt_iff.mpr ⟨?_, ?_⟩
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        · exact ((mem_closedBall.mp hx).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
      have hd := mem_ball.mp (hρsub hp)
      rw [dist_eq_norm] at hd
      change ‖F t x - F a z‖ < 1 at hd
      change ‖F t x‖ ≤ ‖F a z‖ + 1
      exact (norm_le_norm_sub_add (F t x) (F a z)).trans (by linarith)
    · change (M : ℝ) * max (a + ε - a) (a - a) ≤ (A : ℝ) - 0
      simpa [max_eq_left hε.le] using hεA
  obtain ⟨u, hu, hdu⟩ := hpicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨↑(a + ε), u, WithTop.coe_lt_coe.mpr (by linarith), hu, fun t ht => ?_⟩
  have hts : t < a + ε := WithTop.coe_lt_coe.mp ht.2
  exact (hdu t ⟨ht.1, hts.le⟩).mono fun s hs => ⟨hs.1, (WithTop.coe_lt_coe.mp hs.2).le⟩

private theorem phase_lipschitz {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A B : ℝ → ℝ} {g : H → H} (hA : Continuous A) (hB : Continuous B)
    (hg : LocallyLipschitz g) (t : ℝ) (z : H × H) :
    ∃ (δ R : ℝ) (K : ℝ≥0), 0 < δ ∧ 0 < R ∧
      ∀ s ∈ ball t δ, LipschitzOnWith K (fun w : H × H => (w.2, A s • w.2 + B s • g w.1))
        (closedBall z R) := by
  obtain ⟨L, U, hU, hL⟩ := (locallyLipschitzOn_univ.mpr hg) (mem_univ z.1)
  rw [nhdsWithin_univ] at hU
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp hU
  have near : {s : ℝ | A s ∈ ball (A t) 1 ∧ B s ∈ ball (B t) 1} ∈ 𝓝 t :=
    (hA.continuousAt.eventually (ball_mem_nhds _ zero_lt_one)).and
      (hB.continuousAt.eventually (ball_mem_nhds _ zero_lt_one))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp near
  let C : ℝ≥0 := ⟨‖A t‖ + 1, by positivity⟩
  let D : ℝ≥0 := ⟨‖B t‖ + 1, by positivity⟩
  refine ⟨δ, ρ / 2, max 1 (C + D * L), hδ, half_pos hρ, fun s hs => ?_⟩
  have hAn : ‖A s‖ ≤ C := by
    have hn := mem_ball.mp (hδsub hs).1
    rw [dist_eq_norm] at hn
    change ‖A s‖ ≤ ‖A t‖ + 1
    exact (norm_le_norm_sub_add (A s) (A t)).trans (by linarith)
  have hBn : ‖B s‖ ≤ D := by
    have hn := mem_ball.mp (hδsub hs).2
    rw [dist_eq_norm] at hn
    change ‖B s‖ ≤ ‖B t‖ + 1
    exact (norm_le_norm_sub_add (B s) (B t)).trans (by linarith)
  apply LipschitzOnWith.prodMk LipschitzWith.prod_snd.lipschitzOnWith
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro x hx y hy
  have inU {w : H × H} (hw : w ∈ closedBall z (ρ / 2)) : w.1 ∈ U := by
    apply hρU (mem_ball.mpr _)
    have hdist : max (dist w.1 z.1) (dist w.2 z.2) ≤ ρ / 2 := mem_closedBall.mp hw
    exact ((le_max_left _ _).trans hdist).trans_lt (half_lt_self hρ)
  have hfst : ‖x.1 - y.1‖ ≤ ‖x - y‖ := le_max_left _ _
  have hsnd : ‖x.2 - y.2‖ ≤ ‖x - y‖ := le_max_right _ _
  calc
    _ = ‖A s • (x.2 - y.2) + B s • (g x.1 - g y.1)‖ := by congr 1; module
    _ ≤ ‖A s‖ * ‖x.2 - y.2‖ + ‖B s‖ * ‖g x.1 - g y.1‖ := by
      simpa only [norm_smul] using norm_add_le (A s • (x.2 - y.2)) (B s • (g x.1 - g y.1))
    _ ≤ C * ‖x - y‖ + D * (L * ‖x - y‖) := by
      gcongr
      exact (hL.norm_sub_le (inU hx) (inU hy)).trans (by gcongr)
    _ = ↑(C + D * L) * ‖x - y‖ := by push_cast; ring

private theorem second_order_maximal {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {A B : ℝ → ℝ} {g : H → H} (hA : Continuous A) (hB : Continuous B)
    (hg : LocallyLipschitz g) (a : ℝ) (x₀ v₀ : H) :
    let Sol : WithTop ℝ → (ℝ → H) → Prop := fun T x =>
      let I := rightInterval a T
      let v := derivWithin x I
      x a = x₀ ∧ v a = v₀ ∧ ContDiffOn ℝ 2 x I ∧
        ∀ t ∈ I, derivWithin v I t = A t • v t + B t • g (x t)
    ∃ T : WithTop ℝ, ∃ x : ℝ → H, (a : WithTop ℝ) < T ∧ Sol T x ∧
      ∀ (S : WithTop ℝ) (y : ℝ → H), (a : WithTop ℝ) < S → Sol S y →
        S ≤ T ∧ EqOn x y (rightInterval a S) := by
  let F (t : ℝ) (w : H × H) := (w.2, A t • w.2 + B t • g w.1)
  have hF : Continuous (fun p : ℝ × (H × H) => F p.1 p.2) := by
    have hfst := continuous_fst.comp (continuous_snd : Continuous (Prod.snd : ℝ × (H × H) → H × H))
    have hsnd := continuous_snd.comp (continuous_snd : Continuous (Prod.snd : ℝ × (H × H) → H × H))
    exact hsnd.prodMk (((hA.comp continuous_fst).smul hsnd).add
      ((hB.comp continuous_fst).smul (hg.continuous.comp hfst)))
  have hL := phase_lipschitz hA hB hg
  obtain ⟨T, u, hT, hu₀, hu, greatest⟩ :=
    phase_maximal (F := F) hL (phase_local hF hL a (x₀, v₀))
  let x (t : ℝ) := (u t).1
  let w (t : ℝ) := (u t).2
  let I := rightInterval a T
  have hxd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt x (w t) I t := by
    simpa [x, w, F, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have hwd (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt w (A t • w t + B t • g (x t)) I t := by
    simpa [x, w, F, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)
  have hI := rightInterval_uniqueDiff a T
  have hw : EqOn (derivWithin x I) w I := fun t ht => (hxd t ht).derivWithin (hI t ht)
  have huc : ContinuousOn u I := fun t ht => (hu t ht).continuousWithinAt
  have hwc : ContinuousOn w I := continuous_snd.comp_continuousOn huc
  have hxc : ContinuousOn x I := continuous_fst.comp_continuousOn huc
  have hw1 : ContDiffOn ℝ 1 w I := (contDiffOn_one_iff_derivWithin hI).mpr
    ⟨fun t ht => (hwd t ht).differentiableWithinAt,
      ((hA.continuousOn.smul hwc).add (hB.continuousOn.smul
        (hg.continuous.comp_continuousOn hxc))).congr fun t ht => (hwd t ht).derivWithin (hI t ht)⟩
  have hx2 : ContDiffOn ℝ 2 x I := (contDiffOn_succ_iff_derivWithin hI).mpr
    ⟨fun t ht => (hxd t ht).differentiableWithinAt, by simp, hw1.congr hw⟩
  refine ⟨T, x, hT, ⟨congrArg Prod.fst hu₀, (hw ⟨le_rfl, hT⟩).trans (congrArg Prod.snd hu₀),
    hx2, ?_⟩, ?_⟩
  · intro t ht
    rw [derivWithin_congr hw (hw ht), hw ht]
    exact (hwd t ht).derivWithin (hI t ht)
  · intro S y hS ⟨hy₀, hv₀, hy2, hy⟩
    let J := rightInterval a S
    let v := derivWithin y J
    have hJ := rightInterval_uniqueDiff a S
    have hv1 : ContDiffOn ℝ 1 v J := (contDiffOn_succ_iff_derivWithin hJ).mp hy2 |>.2.2
    have hphase : ∀ t ∈ J, HasDerivWithinAt (fun s => (y s, v s))
        (F t (y t, v t)) J t := by
      intro t ht
      rw [show F t (y t, v t) = (v t, derivWithin v J t) from
        congrArg (Prod.mk (v t)) (hy t ht).symm]
      exact ((hy2.differentiableOn (by norm_num) t ht).hasDerivWithinAt).prodMk
        ((hv1.differentiableOn (by norm_num) t ht).hasDerivWithinAt)
    obtain ⟨hST, he⟩ := greatest S (fun s => (y s, v s)) hS (Prod.ext hy₀ hv₀) hphase
    exact ⟨hST, fun t ht => congrArg Prod.fst (he ht)⟩


/-- Proposition 5.1, maximal right-hand existence and uniqueness for equation (27). -/
theorem prop_10 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (t₀ : ℝ) (p q r : ℝ → ℝ) (Φ : H → ℝ) (x₀ v₀ : H)
    (hp : ContinuousOn p (Set.Ici t₀)) (hq : ContinuousOn q (Set.Ici t₀))
    (hr : ContinuousOn r (Set.Ici t₀)) (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hq_nonneg : ∀ t ≥ t₀, 0 ≤ q t) (hr_nonneg : ∀ t ≥ t₀, 0 ≤ r t)
    (hΦ : ContDiff ℝ 1 Φ) (hgrad : LocallyLipschitz (gradient Φ)) :
    let I : WithTop ℝ → Set ℝ := fun T => {t | t₀ ≤ t ∧ (t : WithTop ℝ) < T}
    let Sol : WithTop ℝ → (ℝ → H) → Prop := fun T x =>
      let v := derivWithin x (I T)
      x t₀ = x₀ ∧ v t₀ = v₀ ∧ ContDiffOn ℝ 2 x (I T) ∧
        ∀ t ∈ I T,
          p t • derivWithin v (I T) t + q t • v t + r t • gradient Φ (x t) = 0
    ∃ T : WithTop ℝ, ∃ x : ℝ → H, (t₀ : WithTop ℝ) < T ∧ Sol T x ∧
      ∀ (S : WithTop ℝ) (y : ℝ → H), (t₀ : WithTop ℝ) < S → Sol S y →
        S ≤ T ∧ Set.EqOn x y (I S) := by
  dsimp only
  let P (t : ℝ) := p (max t t₀)
  let Q (t : ℝ) := q (max t t₀)
  let R (t : ℝ) := r (max t t₀)
  let A (t : ℝ) := -Q t / P t
  let B (t : ℝ) := -R t / P t
  have hPnz (t : ℝ) : P t ≠ 0 := (hp_pos _ (le_max_right _ _)).ne'
  have extend_continuous (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici t₀)) :
      Continuous (fun t => f (max t t₀)) :=
    hf.comp_continuous (continuous_id.max continuous_const) (fun t => Set.mem_Ici.mpr (le_max_right t t₀))
  have hA : Continuous A := (extend_continuous q hq).neg.div (extend_continuous p hp) hPnz
  have hB : Continuous B := (extend_continuous r hr).neg.div (extend_continuous p hp) hPnz
  have normalized (t : ℝ) (ht : t₀ ≤ t) (a v g : H) :
      a = A t • v + B t • g ↔ p t • a + q t • v + r t • g = 0 := by
    have hpn := (hp_pos t ht).ne'
    have hqa : p t * A t = -q t := by
      simp only [A, Q, P, max_eq_left ht]
      field_simp
    have hrb : p t * B t = -r t := by
      simp only [B, R, P, max_eq_left ht]
      field_simp
    have hcalc : p t • (A t • v + B t • g) = -(q t • v + r t • g) := by
      simp only [smul_add, smul_smul, hqa, hrb]
      module
    constructor
    · intro ha
      rw [ha, hcalc]
      module
    · intro ha
      have he : p t • a = p t • (A t • v + B t • g) := by
        rw [hcalc]
        exact eq_neg_of_add_eq_zero_left (by simpa only [← add_assoc] using ha)
      have hinv := congrArg (fun w : H => (p t)⁻¹ • w) he
      simpa only [smul_smul, inv_mul_cancel₀ hpn, one_smul] using hinv
  obtain ⟨T, x, hT, ⟨hx₀, hv₀, hx2, hx⟩, greatest⟩ :=
    second_order_maximal hA hB hgrad t₀ x₀ v₀
  refine ⟨T, x, hT, ⟨hx₀, hv₀, hx2, ?_⟩, ?_⟩
  · intro t ht
    have ht' : t ∈ rightInterval t₀ T := ht
    exact (normalized t ht'.1 _ _ _).mp (hx t ht')
  · intro S y hS ⟨hy₀, hv₀, hy2, hy⟩
    refine greatest S y hS ⟨hy₀, hv₀, hy2, ?_⟩
    intro t ht
    exact (normalized t ht.1 _ _ _).mpr (hy t ht)
