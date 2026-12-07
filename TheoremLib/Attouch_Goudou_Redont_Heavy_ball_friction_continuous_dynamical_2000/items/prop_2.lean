import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_3
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_4
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

open Filter

def IsStronglyConvexOnBounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradPhi : H → H) : Prop := ∀ R : ℝ, 0 < R → ∃ beta : ℝ → ℝ,
  (∀ s, 0 ≤ beta s) ∧ (∀ u : ℕ → ℝ,
    Tendsto (fun n => beta (u n)) Filter.atTop (nhds 0) → Tendsto u Filter.atTop (nhds 0)) ∧
  ∀ x y : H, ‖x‖ < R → ‖y‖ < R →
    beta ‖x - y‖ ≤ inner ℝ (gradPhi x - gradPhi y) (x - y)

private theorem hbf_grad_eq_zero_of_argmin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) {z : H} (hz : z ∈ argmin data.Phi) : data.gradPhi z = 0 := by
  apply norm_eq_zero.mp
  have hmin : IsLocalMin (fun s : ℝ => data.Phi (z + s • data.gradPhi z)) 0 := by
    unfold IsLocalMin IsMinFilter
    apply Filter.Eventually.of_forall
    intro s
    simpa using hz (z + s • data.gradPhi z)
  have hi : inner ℝ (data.gradPhi z) (data.gradPhi z) = 0 :=
    hmin.hasDerivAt_eq_zero (data.gradPhi_is_gradient z (data.gradPhi z))
  rw [real_inner_self_eq_norm_sq] at hi
  exact sq_eq_zero_iff.mp hi

private theorem hbf_forward_bounded_of_weak_limit
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : ℝ → H} {z : H} (hx : ContinuousOn x (Set.Ici 0))
    (hweak : ∀ w : H, Tendsto (fun t => inner ℝ (x t) w) atTop
      (nhds (inner ℝ z w))) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ 0, ‖x t‖ ≤ M := by
  let g (t : Set.Ici (0 : ℝ)) : H →L[ℝ] ℝ := InnerProductSpace.toDual ℝ H (x t)
  have hb (w : H) : ∃ C : ℝ, ∀ t, ‖g t w‖ ≤ C := by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hweak w) 1 zero_lt_one
    have hc : ContinuousOn (fun t => inner ℝ (x t) w) (Set.Icc 0 (max 0 T)) :=
      ((continuous_id.inner continuous_const).comp_continuousOn hx).mono Set.Icc_subset_Ici_self
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (isCompact_Icc.image_of_continuousOn hc).isBounded
    refine ⟨max B (‖inner ℝ z w‖ + 1), fun ⟨t, ht⟩ => ?_⟩
    change ‖inner ℝ (x t) w‖ ≤ _
    by_cases htT : T ≤ t
    · have hd := hT t htT
      rw [dist_eq_norm] at hd
      calc
        ‖inner ℝ (x t) w‖ ≤ ‖inner ℝ (x t) w - inner ℝ z w‖ + ‖inner ℝ z w‖ := by
          simpa only [sub_add_cancel] using
            (norm_add_le (inner ℝ (x t) w - inner ℝ z w) (inner ℝ z w))
        _ ≤ ‖inner ℝ z w‖ + 1 := by linarith
        _ ≤ _ := le_max_right _ _
    · exact (hB _ ⟨t, ⟨ht, (le_of_not_ge htT).trans (le_max_right 0 T)⟩, rfl⟩).trans
        (le_max_left _ _)
  obtain ⟨M, hM⟩ := banach_steinhaus hb
  refine ⟨M, (norm_nonneg _).trans (hM ⟨0, Set.self_mem_Ici⟩), fun t ht => ?_⟩
  simpa [g] using hM ⟨t, ht⟩

private theorem hbf_tendsto_zero_of_beta_tendsto_zero
    (beta : ℝ → ℝ)
    (hseq : ∀ u : ℕ → ℝ,
      Tendsto (fun n => beta (u n)) Filter.atTop (nhds 0) →
        Tendsto u Filter.atTop (nhds 0))
    (r : ℝ → ℝ)
    (hr : Tendsto (fun t => beta (r t)) Filter.atTop (nhds 0)) :
    Tendsto r Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra h
  push Not at h
  choose t ht_ge ht_bad using h
  have htend : Tendsto (fun n : ℕ => t n) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge b
    filter_upwards [Filter.eventually_atTop.2 ⟨n, fun k hk => hk⟩] with k hk
    have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact le_trans hn (le_trans hnk (ht_ge (k : ℝ)))
  have hbeta : Tendsto (fun n : ℕ => beta (r (t n))) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using hr.comp htend
  have hzero := hseq (fun n => r (t n)) hbeta
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) ε hε
  have := hN N le_rfl
  exact not_lt_of_ge (ht_bad N) this

theorem hbf_strong_convergence_for_strongly_convex_potential
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (hlambda : 0 < lambda)
    (hconvex : ConvexOn ℝ Set.univ data.Phi) (hmin : (argmin data.Phi).Nonempty)
    (hstrong : IsStronglyConvexOnBounded data.gradPhi)
    (x v a : ℝ → H)
    (hsys : IsHBFSystemOn data lambda 1 x v a (Set.Ici 0)) :
    ∃ z, z ∈ argmin data.Phi ∧ (∀ w ∈ argmin data.Phi, w = z) ∧
      Tendsto x Filter.atTop (nhds z) := by
  obtain ⟨xw, vw, aw, z, hxw0, hvw0, hsysw, hz, hweak, _⟩ :=
    hbf_weak_convergence_for_convex_potential data lambda hlambda hconvex hmin (x 0) (v 0)
  have hmatchw := (hbf_forward_unique hsysw hsys hxw0 hvw0).1
  have hweakx (w : H) : Tendsto (fun t => inner ℝ (x t) w) atTop
      (nhds (inner ℝ z w)) := by
    apply (hweak w).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hmatchw ht]
  have hxc : ContinuousOn x (Set.Ici 0) :=
    fun t ht => (hsys.1 t ht).continuousWithinAt
  obtain ⟨M, hM0, hM⟩ := hbf_forward_bounded_of_weak_limit hxc hweakx
  obtain ⟨xe, hxe, _⟩ :=
    hbf_global_existence_energy data lambda 1 hlambda (by norm_num) (x 0) (v 0)
  obtain ⟨_, hxe0, ve, ae, _, _, hve0, hsyse, hasympt⟩ := hxe
  have ⟨hmatchx, _, _⟩ := hbf_forward_unique hsyse hsys hxe0 hve0
  have hxebounded : Bornology.IsBounded (xe '' Set.Ici 0) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simpa only [hmatchx ht] using hM t ht
  let R : ℝ := M + ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨beta, hbeta0, hbetaseq, hmono⟩ := hstrong R hR
  have hzR : ‖z‖ < R := by dsimp [R]; linarith [norm_nonneg z]
  have hxR : ∀ t ≥ 0, ‖x t‖ < R := by
    intro t ht
    dsimp [R]
    linarith [hM t ht, norm_nonneg z]
  have hgradz : data.gradPhi z = 0 := hbf_grad_eq_zero_of_argmin data hz
  have hunique : ∀ w ∈ argmin data.Phi, w = z := by
    intro w hw
    let Rw : ℝ := ‖w‖ + ‖z‖ + 1
    have hRw : 0 < Rw := by dsimp [Rw]; positivity
    obtain ⟨bw, hbw0, hbwseq, hmw⟩ := hstrong Rw hRw
    have hwR : ‖w‖ < Rw := by dsimp [Rw]; linarith [norm_nonneg z]
    have hzRw : ‖z‖ < Rw := by dsimp [Rw]; linarith [norm_nonneg w]
    have hgradw : data.gradPhi w = 0 := hbf_grad_eq_zero_of_argmin data hw
    have hbw : bw ‖w - z‖ = 0 := by
      apply le_antisymm
      · simpa [hgradw, hgradz] using hmw w z hwR hzRw
      · exact hbw0 _
    have hconst : Tendsto (fun _ : ℕ => bw ‖w - z‖) Filter.atTop (nhds 0) := by
      simp [hbw]
    have hlim := hbwseq (fun _ : ℕ => ‖w - z‖) hconst
    have hnorm : ‖w - z‖ = 0 := by
      have hconst' : Tendsto (fun _ : ℕ => ‖w - z‖) Filter.atTop (nhds ‖w - z‖) := tendsto_const_nhds
      exact tendsto_nhds_unique hconst' hlim
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  rcases hasympt with ⟨Einf, hE, hElim, hvbdd, hvint, htail⟩
  obtain ⟨_, _, _, hgrade, _⟩ := htail hxebounded
  have hgrad : Tendsto (fun t => data.gradPhi (x t)) atTop (nhds 0) := by
    apply hgrade.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hmatchx ht]
  have hpoint : ∀ t : ℝ, 0 ≤ t →
      beta ‖z - x t‖ ≤ inner ℝ (-data.gradPhi (x t)) (z - x t) := by
    intro t ht
    simpa [hgradz] using hmono z (x t) hzR (hxR t ht)
  have hdist : ∀ t ≥ 0, ‖z - x t‖ ≤ ‖z‖ + M := by
    intro t ht
    calc
      ‖z - x t‖ ≤ ‖z‖ + ‖x t‖ := norm_sub_le _ _
      _ ≤ ‖z‖ + M := add_le_add_right (hM t ht) _
  have hupper : ∀ t : ℝ, 0 ≤ t → beta ‖z - x t‖ ≤ ‖data.gradPhi (x t)‖ * (‖z‖ + M) := by
    intro t ht
    calc
      beta ‖z - x t‖ ≤ inner ℝ (-data.gradPhi (x t)) (z - x t) := hpoint t ht
      _ ≤ ‖data.gradPhi (x t)‖ * ‖z - x t‖ := by
        simpa only [norm_neg] using real_inner_le_norm (-data.gradPhi (x t)) (z - x t)
      _ ≤ ‖data.gradPhi (x t)‖ * (‖z‖ + M) :=
        mul_le_mul_of_nonneg_left (hdist t ht) (norm_nonneg _)
  have htop : Tendsto (fun t => ‖data.gradPhi (x t)‖ * (‖z‖ + M)) atTop (nhds 0) := by
    simpa using (hgrad.norm.mul_const (‖z‖ + M))
  have hbeta : Tendsto (fun t => beta ‖z - x t‖) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    · filter_upwards with t
      exact hbeta0 _
    · filter_upwards [Filter.eventually_atTop.2 ⟨0, fun _ h => h⟩] with t ht
      exact hupper t ht
  have hnorm : Tendsto (fun t => ‖x t - z‖) Filter.atTop (nhds 0) := by
    have h' : Tendsto (fun t => beta ‖x t - z‖) Filter.atTop (nhds 0) := by
      simpa [norm_sub_rev] using hbeta
    exact hbf_tendsto_zero_of_beta_tendsto_zero beta hbetaseq _ h'
  refine ⟨z, hz, hunique, ?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
