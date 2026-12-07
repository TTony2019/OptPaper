import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_3
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_4
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_7
import Mathlib

open scoped InnerProductSpace

open ERealFunction
namespace Attouch2019

/-- The open dry-friction ball also gives the endpoint linear lower bound. -/
private theorem dry_friction_linear_lower_bound_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : H → ℝ) (subd : H → Set H) {r : ℝ} (hφ0 : φ 0 = 0)
    (hDF : HasDryFriction φ subd r) (v : H) : r * ‖v‖ ≤ φ v := by
  have hr := hDF.radius_pos
  have hclosed : IsClosed (subdifferential φ 0) := by
    rw [subdifferential]
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro y
    change IsClosed {u : H | (⟪y - 0, u⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ y : EReal)}
    have hseteq : {u : H | (⟪y - 0, u⟫_ℝ : EReal) + (φ 0 : EReal) ≤ (φ y : EReal)} =
        {u : H | ⟪y - 0, u⟫_ℝ + φ 0 ≤ φ y} := by
      ext u
      simp only [Set.mem_setOf_eq]
      norm_cast
    rw [hseteq]
    exact isClosed_le (continuous_const.inner continuous_id |>.add continuous_const)
      continuous_const
  by_cases hv : v = 0
  · simp [hv, hφ0]
  · let p : H := r • (‖v‖⁻¹ • v)
    have hp_norm : ‖p‖ = r := by
      dsimp [p]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv))]
      field_simp [norm_ne_zero_iff.mpr hv]
    have hp_closed : p ∈ Metric.closedBall 0 r := by
      simpa [Metric.mem_closedBall, dist_eq_norm, hp_norm]
    have hp_closure : p ∈ closure (Metric.ball 0 r) := by
      rw [closure_ball (0 : H) (ne_of_gt hr)]
      exact hp_closed
    have hp : p ∈ subdifferential φ 0 :=
      closure_minimal hDF.ball_subset hclosed hp_closure
    have hpv : inner ℝ p v ≤ φ v :=
      (mem_convexSubdifferential_zero_iff φ hφ0 p).mp hp v
    have hinner : inner ℝ p v = r * ‖v‖ := by
      dsimp [p]
      rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [norm_ne_zero_iff.mpr hv]
    linarith

/-- Polarization in a real inner-product space, in the form used by IPGDF. -/
private theorem ipgdf_polarization_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u v : H) :
    inner ℝ (u - v) u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ‖v‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := by
  have hnorm : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ v u + ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm u v]
    ring
  rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm]
  ring

/-- The second finite difference is the scaled difference of adjacent velocities. -/
private theorem ipgdf_acceleration_identity_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {h : ℝ} (hh : 0 < h) (x : ℕ → H) (k : ℕ) (hk : 1 ≤ k) :
    x (k + 1) - 2 • x k + x (k - 1) =
      h • (h⁻¹ • (x (k + 1) - x k) - h⁻¹ • (x k - x (k - 1))) := by
  rw [smul_sub, smul_smul, smul_smul]
  simp only [mul_inv_cancel₀ hh.ne', one_smul]
  abel

/-- A sequence with summable successive distances converges in a complete normed group. -/
private theorem tendsto_of_summable_successive_norm_local
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] (u : ℕ → H)
    (hu : Summable (fun n => ‖u (n + 1) - u n‖)) :
    ∃ xlim, Filter.Tendsto u Filter.atTop (nhds xlim) := by
  let d : ℕ → H := fun n => u (n + 1) - u n
  have hd : Summable d := by
    apply Summable.of_norm
    simpa [d] using hu
  refine ⟨u 0 + ∑' n, d n, ?_⟩
  have hsum (n : ℕ) : u n = u 0 + ∑ i ∈ Finset.range n, d i := by
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          u (n + 1) = (u (n + 1) - u n) + u n := (sub_add_cancel _ _).symm
          _ = u n + (u (n + 1) - u n) := add_comm _ _
          _ = u 0 + (∑ i ∈ Finset.range n, d i) + d n := by
            rw [← ih]
          _ = u 0 + ∑ i ∈ Finset.range (n + 1), d i := by
            rw [Finset.sum_range_succ, add_assoc]
  have hpartial : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (∑' n, d n)) := hd.hasSum.tendsto_sum_nat
  have ht : Filter.Tendsto (fun n => u 0 + ∑ i ∈ Finset.range n, d i)
      Filter.atTop (nhds (u 0 + ∑' n, d n)) := tendsto_const_nhds.add hpartial
  apply Filter.Tendsto.congr (f₁ := fun n => u 0 + ∑ i ∈ Finset.range n, d i)
    (f₂ := u) (fun n => (hsum n).symm) ht

/-- Telescoping one-step energy dissipation estimates. -/
private theorem ipgdf_finite_energy_sum_local {E a b : ℕ → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c)
    (hstep : ∀ k, 1 ≤ k → E (k + 1) - E k + r * a k + c * b k ≤ 0)
    (hE : ∀ k, 0 ≤ E k) : ∀ N,
    r * (∑ i ∈ Finset.range N, a (i + 1)) +
      c * (∑ i ∈ Finset.range N, b (i + 1)) ≤ E 1 := by
  intro N
  have htel : ∀ N, r * (∑ i ∈ Finset.range N, a (i + 1)) +
      c * (∑ i ∈ Finset.range N, b (i + 1)) ≤ E 1 - E (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hs := hstep (N + 1) (by omega)
        linarith
  linarith [htel N, hE (N + 1)]

set_option maxHeartbeats 1500000
/-- Theorem 2.1: IPGDF has finite length, a strong limit, and a stationary limit. -/
theorem ipgdf_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (prox : ℝ → H → H) (grad : H → H)
    (hgrad : HasGradient f grad) (L h γ r : ℝ) (hL : HasLipschitzGradient grad L)
    (hinf : ∃ m, ∀ z, m ≤ f z) (hh : 0 < h) (hγ : 0 < γ) (hLpos : 0 < L)
    (hφconv : ConvexOn ℝ Set.univ φ) (hφcont : Continuous φ) (hφ0 : φ 0 = 0)
    (hproper : ∃ z, φ z = φ z) (hDF : HasDryFriction φ subd r) (hstep : h ≤ 2 * γ / L)
    (x : ℕ → H) (halgo : IsIPGDF φ f prox grad h γ x) :
    ∃ xlim, Filter.Tendsto x Filter.atTop (nhds xlim) ∧ Summable (fun k => ‖x (k + 2) - x (k + 1)‖) ∧
      (∑' k, ‖x (k + 2) - x (k + 1)‖) ≤
        ((2 * h^2)⁻¹ * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f)) / r ∧
      (∑' k, ‖x (k + 2) - 2 • x (k + 1) + x k‖ ^ 2) ≤
        2 * h ^ 2 * ((2 * h^2)⁻¹ * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f)) ∧
      (∃ p ∈ subd 0, p + grad xlim = 0) := by
  rcases halgo with ⟨hprox, hlam, hrec⟩
  have hr := hDF.radius_pos
  have hden : 0 < 1 + h * γ := by positivity
  have hcoef : 0 ≤ γ / h - L / 2 := by
    rw [sub_nonneg]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 2) hh).2
    have hstep' : h * L ≤ 2 * γ := (le_div_iff₀ hLpos).mp hstep
    nlinarith
  have hfriction (v : H) : r * ‖v‖ ≤ φ v :=
    dry_friction_linear_lower_bound_local φ subd hφ0 hDF v
  have hbot : ∀ z : H, sInf (Set.range f) ≤ f z := by
    rcases hinf with ⟨m, hm⟩
    intro z
    apply csInf_le
    · exact ⟨m, by rintro _ ⟨z, rfl⟩; exact hm z⟩
    · exact ⟨z, rfl⟩
  let vel : ℕ → H := fun k => h⁻¹ • (x k - x (k - 1))
  have hdiscrete : ∀ k : ℕ, k ≥ 1 → ∃ p : H,
      p ∈ subdifferential φ (vel (k + 1)) ∧
      h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (x k) = 0 := by
    intro k hk
    let lam : ℝ := h / (1 + h * γ)
    let q : H := (h * (1 + h * γ))⁻¹ • (x k - x (k - 1)) - lam • grad (x k)
    have hupdate := (hrec k hk).2
    have hprox_eq : prox lam q = vel (k + 1) := by
      change prox lam q = h⁻¹ • (x (k + 1) - x k)
      rw [show x (k + 1) = x k + h • prox lam q by simpa [lam, q] using hupdate]
      simp [smul_smul, hh.ne']
    have hopt := hprox lam q hlam
    change IsProximalPoint φ lam q (prox lam q) at hopt
    rcases (proximal_optimality_iff φ hφconv hlam _ _).mp hopt with ⟨p, hp, heq⟩
    rw [hprox_eq] at heq hp
    refine ⟨p, hp, ?_⟩
    have heqzero : q - vel (k + 1) - lam • p = 0 := by
      rw [heq]
      abel
    have hformula :
        h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (x k) =
          -((1 + h * γ) / h) • (q - vel (k + 1) - lam • p) := by
      have hinv_sq : h * h⁻¹ ^ 2 = h⁻¹ := by
        field_simp [hh.ne']
      apply (IsUnit.smul_left_cancel
        (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hh.ne'))).mp
      dsimp [q, lam, vel]
      simp only [smul_sub, smul_add, smul_smul]
      field_simp [hh.ne']
      module
    rw [hformula, heqzero]
    simp
  let energy : ℕ → ℝ := fun k =>
    (1 / 2) * ‖vel k‖ ^ 2 + f (x k) - sInf (Set.range f)
  have henergy_nonneg (k : ℕ) : 0 ≤ energy k := by
    dsimp [energy]
    have hkinetic : 0 ≤ (1 / 2 : ℝ) * ‖vel k‖ ^ 2 := by positivity
    have hpotential : 0 ≤ f (x k) - sInf (Set.range f) :=
      sub_nonneg.mpr (hbot (x k))
    linarith
  have henergy_one : energy 1 =
      (2 * h ^ 2)⁻¹ * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f) := by
    dsimp [energy, vel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    field_simp [hh.ne']
  have hvel_step (k : ℕ) : h • vel (k + 1) = x (k + 1) - x k := by
    dsimp [vel]
    rw [smul_smul]
    simp only [mul_inv_cancel₀ hh.ne', one_smul]
  have hdrop : ∀ k : ℕ, 1 ≤ k →
      energy (k + 1) - energy k + r * ‖x (k + 1) - x k‖ +
        (1 / (2 * h ^ 2)) * ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 ≤ 0 := by
    intro k hk
    rcases hdiscrete k hk with ⟨p, hp, hrecp⟩
    have hpair := congrArg (fun z : H => inner ℝ z (h • vel (k + 1))) hrecp
    have hinert : inner ℝ (h⁻¹ • (vel (k + 1) - vel k)) (h • vel (k + 1)) =
        inner ℝ (vel (k + 1) - vel k) (vel (k + 1)) := by
      rw [inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial]
      field_simp [hh.ne']
    have hdamp : inner ℝ (γ • vel (k + 1)) (h • vel (k + 1)) =
        (γ * h) * ‖vel (k + 1)‖ ^ 2 := by
      rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [starRingEnd_apply, star_trivial]
      ring
    have hfric : inner ℝ p (h • vel (k + 1)) = h * inner ℝ p (vel (k + 1)) := by
      rw [inner_smul_right]
    have hgrad_inner : inner ℝ (grad (x k)) (h • vel (k + 1)) =
        inner ℝ (grad (x k)) (x (k + 1) - x k) := by rw [hvel_step]
    have hpair_nf : inner ℝ (vel (k + 1) - vel k) (vel (k + 1)) +
        (γ * h) * ‖vel (k + 1)‖ ^ 2 + h * inner ℝ p (vel (k + 1)) +
        inner ℝ (grad (x k)) (x (k + 1) - x k) = 0 := by
      simpa only [inner_add_left, hinert, hdamp, hfric, hgrad_inner, inner_zero_left,
        add_zero] using hpair
    have hsubgrad : φ (vel (k + 1)) ≤ inner ℝ p (vel (k + 1)) := by
      simpa only [ge_iff_le] using inner_subgradient_ge_value φ hφ0 hp
    have hfric_pair : h * (r * ‖vel (k + 1)‖) ≤
        h * inner ℝ p (vel (k + 1)) :=
      mul_le_mul_of_nonneg_left (le_trans (hfriction (vel (k + 1))) hsubgrad) hh.le
    have hdesc := descent_inequality f grad L hgrad hL (x k) (x (k + 1))
    have hgrad_pair : f (x (k + 1)) - f (x k) -
        (L / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
        inner ℝ (grad (x k)) (x (k + 1) - x k) := by
      linarith
    have hpolar := ipgdf_polarization_local (vel (k + 1)) (vel k)
    have hacc := ipgdf_acceleration_identity_local hh x k hk
    have hincnorm : ‖x (k + 1) - x k‖ = h * ‖vel (k + 1)‖ := by
      rw [← hvel_step k, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hfric_inc : r * ‖x (k + 1) - x k‖ ≤ h * inner ℝ p (vel (k + 1)) := by
      rw [hincnorm]
      nlinarith [hfric_pair]
    have hraw : (1 / 2 : ℝ) * ‖vel (k + 1)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖vel k‖ ^ 2 + (1 / 2 : ℝ) * ‖vel (k + 1) - vel k‖ ^ 2 +
        (γ * h) * ‖vel (k + 1)‖ ^ 2 + r * ‖x (k + 1) - x k‖ +
        f (x (k + 1)) - f (x k) - (L / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤ 0 := by
      rw [hpolar] at hpair_nf
      linarith
    have hincsq : ‖x (k + 1) - x k‖ ^ 2 = h ^ 2 * ‖vel (k + 1)‖ ^ 2 := by
      rw [hincnorm]
      ring
    have haccsq : ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2 =
        h ^ 2 * ‖vel (k + 1) - vel k‖ ^ 2 := by
      have hveldiff : h⁻¹ • (x (k + 1) - x k) - h⁻¹ • (x k - x (k - 1)) =
          vel (k + 1) - vel k := by
        dsimp [vel]
      rw [hacc, hveldiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
      ring
    dsimp [energy]
    rw [haccsq]
    have hrem : 0 ≤ (γ / h - L / 2) * ‖x (k + 1) - x k‖ ^ 2 :=
      mul_nonneg hcoef (sq_nonneg _)
    rw [hincsq] at hraw hrem
    field_simp [hh.ne'] at hraw hrem ⊢
    nlinarith
  have hfinite := ipgdf_finite_energy_sum_local
    (E := energy) (a := fun k => ‖x (k + 1) - x k‖)
    (b := fun k => ‖x (k + 1) - 2 • x k + x (k - 1)‖ ^ 2)
    hr (by positivity) hdrop henergy_nonneg
  have hprefix_len (N : ℕ) :
      ∑ i ∈ Finset.range N, ‖x (i + 2) - x (i + 1)‖ ≤ energy 1 / r := by
    have hnonneg : 0 ≤ (1 / (2 * h ^ 2)) *
        ∑ i ∈ Finset.range N, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 := by
      apply mul_nonneg
      · positivity
      · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have hbound := hfinite N
    have hbound' : r * ∑ i ∈ Finset.range N, ‖x (i + 2) - x (i + 1)‖ +
        (1 / (2 * h ^ 2)) * ∑ i ∈ Finset.range N,
          ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 ≤ energy 1 := by
      simpa only [Nat.add_assoc, Nat.add_sub_cancel, Function.comp_apply] using hbound
    apply (le_div_iff₀ hr).2
    linarith
  have hprefix_acc (N : ℕ) :
      ∑ i ∈ Finset.range N, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 ≤
        2 * h ^ 2 * energy 1 := by
    have hnonneg : 0 ≤ r * ∑ i ∈ Finset.range N, ‖x (i + 2) - x (i + 1)‖ := by
      exact mul_nonneg hr.le (Finset.sum_nonneg fun i _ => norm_nonneg _)
    have hbound := hfinite N
    have hbound' : r * ∑ i ∈ Finset.range N, ‖x (i + 2) - x (i + 1)‖ +
        (1 / (2 * h ^ 2)) * ∑ i ∈ Finset.range N,
          ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 ≤ energy 1 := by
      simpa only [Nat.add_assoc, Nat.add_sub_cancel, Function.comp_apply] using hbound
    have hc_bound : (1 / (2 * h ^ 2)) * ∑ i ∈ Finset.range N,
        ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 ≤ energy 1 := by
      linarith
    have hscale : 0 ≤ 2 * h ^ 2 := by positivity
    have hident :
        ∑ i ∈ Finset.range N, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2 =
          (2 * h ^ 2) * ((1 / (2 * h ^ 2)) *
            ∑ i ∈ Finset.range N, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2) := by
      field_simp [hh.ne']
    rw [hident]
    exact mul_le_mul_of_nonneg_left hc_bound hscale
  have hinc_sum : Summable (fun i => ‖x (i + 2) - x (i + 1)‖) :=
    summable_of_sum_range_le (fun i => norm_nonneg _) hprefix_len
  have hinc_tsum : (∑' i, ‖x (i + 2) - x (i + 1)‖) ≤ energy 1 / r :=
    Real.tsum_le_of_sum_range_le (fun i => norm_nonneg _) hprefix_len
  have hacc_tsum : (∑' i, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2) ≤
      2 * h ^ 2 * energy 1 :=
    Real.tsum_le_of_sum_range_le (fun i => sq_nonneg _) hprefix_acc
  have hsuccessive : Summable (fun i => ‖x (i + 1) - x i‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.add_assoc] using hinc_sum
  rcases tendsto_of_summable_successive_norm_local x hsuccessive with ⟨xlim, hxlim⟩
  have hinc_tsum_bound : (∑' i, ‖x (i + 2) - x (i + 1)‖) ≤
      ((2 * h ^ 2)⁻¹ * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f)) / r := by
    rw [← henergy_one]
    exact hinc_tsum
  have hacc_tsum_bound : (∑' i, ‖x (i + 2) - 2 • x (i + 1) + x i‖ ^ 2) ≤
      2 * h ^ 2 * ((2 * h ^ 2)⁻¹ * ‖x 1 - x 0‖ ^ 2 + f (x 1) -
        sInf (Set.range f)) := by
    rw [← henergy_one]
    exact hacc_tsum
  have hinc_norm_zero : Filter.Tendsto
      (fun n => ‖x (n + 2) - x (n + 1)‖) Filter.atTop (nhds 0) :=
    hinc_sum.tendsto_atTop_zero
  have hinc_vec_zero : Filter.Tendsto
      (fun n => x (n + 2) - x (n + 1)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hinc_norm_zero
  have hsuccessive_norm_zero : Filter.Tendsto
      (fun n => ‖x (n + 1) - x n‖) Filter.atTop (nhds 0) :=
    hsuccessive.tendsto_atTop_zero
  have hsuccessive_vec_zero : Filter.Tendsto
      (fun n => x (n + 1) - x n) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hsuccessive_norm_zero
  have hvel1_zero : Filter.Tendsto (fun n => vel (n + 1))
      Filter.atTop (nhds 0) := by
    simpa [vel, Nat.add_assoc] using (hsuccessive_vec_zero.const_smul h⁻¹)
  have hvel2_zero : Filter.Tendsto (fun n => vel (n + 2))
      Filter.atTop (nhds 0) := by
    simpa [vel, Nat.add_assoc] using (hinc_vec_zero.const_smul h⁻¹)
  choose pseq hpseq hrecseq using fun n => hdiscrete (n + 1) (by omega)
  have hpseq' (n : ℕ) : pseq n ∈ subdifferential φ (vel (n + 2)) := by
    simpa [Nat.add_assoc] using hpseq n
  have hrecseq' (n : ℕ) :
      h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) + pseq n +
        grad (x (n + 1)) = 0 := by
    simpa [Nat.add_assoc] using hrecseq n
  have hinert_zero : Filter.Tendsto
      (fun n => h⁻¹ • (vel (n + 2) - vel (n + 1))) Filter.atTop (nhds 0) := by
    simpa using (hvel2_zero.sub hvel1_zero).const_smul h⁻¹
  have hdamp_zero : Filter.Tendsto (fun n => γ • vel (n + 2))
      Filter.atTop (nhds 0) := by
    simpa using hvel2_zero.const_smul γ
  have hxlim1 : Filter.Tendsto (fun n => x (n + 1)) Filter.atTop (nhds xlim) := by
    simpa using hxlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hdist_zero : Filter.Tendsto (fun n => ‖x (n + 1) - xlim‖)
      Filter.atTop (nhds 0) := by
    have hxsub : Filter.Tendsto (fun n => x (n + 1) - xlim)
        Filter.atTop (nhds (xlim - xlim)) :=
      hxlim1.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => xlim)
        Filter.atTop (nhds xlim))
    simpa using hxsub.norm
  have hLdist_zero : Filter.Tendsto (fun n => L * ‖x (n + 1) - xlim‖)
      Filter.atTop (nhds 0) := by
    simpa using hdist_zero.const_mul L
  have hgrad_diff_norm_zero : Filter.Tendsto
      (fun n => ‖grad (x (n + 1)) - grad xlim‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => norm_nonneg _)
    · intro n
      exact hL (x (n + 1)) xlim
    · exact hLdist_zero
  have hgrad_diff_zero : Filter.Tendsto
      (fun n => grad (x (n + 1)) - grad xlim) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_diff_norm_zero
  have hgrad_zero : Filter.Tendsto (fun n => grad (x (n + 1)))
      Filter.atTop (nhds (grad xlim)) := by
    have hgrad_const : Filter.Tendsto (fun _ : ℕ => grad xlim)
        Filter.atTop (nhds (grad xlim)) := tendsto_const_nhds
    have hsum : Filter.Tendsto
        (fun n => (grad (x (n + 1)) - grad xlim) + grad xlim)
        Filter.atTop (nhds (0 + grad xlim)) :=
      hgrad_diff_zero.add hgrad_const
    simpa using hsum
  have hpseq_zero : Filter.Tendsto pseq Filter.atTop (nhds (-grad xlim)) := by
    have hformula (n : ℕ) : pseq n = -(
        h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
          grad (x (n + 1))) := by
      apply eq_neg_of_add_eq_zero_right
      calc
        (h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
            grad (x (n + 1))) + pseq n =
            h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) + pseq n +
              grad (x (n + 1)) := by abel
        _ = 0 := hrecseq' n
    have hneg : Filter.Tendsto (fun n =>
        -(h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
          grad (x (n + 1))))
        Filter.atTop (nhds (-grad xlim)) := by
      simpa using ((hinert_zero.add hdamp_zero).add hgrad_zero).neg
    convert hneg using 1
    ext n
    exact hformula n
  have hclosed := convexSubdifferential_closed_graph φ hproper
    hφcont.lowerSemicontinuous hφconv
  have hpairs : ∀ n : ℕ, (vel (n + 2), pseq n) ∈
      {xp : H × H | xp.2 ∈ subdifferential φ xp.1} := fun n => hpseq' n
  have hpairs_zero : Filter.Tendsto (fun n => (vel (n + 2), pseq n))
      Filter.atTop (nhds (0, -grad xlim)) := hvel2_zero.prodMk_nhds hpseq_zero
  have hstationary : -grad xlim ∈ subdifferential φ 0 := by
    exact hclosed.mem_of_tendsto hpairs_zero (Filter.Eventually.of_forall hpairs)
  refine ⟨xlim, hxlim, hinc_sum, hinc_tsum_bound, hacc_tsum_bound, -grad xlim, ?_, ?_⟩
  · rw [hDF.subd_eq]
    exact hstationary
  · abel
end Attouch2019
