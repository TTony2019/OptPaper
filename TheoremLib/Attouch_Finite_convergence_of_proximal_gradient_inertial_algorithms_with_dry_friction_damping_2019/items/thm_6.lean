import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.def_1
import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.algo_4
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

private theorem nf_quadratic_nonneg {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (a / 2) * u ^ 2 - b * u * v + (a / 2) * v ^ 2 := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsquare : 0 ≤ (a / 2) * (u - v) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  nlinarith

private theorem finite_sum_energy_descent_nf {E d : ℕ → ℝ} {r : ℝ} (_hr : 0 < r)
    (hE : ∀ k, 1 ≤ k → E (k + 1) - E k + r * d k ≤ 0)
    (hEnonneg : ∀ k, 0 ≤ E k) :
    ∀ N, r * ∑ k ∈ Finset.range N, d (k + 1) ≤ E 1 := by
  intro N
  have htel : ∀ N, r * ∑ k ∈ Finset.range N, d (k + 1) ≤ E 1 - E (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hstep := hE (N + 1) (by omega)
        linarith
  have hnonneg := hEnonneg (N + 1)
  linarith [htel N]

set_option maxHeartbeats 1500000
/-- Theorem 4.1: the Nesterov-forward IPGDF scheme has finite length and converges. -/
theorem ipgdf_nf_converges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f φ : H → ℝ) (subd : H → Set H) (prox : ℝ → H → H) (grad : H → H)
    (L h γ r : ℝ) (_hgrad : HasGradient f grad) (_hL : HasLipschitzGradient grad L)
    (_hinf : ∃ m, ∀ z, m ≤ f z) (hDF : HasDryFriction φ subd r)
    (hh : 0 < h) (hgamma : 0 < γ) (_hLpos : 0 < L)
    (_hconv : ConvexOn ℝ Set.univ φ) (_hcont : Continuous φ) (hphi0 : φ 0 = 0)
    (_hproper : ∃ z, φ z = φ z) (_hlsc : LowerSemicontinuous φ)
    (_hstep : h < 2 * γ / (3 * L))
    (x : ℕ → H) (halgo : IsIPGDFNF φ f prox grad h γ x) :
    ∃ xlim, Filter.Tendsto x Filter.atTop (nhds xlim) ∧ Summable (fun k => ‖x (k + 2) - x (k + 1)‖) ∧
      tsum (fun k => ‖x (k + 2) - x (k + 1)‖) ≤
        r⁻¹ * ((1 / (2 * h ^ 2)) * (1 + h * γ - L * h ^ 2 / 2) * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f)) ∧
      (∃ p ∈ subd 0, p + grad xlim = 0) := by
  have hr := hDF.radius_pos
  rcases halgo with ⟨hprox, hlam, hupdate⟩
  have hden : 0 < 1 + h * γ := by positivity
  have hcoercive (v : H) : r * ‖v‖ ≤ φ v :=
    dry_friction_linear_lower_bound_local φ subd hphi0 hDF v
  let α : ℝ := (1 + h * γ)⁻¹
  let A : ℝ := 1 + h * γ - L * h ^ 2 / 2
  have hα : 0 < α := inv_pos.mpr hden
  have hαle : α ≤ 1 := by
    apply inv_le_one_of_one_le₀
    dsimp [α] at hα ⊢
    linarith [mul_pos hh hgamma]
  have hstep' : h * (3 * L) < 2 * γ :=
    (lt_div_iff₀ (by positivity : 0 < 3 * L)).mp _hstep
  have hcoef : 1 + L * h ^ 2 * α ≤ A := by
    have hb := mul_le_mul_of_nonneg_left hαle (by positivity : 0 ≤ L * h ^ 2)
    have hs := mul_lt_mul_of_pos_right hstep' hh
    dsimp [A]
    nlinarith
  have hA : 0 ≤ A := by
    linarith [show 0 ≤ L * h ^ 2 * α by positivity]
  have hbot (z : H) : sInf (Set.range f) ≤ f z := by
    rcases _hinf with ⟨m, hm⟩
    exact csInf_le ⟨m, by rintro _ ⟨w, rfl⟩; exact hm w⟩ ⟨z, rfl⟩
  let vel : ℕ → H := fun k => h⁻¹ • (x k - x (k - 1))
  let y : ℕ → H := fun k => x k + α • (x k - x (k - 1))
  have hvel (k : ℕ) : h • vel k = x k - x (k - 1) := by
    simp [vel, smul_smul, hh.ne']
  have hdiscrete (k : ℕ) (hk : 1 ≤ k) : ∃ p : H,
      p ∈ subdifferential φ (vel (k + 1)) ∧
      h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (y k) = 0 := by
    let lam : ℝ := h / (1 + h * γ)
    let q : H := α • vel k - lam • grad (y k)
    have hq : (1 / h) • (y k - x k) - lam • grad (y k) = q := by
      simp [q, y, vel, smul_smul, mul_comm]
    have happly : x (k + 1) = x k + h • prox lam q := by
      have hrec : x (k + 1) =
          x k + h • prox lam ((1 / h) • (y k - x k) - lam • grad (y k)) := by
        simpa only [y, α, lam, one_div] using (hupdate k hk).2
      simpa only [hq] using hrec
    have hpvel : prox lam q = vel (k + 1) := by
      change prox lam q = h⁻¹ • (x (k + 1) - x k)
      rw [happly]
      simp [smul_smul, hh.ne']
    have hopt : IsProximalPoint φ lam q (prox lam q) := hprox lam q hlam
    obtain ⟨p, hp, heq⟩ := (proximal_optimality_iff φ _hconv hlam _ _).mp hopt
    rw [hpvel] at hp heq
    refine ⟨p, hp, ?_⟩
    have heqzero : q - vel (k + 1) - lam • p = 0 := by
      rw [heq]
      abel
    have hformula :
        h⁻¹ • (vel (k + 1) - vel k) + γ • vel (k + 1) + p + grad (y k) =
          -((1 + h * γ) / h) • (q - vel (k + 1) - lam • p) := by
      have hc : (1 + h * γ) / h = h⁻¹ + γ := by
        field_simp [hh.ne'] <;> ring
      have hca : (-((1 + h * γ) / h)) * α = -h⁻¹ := by
        dsimp [α]
        field_simp [hh.ne', hden.ne']
      have hcl : (-((1 + h * γ) / h)) * lam = -1 := by
        dsimp [lam]
        field_simp [hh.ne', hden.ne']
      dsimp [q]
      simp only [smul_sub, smul_smul]
      rw [hca, hcl, hc]
      simp only [neg_smul, one_smul, add_smul]
      abel
    rw [hformula, heqzero, smul_zero]
  let energy : ℕ → ℝ := fun k =>
    (A / 2) * ‖vel k‖ ^ 2 + f (x k) - sInf (Set.range f)
  have hEnonneg (k : ℕ) : 0 ≤ energy k := by
    dsimp [energy]
    linarith [mul_nonneg (by positivity : 0 ≤ A / 2) (sq_nonneg ‖vel k‖), hbot (x k)]
  have henergy_one : energy 1 =
      (1 / (2 * h ^ 2)) * A * ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f) := by
    dsimp [energy, vel]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    field_simp [hh.ne']
  have hdrop (k : ℕ) (hk : 1 ≤ k) :
      energy (k + 1) - energy k + r * ‖x (k + 1) - x k‖ ≤ 0 := by
    obtain ⟨p, hp, hp_eq⟩ := hdiscrete k hk
    let u := vel (k + 1)
    let v := vel k
    let d := x (k + 1) - x k
    have hd : h • u = d := hvel (k + 1)
    have hd_norm : ‖d‖ = h * ‖u‖ := by
      rw [← hd, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have hy_norm : ‖x k - y k‖ = α * h * ‖v‖ := by
      have hy : y k - x k = α • (h • v) := by simp [y, v, hvel]
      rw [norm_sub_rev, hy, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hh, mul_assoc]
    have hpair := congrArg (fun z : H => inner ℝ z (h • u)) hp_eq
    change inner ℝ (h⁻¹ • (u - v) + γ • u + p + grad (y k)) (h • u) =
      inner ℝ (0 : H) (h • u) at hpair
    simp only [inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_smul_left, inner_smul_right, inner_zero_left, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hh.ne', one_mul, mul_zero] at hpair
    have hfriction : r * ‖d‖ ≤ h * inner ℝ p u := by
      rw [hd_norm, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        ((hcoercive u).trans (inner_subgradient_ge_value φ hphi0 hp)) hh.le
    have hcross : inner ℝ v u ≤ ‖v‖ * ‖u‖ := real_inner_le_norm _ _
    have herror : inner ℝ (grad (x k) - grad (y k)) d ≤
        (L * h ^ 2 * α) * ‖v‖ * ‖u‖ := by
      calc
        _ ≤ ‖grad (x k) - grad (y k)‖ * ‖d‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖x k - y k‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (_hL (x k) (y k)) (norm_nonneg _)
        _ = _ := by rw [hd_norm, hy_norm]; ring
    have herror' : inner ℝ (grad (x k)) d - h * inner ℝ (grad (y k)) u ≤
        (L * h ^ 2 * α) * ‖v‖ * ‖u‖ := by
      have hgrad_pair : h * inner ℝ (grad (y k)) u = inner ℝ (grad (y k)) d := by
        simpa only [inner_smul_right] using congrArg (inner ℝ (grad (y k))) hd
      rw [hgrad_pair, ← inner_sub_left]
      exact herror
    have hdesc := descent_inequality f grad L _hgrad _hL (x k) (x (k + 1))
    change f (x (k + 1)) ≤ f (x k) + inner ℝ (grad (x k)) d + L / 2 * ‖d‖ ^ 2 at hdesc
    rw [hd_norm] at hdesc
    have hquad := nf_quadratic_nonneg hA (by positivity : 0 ≤ 1 + L * h ^ 2 * α)
      hcoef (norm_nonneg v) (norm_nonneg u)
    change A / 2 * ‖u‖ ^ 2 + f (x (k + 1)) - sInf (Set.range f) -
      (A / 2 * ‖v‖ ^ 2 + f (x k) - sInf (Set.range f)) + r * ‖d‖ ≤ 0
    dsimp [A] at hquad ⊢
    linarith only [hpair, hfriction, hcross, herror', hdesc, hquad]
  have hfinite := finite_sum_energy_descent_nf
    (E := energy) (d := fun k => ‖x (k + 1) - x k‖) hr hdrop hEnonneg
  have hprefix (N : ℕ) :
      ∑ i ∈ Finset.range N, ‖x (i + 2) - x (i + 1)‖ ≤ energy 1 / r := by
    apply (le_div_iff₀ hr).2
    simpa only [mul_comm, Nat.add_assoc] using hfinite N
  have hinc_sum : Summable (fun i => ‖x (i + 2) - x (i + 1)‖) :=
    summable_of_sum_range_le (fun i => norm_nonneg _) hprefix
  have hinc_tsum : (∑' i, ‖x (i + 2) - x (i + 1)‖) ≤ energy 1 / r :=
    Real.tsum_le_of_sum_range_le (fun i => norm_nonneg _) hprefix
  have hsuccessive : Summable (fun i => ‖x (i + 1) - x i‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa [Nat.add_assoc] using hinc_sum
  rcases tendsto_of_summable_successive_norm_local x hsuccessive with ⟨xlim, hxlim⟩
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
        grad (y (n + 1)) = 0 := by
    simpa [Nat.add_assoc] using hrecseq n
  have hinert_zero : Filter.Tendsto
      (fun n => h⁻¹ • (vel (n + 2) - vel (n + 1))) Filter.atTop (nhds 0) := by
    simpa using (hvel2_zero.sub hvel1_zero).const_smul h⁻¹
  have hdamp_zero : Filter.Tendsto (fun n => γ • vel (n + 2))
      Filter.atTop (nhds 0) := by
    simpa using hvel2_zero.const_smul γ
  have hxlim1 : Filter.Tendsto (fun n => x (n + 1)) Filter.atTop (nhds xlim) := by
    simpa using hxlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hylim : Filter.Tendsto (fun n => y (n + 1)) Filter.atTop (nhds xlim) := by
    simpa [y] using hxlim1.add (hsuccessive_vec_zero.const_smul α)
  have hdist_zero : Filter.Tendsto (fun n => ‖y (n + 1) - xlim‖)
      Filter.atTop (nhds 0) := by
    have hxsub : Filter.Tendsto (fun n => y (n + 1) - xlim)
        Filter.atTop (nhds (xlim - xlim)) :=
      hylim.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => xlim)
        Filter.atTop (nhds xlim))
    simpa using hxsub.norm
  have hLdist_zero : Filter.Tendsto (fun n => L * ‖y (n + 1) - xlim‖)
      Filter.atTop (nhds 0) := by
    simpa using hdist_zero.const_mul L
  have hgrad_diff_norm_zero : Filter.Tendsto
      (fun n => ‖grad (y (n + 1)) - grad xlim‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun n => norm_nonneg _)
    · intro n
      exact _hL (y (n + 1)) xlim
    · exact hLdist_zero
  have hgrad_diff_zero : Filter.Tendsto
      (fun n => grad (y (n + 1)) - grad xlim) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_diff_norm_zero
  have hgrad_zero : Filter.Tendsto (fun n => grad (y (n + 1)))
      Filter.atTop (nhds (grad xlim)) := by
    have hgrad_const : Filter.Tendsto (fun _ : ℕ => grad xlim)
        Filter.atTop (nhds (grad xlim)) := tendsto_const_nhds
    have hsum : Filter.Tendsto
        (fun n => (grad (y (n + 1)) - grad xlim) + grad xlim)
        Filter.atTop (nhds (0 + grad xlim)) :=
      hgrad_diff_zero.add hgrad_const
    simpa using hsum
  have hpseq_zero : Filter.Tendsto pseq Filter.atTop (nhds (-grad xlim)) := by
    have hformula (n : ℕ) : pseq n = -(
        h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
          grad (y (n + 1))) := by
      apply eq_neg_of_add_eq_zero_right
      calc
        (h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
            grad (y (n + 1))) + pseq n =
            h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) + pseq n +
              grad (y (n + 1)) := by abel
        _ = 0 := hrecseq' n
    have hneg : Filter.Tendsto (fun n =>
        -(h⁻¹ • (vel (n + 2) - vel (n + 1)) + γ • vel (n + 2) +
          grad (y (n + 1))))
        Filter.atTop (nhds (-grad xlim)) := by
      simpa using ((hinert_zero.add hdamp_zero).add hgrad_zero).neg
    convert hneg using 1
    ext n
    exact hformula n
  have hclosed := convexSubdifferential_closed_graph φ _hproper
    _hlsc _hconv
  have hpairs : ∀ n : ℕ, (vel (n + 2), pseq n) ∈
      {xp : H × H | xp.2 ∈ subdifferential φ xp.1} := fun n => hpseq' n
  have hpairs_zero : Filter.Tendsto (fun n => (vel (n + 2), pseq n))
      Filter.atTop (nhds (0, -grad xlim)) := hvel2_zero.prodMk_nhds hpseq_zero
  have hstationary : -grad xlim ∈ subdifferential φ 0 := by
    exact hclosed.mem_of_tendsto hpairs_zero (Filter.Eventually.of_forall hpairs)
  refine ⟨xlim, hxlim, hinc_sum, ?_, -grad xlim, ?_, by simp⟩
  · rw [henergy_one, div_eq_mul_inv, mul_comm] at hinc_tsum
    exact hinc_tsum
  · rw [hDF.subd_eq]
    exact hstationary
end Attouch2019
