import Foundation.SetValued.Resolvent
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1

open scoped Pointwise
/-! Lemma A.4, comparison of two scaled Yosida residuals. -/

private theorem resolvent_nonexpansive_member {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    {rho : ℝ} (hrho : 0 < rho) {u v p q : H}
    (hp : p ∈ ((rho) • A).resolvent u) (hq : q ∈ ((rho) • A).resolvent v) :
    ‖p - q‖ ≤ ‖u - v‖ := by
  rw [SetValuedOperator.mem_resolvent_smul_iff] at hp hq
  dsimp [SetValuedOperator.identityAddScaled] at hp hq
  rcases hp with ⟨a, ha, hu⟩
  rcases hq with ⟨b, hb, hv⟩
  have huv : u - v = (p - q) + rho • (a - b) := by
    calc
      u - v = (p + rho • a) - (q + rho • b) := by rw [hu, hv]
      _ = (p - q) + rho • (a - b) := by rw [smul_sub]; abel
  have hmono : 0 ≤ inner ℝ (a - b) (p - q) := hA.1 a ha b hb
  have hfirm : ‖p - q‖ ^ 2 ≤ inner ℝ (p - q) (u - v) := by
    rw [huv, inner_add_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq]
    have hcomm : inner ℝ (p - q) (a - b) = inner ℝ (a - b) (p - q) :=
      real_inner_comm _ _
    rw [hcomm]
    nlinarith [mul_nonneg hrho.le hmono]
  have hcs : inner ℝ (p - q) (u - v) ≤ ‖p - q‖ * ‖u - v‖ :=
    real_inner_le_norm _ _
  have hs : ‖p - q‖ ^ 2 ≤ ‖p - q‖ * ‖u - v‖ := hfirm.trans hcs
  by_cases hzero : ‖p - q‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · have hpos : 0 < ‖p - q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith

private theorem resolvent_identity_member {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) {gamma delta : ℝ}
    (hgamma : 0 < gamma) {x p : H} (hp : p ∈ ((gamma) • A).resolvent x) :
    p ∈ ((delta : ℝ) • A).resolvent ((delta / gamma) • x + (1 - delta / gamma) • p) := by
  rw [SetValuedOperator.mem_resolvent_smul_iff] at hp ⊢
  dsimp [SetValuedOperator.identityAddScaled] at hp ⊢
  rcases hp with ⟨a, ha, hx⟩
  refine ⟨a, ha, ?_⟩
  have hmul : (delta / gamma) * gamma = delta := by field_simp
  have hcoeff : delta / gamma + (1 - delta / gamma) = 1 := by ring
  rw [← hx, smul_add, smul_smul, hmul]
  module

theorem scaled_yosida_residual_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (Y : ℝ → H → H) (gamma delta : ℝ) (x y z : H)
    (hz : z ∈ zeroSet A) (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    (∀ (rho : ℝ) (hrho : 0 < rho) (u : H),
      Y rho u ∈ paperYosidaApproximation A rho hrho u) →
    ‖gamma • Y gamma x - delta • Y delta y‖ ≤ 2 * ‖x-y‖ + 2 * ‖x-z‖ * |gamma-delta| / gamma := by
  intro hY
  rcases hY gamma hgamma x with ⟨pg, hpg, hxg⟩
  rcases hY delta hdelta y with ⟨pd, hpd, hyd⟩
  have hpid : pg ∈ ((delta : ℝ) • A).resolvent
      ((delta / gamma) • x + (1 - delta / gamma) • pg) :=
    resolvent_identity_member A hgamma hpg
  have hpd_bound : ‖pg - pd‖ ≤ ‖x - y‖ + |1 - delta / gamma| * ‖pg - x‖ := by
    calc
      ‖pg - pd‖ ≤ ‖((delta / gamma) • x + (1 - delta / gamma) • pg) - y‖ :=
        resolvent_nonexpansive_member A hA hdelta hpid hpd
      _ = ‖(x - y) + (1 - delta / gamma) • (pg - x)‖ := by
        congr 1
        module
      _ ≤ ‖x - y‖ + ‖(1 - delta / gamma) • (pg - x)‖ := norm_add_le _ _
      _ = ‖x - y‖ + |1 - delta / gamma| * ‖pg - x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
  have hzres : z ∈ ((gamma) • A).resolvent z := by
    rw [SetValuedOperator.mem_resolvent_smul_iff]
    dsimp [SetValuedOperator.identityAddScaled]
    exact ⟨0, hz, by simp⟩
  have hpgz : ‖pg - z‖ ≤ ‖x - z‖ :=
    resolvent_nonexpansive_member A hA hgamma hpg hzres
  have hresidual : ‖pg - x‖ ≤ 2 * ‖x - z‖ := by
    calc
      ‖pg - x‖ = ‖(pg - z) + (z - x)‖ := by
        congr 1
        abel
      _ ≤ ‖pg - z‖ + ‖z - x‖ := norm_add_le _ _
      _ = ‖pg - z‖ + ‖x - z‖ := by rw [norm_sub_rev z x]
      _ ≤ ‖x - z‖ + ‖x - z‖ := add_le_add hpgz le_rfl
      _ = 2 * ‖x - z‖ := by ring
  have hmain : ‖gamma • Y gamma x - delta • Y delta y‖ ≤
      2 * ‖x - y‖ + 2 * ‖x - z‖ * |1 - delta / gamma| := by
    rw [← hxg, ← hyd]
    calc
      ‖(x - pg) - (y - pd)‖ = ‖(x - y) - (pg - pd)‖ := by
        congr 1
        abel
      _ ≤ ‖x - y‖ + ‖pg - pd‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + (‖x - y‖ + |1 - delta / gamma| * ‖pg - x‖) :=
        by gcongr
      _ ≤ ‖x - y‖ + (‖x - y‖ + |1 - delta / gamma| * (2 * ‖x - z‖)) := by
        gcongr
      _ = 2 * ‖x - y‖ + 2 * ‖x - z‖ * |1 - delta / gamma| := by ring
  have hfrac : 1 - delta / gamma = (gamma - delta) / gamma := by
    field_simp [hgamma.ne']
  have hcoeff : |1 - delta / gamma| = |gamma - delta| / gamma := by
    rw [hfrac, abs_div, abs_of_pos hgamma]
  calc
    ‖gamma • Y gamma x - delta • Y delta y‖ ≤
        2 * ‖x - y‖ + 2 * ‖x - z‖ * |1 - delta / gamma| := hmain
    _ = 2 * ‖x - y‖ + 2 * ‖x - z‖ * |gamma - delta| / gamma := by
      rw [hcoeff]
      ring
