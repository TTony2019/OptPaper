import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_4
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_5
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_7
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.lem_10
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_lem_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_thm_2
/-! Theorem 3.6: weak convergence of RIPA. -/

/-- The finite weighted telescope used in the proof of Theorem 3.6.

The signed difference of the increment energies is retained as a boundary
term.  This is the discrete counterpart of the summation leading to (51) in
the paper. -/
private theorem ripa_tail_telescope (h g : ℕ → ℝ)
    (alpha epsilon beta : ℝ) (K n : ℕ) (hKone : 1 ≤ K)
    (hrec : ∀ k, K ≤ k →
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
          epsilon * g k + beta * (k : ℝ) * (g (k + 1) - g k) ≤ 0)
    (hKn : K ≤ n) :
    (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n +
        beta * (n : ℝ) ^ 2 * g (n + 1) +
        (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k +
        beta * ∑ k ∈ Finset.Icc K n, g k ≤
      ((K - 1 : ℕ) : ℝ) * (h K - h (K - 1)) + (alpha - 1) * h (K - 1) +
        beta * ((K - 1 : ℕ) : ℝ) ^ 2 * g K := by
  induction n, hKn using Nat.le_induction with
  | base =>
      have hstep := hrec K le_rfl
      have hKpos : 0 < (K : ℝ) := by exact_mod_cast hKone
      have hmul := mul_le_mul_of_nonneg_left hstep hKpos.le
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      field_simp [hKne] at hmul
      rw [Nat.cast_sub hKone]
      norm_num at ⊢
      ring_nf at hmul ⊢
      linarith
  | succ n hn ih =>
      have hstep := hrec (n + 1) (by omega)
      have hnpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep hnpos.le
      have hnne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hnpos
      rw [Finset.sum_Icc_succ_top (by omega),
        Finset.sum_Icc_succ_top (by omega)]
      field_simp [hnne] at hmul
      simp only [Nat.add_sub_cancel] at hmul
      push_cast at hmul ⊢
      rw [Nat.cast_sub hKone] at ih ⊢
      norm_num at ih ⊢
      ring_nf at ih hmul ⊢
      linarith

/-- A linear-drift estimate controls a nonnegative anchor energy, including
the finitely many indices preceding the tail where the estimate starts. -/
private theorem ripa_anchor_bounded_of_linear_drift (h : ℕ → ℝ)
    (alpha C : ℝ) (K : ℕ) (hK : alpha ≤ (K : ℝ)) (halpha : 1 < alpha)
    (_hnonneg : ∀ n, 0 ≤ h n)
    (hlin : ∀ n, K ≤ n →
      (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n ≤ C) :
    ∃ B, ∀ n, h n ≤ B := by
  let Btail : ℝ := max (h K) (max 0 (C / (alpha - 1)))
  let Bprefix : ℝ := ∑ j ∈ Finset.range K, |h j|
  have ha : 0 < alpha - 1 := by linarith
  have hBtailK : h K ≤ Btail := le_max_left _ _
  have hCBtail : C ≤ (alpha - 1) * Btail := by
    have hdiv : C / (alpha - 1) ≤ Btail := le_trans (le_max_right _ _) (le_max_right _ _)
    simpa [mul_comm] using (div_le_iff₀ ha).mp hdiv
  have htail : ∀ n, K ≤ n → h n ≤ Btail := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hBtailK
    | succ n hn ih =>
        have hnpos : 0 < (n : ℝ) := by
          have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have : 1 < (n : ℝ) := lt_of_lt_of_le halpha (hK.trans hKn)
          linarith
        have hstep := hlin n hn
        have hcoef : 0 ≤ 1 - (alpha - 1) / (n : ℝ) := by
          apply sub_nonneg.mpr
          rw [div_le_one₀ hnpos]
          have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [hK.trans hKn]
        have hrec : h (n + 1) ≤
            (1 - (alpha - 1) / (n : ℝ)) * h n + C / (n : ℝ) := by
          field_simp [hnpos.ne']
          nlinarith
        calc
          h (n + 1) ≤ (1 - (alpha - 1) / (n : ℝ)) * h n + C / (n : ℝ) := hrec
          _ ≤ (1 - (alpha - 1) / (n : ℝ)) * Btail + C / (n : ℝ) := by
            gcongr
          _ ≤ Btail := by
            field_simp [hnpos.ne']
            nlinarith
  refine ⟨max Bprefix Btail, ?_⟩
  intro n
  by_cases hn : K ≤ n
  · exact (htail n hn).trans (le_max_right _ _)
  · have hnK : n < K := Nat.lt_of_not_ge hn
    have hmem : n ∈ Finset.range K := Finset.mem_range.mpr hnK
    have hterm : |h n| ≤ Bprefix := by
      dsimp [Bprefix]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (h j)) hmem
    exact (le_trans (le_abs_self (h n)) hterm).trans (le_max_left _ _)

/-- A deliberately coarse scalar consequence of a positive quadratic bound.

Keeping this estimate separate prevents the nonlinear arithmetic used for the
RIPA boundary term from seeing the surrounding Hilbert-space expressions. -/
private theorem ripa_quadratic_upper_bound {beta R C q : ℝ}
    (hbeta : 0 < beta) (hR : 0 ≤ R) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hineq : beta * q ^ 2 - R * q ≤ C) :
    q ≤ (R + C + 1) / beta + C + 1 := by
  let D : ℝ := (R + C + 1) / beta + C + 1
  have hCp : 0 < C + 1 := by linarith
  have hDge : C + 1 ≤ D := by
    dsimp [D]
    have : 0 ≤ (R + C + 1) / beta := div_nonneg (by linarith) hbeta.le
    linarith
  have hDbeta : R + C + 1 < beta * D := by
    dsimp [D]
    field_simp [hbeta.ne']
    nlinarith [mul_pos hbeta hCp]
  have hDpos : 0 < D := lt_of_lt_of_le hCp hDge
  have hgap : 0 < beta * D - R := by linarith
  have hquad : C < beta * D ^ 2 - R * D := by
    have hprod : 0 < D * (beta * D - R) := mul_pos hDpos hgap
    calc
      C < D * (beta * D - R) := by
        have hfactor : C + 1 ≤ beta * D - R := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hfactor hDpos.le]
      _ = beta * D ^ 2 - R * D := by ring
  by_contra hnot
  have hDq : D < q := lt_of_not_ge hnot
  have hleft : 0 < q - D := sub_pos.mpr hDq
  have hright : 0 < beta * (q + D) - R := by
    have : 0 < beta * (q - D) := mul_pos hbeta hleft
    linarith
  have hprod : 0 < (q - D) * (beta * (q + D) - R) := mul_pos hleft hright
  have hstrict : beta * D ^ 2 - R * D < beta * q ^ 2 - R * q := by
    nlinarith [hprod]
  linarith

open Filter

/-- The anchor estimate applies at each step with momentum in `[0,1]`. -/
private theorem ripa_anchor_descent_at {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) {x prev y next z : H}
    {a s lam : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : 0 < s)
    (hrho : 0 < lam + s) (hz : z ∈ zeroSet A)
    (hy : y = x + a • (x - prev))
    (hx : next = y - s • A.yosidaRegularization hA (lam + s) hrho y) :
    (1 / 2 : ℝ) * ‖next - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x - z‖ ^ 2 -
      a * ((1 / 2 : ℝ) * ‖x - z‖ ^ 2 - (1 / 2 : ℝ) * ‖prev - z‖ ^ 2) +
      s * (lam + s / 2) * ‖A.yosidaRegularization hA (lam + s) hrho y‖ ^ 2 ≤
      ‖x - prev‖ ^ 2 := by
  let q := A.yosidaRegularization hA (lam + s) hrho y
  let d := x - prev
  let v := x - z
  have hgraph : q ∈ A (y - (lam + s) • q) :=
    (A.yosidaRegularization_properties hA (lam + s) hrho).2.2.1 y
  have hm := hA.1 q hgraph 0 hz
  rw [sub_zero, show y - (lam + s) • q - z = (y - z) - (lam + s) • q by abel,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hm
  have hnext : next - z = (y - z) - s • q := by
    rw [hx]
    change y - s • q - z = _
    abel
  have hprev : prev - z = v - d := by dsimp [v, d]; abel
  have hy' : y - z = v + a • d := by rw [hy]; dsimp [v, d]; abel
  have hnext_sq : ‖next - z‖ ^ 2 = ‖y - z‖ ^ 2 -
      2 * s * inner ℝ q (y - z) + s ^ 2 * ‖q‖ ^ 2 := by
    rw [hnext, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (y - z) q,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hy_sq : ‖y - z‖ ^ 2 = ‖v‖ ^ 2 + 2 * a * inner ℝ v d + a ^ 2 * ‖d‖ ^ 2 := by
    rw [hy', norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hprev_sq : ‖prev - z‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v d + ‖d‖ ^ 2 := by
    rw [hprev, norm_sub_sq_real]
  have hcoef : (1 / 2 : ℝ) * (a + a ^ 2) ≤ 1 := by
    nlinarith only [ha1, mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  change _ + s * (lam + s / 2) * ‖q‖ ^ 2 ≤ ‖d‖ ^ 2
  rw [hnext_sq, hy_sq, hprev_sq]
  change (1 / 2 : ℝ) * _ - (1 / 2 : ℝ) * ‖v‖ ^ 2 -
    a * ((1 / 2 : ℝ) * ‖v‖ ^ 2 - _) + _ ≤ _
  nlinarith only [mul_nonneg hs.le hm, mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖d‖)]

/-- Weighted descent on a tail implies convergence of anchor distances and a
weighted bound for the residual. -/
private theorem ripa_tail_residual_summable {H : Type*} [NormedAddCommGroup H]
    (x : ℕ → H) (z : H) (alpha : ℝ) (K : ℕ)
    (halpha : 1 < alpha) (omega error : ℕ → ℝ)
    (homega : ∀ k, 0 ≤ omega k) (herror : ∀ k, 0 ≤ error k)
    (herrors : Summable (fun k : ℕ => (k : ℝ) * error k))
    (hrec : ∀ k, K ≤ k →
      let h := fun j => (1 / 2 : ℝ) * ‖x j - z‖ ^ 2
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
        omega k ≤ error k) :
    (∃ l : ℝ, Tendsto (fun k => ‖x k - z‖) atTop (nhds l)) ∧
      Summable (fun k : ℕ => (k : ℝ) * omega k) := by
  let h (k : ℕ) := (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
  let delta (k : ℕ) := (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1))
  let theta (k : ℕ) := if K ≤ k then error k else max 0 (delta k + omega k)
  have hh (k : ℕ) : 0 ≤ h k := by dsimp [h]; positivity
  have htheta (k : ℕ) : 0 ≤ theta k := by
    dsimp [theta]
    split
    · exact herror k
    · exact le_max_left _ _
  have hsum : Summable (fun k : ℕ => (k : ℝ) * theta k) := by
    apply (summable_nat_add_iff K).mp
    exact ((summable_nat_add_iff K).mpr herrors).congr (fun k => by
      dsimp only [theta]
      rw [if_pos (by omega : K ≤ k + K)])
  have hstep (k : ℕ) (_ : 1 ≤ k) : delta k + omega k ≤ theta k := by
    dsimp only [theta]
    split
    · rename_i hk
      exact hrec k hk
    · exact le_max_right _ _
  obtain ⟨hpos, hs⟩ := discrete_weighted_descent h omega theta alpha halpha homega htheta
    ⟨0, hh⟩ hstep hsum
  refine ⟨?_, hs⟩
  let p (k : ℕ) := positivePart (h (k + 1) - h k)
  have hp : Summable p := by
    simpa [p] using (summable_nat_add_iff 1).mpr hpos
  let P (n : ℕ) := ∑ k ∈ Finset.range n, p k
  let H (n : ℕ) := h n - P n
  have hH : Antitone H := by
    apply antitone_nat_of_succ_le
    intro n
    have hdiff : h (n + 1) - h n ≤ p n := le_max_left _ _
    dsimp only [H, P]
    rw [Finset.sum_range_succ]
    linarith only [hdiff]
  have hHbdd : BddBelow (Set.range H) := by
    refine ⟨-(∑' k, p k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hP := hp.sum_le_tsum (Finset.range n) (fun k _ =>
      show 0 ≤ p k from le_max_right _ _)
    dsimp only [H, P]
    linarith only [hP, hh n]
  have hlim := (tendsto_atTop_ciInf hH hHbdd).add hp.hasSum.tendsto_sum_nat
  have hlim' : Tendsto h atTop (nhds ((⨅ i, H i) + ∑' k, p k)) :=
    hlim.congr (fun n => by dsimp [H, P]; ring)
  refine ⟨_, (hlim'.const_mul 2 |>.sqrt).congr (fun n => ?_)⟩
  dsimp [h]
  rw [show 2 * (1 / 2 * ‖x n - z‖ ^ 2) = ‖x n - z‖ ^ 2 by ring,
    Real.sqrt_sq (norm_nonneg _)]

/-- The norm of the displacement from a point to its resolvent is
nondecreasing in the positive resolvent parameter. -/
private theorem ripa_scaled_residual_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    {s rho : ℝ} (hs : 0 < s) (hsrho : s ≤ rho) (u v w : H)
    (hv : v ∈ A (u - s • v)) (hw : w ∈ A (u - rho • w)) :
    s * ‖v‖ ≤ rho * ‖w‖ := by
  have hrho : 0 < rho := hs.trans_le hsrho
  have hm := hA.1 v hv w hw
  rw [show (u - s • v) - (u - rho • w) = rho • w - s • v by abel,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w v] at hm
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm w v)
    (show 0 ≤ rho + s by positivity)
  by_contra! hlt
  have hnorm : ‖w‖ < ‖v‖ := by
    by_contra! hge
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hge hs.le))
      ((mul_le_mul_of_nonneg_right hsrho (norm_nonneg w)).trans_lt hlt)
  have hp := mul_pos (sub_pos.mpr hnorm) (sub_pos.mpr hlt)
  nlinarith only [hm, hc, hp]

/-- The two weighted series give summable variation of the squared residual.
Divergence of the harmonic series then forces its limit to vanish. -/
private theorem ripa_residual_tendsto_zero (a d : ℕ → ℝ)
    (ha : ∀ k, 0 ≤ a k)
    (hlip : ∀ k, |a (k + 1) - a k| ≤ d k)
    (has : Summable (fun k : ℕ => a k ^ 2 / ((k : ℝ) + 1)))
    (hds : Summable (fun k : ℕ => ((k : ℝ) + 1) * d k ^ 2)) :
    Tendsto a atTop (nhds 0) := by
  let w (k : ℕ) := (k : ℝ) + 1
  let b (k : ℕ) := a k ^ 2 / w k
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hbs : Summable b := has
  have hnext : Summable (fun k : ℕ => b (k + 1)) :=
    (summable_nat_add_iff 1).mpr hbs
  let e (k : ℕ) := w k * d k ^ 2 + b k + 2 * b (k + 1)
  have hes : Summable e := (hds.add hbs).add (hnext.mul_left 2)
  have hb (k : ℕ) : 0 ≤ b k := div_nonneg (sq_nonneg _) (hw k).le
  have hdist (k : ℕ) : dist (a k ^ 2) (a (k + 1) ^ 2) ≤ e k := by
    have hsum : 0 ≤ a (k + 1) + a k := add_nonneg (ha _) (ha _)
    have hnear : w (k + 1) ≤ 2 * w k := by dsimp [w]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hn : a (k + 1) ^ 2 / w k ≤ 2 * b (k + 1) := by
      apply (div_le_iff₀ (hw k)).mpr
      have hprod := mul_le_mul_of_nonneg_right hnear (hb (k + 1))
      have hid : w (k + 1) * b (k + 1) = a (k + 1) ^ 2 := by
        dsimp only [b]
        field_simp [(hw (k + 1)).ne']
      rw [hid] at hprod
      linarith only [hprod]
    have hcur : w k * b k = a k ^ 2 := by dsimp only [b]; field_simp [(hw k).ne']
    have hyoung : d k * (a (k + 1) + a k) ≤ e k := by
      apply (mul_le_mul_iff_right₀ (hw k)).mp
      have hn' := (div_le_iff₀ (hw k)).mp hn
      dsimp only [e]
      nlinarith only [hcur, hn', sq_nonneg (w k * d k - a k),
        sq_nonneg (w k * d k - a (k + 1))]
    rw [Real.dist_eq, show a k ^ 2 - a (k + 1) ^ 2 =
      -(a (k + 1) - a k) * (a (k + 1) + a k) by ring, abs_mul, abs_neg,
      abs_of_nonneg hsum]
    exact (mul_le_mul_of_nonneg_right (hlip k) hsum).trans hyoung
  have hdsq : Summable (fun k => dist (a k ^ 2) (a (k + 1) ^ 2)) :=
    hes.of_nonneg_of_le (fun _ => dist_nonneg) hdist
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdsq)
  have hl0 : 0 ≤ l := ge_of_tendsto hl (Eventually.of_forall fun k => sq_nonneg (a k))
  have hlz : l = 0 := by
    by_contra hne
    have hp : 0 < l / 2 := by positivity
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hl.eventually_const_lt (show l / 2 < l by linarith))
    have htail := (summable_nat_add_iff K).mpr hbs
    have hsmall : Summable (fun k : ℕ => (l / 2) * (w (k + K))⁻¹) := by
      refine htail.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hK (k + K) (by omega)).le (hw _).le
    have hdiv : Summable (fun k : ℕ => (l / 2) * (w k)⁻¹) :=
      (summable_nat_add_iff K).mp hsmall
    have hinv : Summable (fun k : ℕ => (w k)⁻¹) := by
      refine (hdiv.mul_left (l / 2)⁻¹).congr (fun k => ?_)
      rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]
    apply Real.not_summable_natCast_inv
    apply (summable_nat_add_iff 1).mp
    simpa [w] using hinv
  rw [hlz] at hl
  simpa only [Real.sqrt_zero, Real.sqrt_sq (ha _)] using hl.sqrt

/-- Once the weighted increments are summable, all weak cluster points solve
the inclusion and every solution has a limiting anchor distance. -/
private theorem ripa_weak_limits {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y : ℕ → H) (alpha epsilon s : ℝ) (z : H) (hz : z ∈ zeroSet A)
    (halpha : 2 < alpha) (hepsilon0 : 0 < epsilon)
    (K : ℕ) (hKtwo : 2 ≤ K) (hKalpha : alpha ≤ (K : ℝ))
    (hripa : RIPA A hA alpha x y (fun k => 1 - alpha / k)
      (fun k => (1 + epsilon) * s * k ^ 2 / alpha ^ 2) s)
    (hgs : Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2)) :
    ∃ u ∈ zeroSet A,
      Tendsto (fun k => toWeakSpace ℝ H (x k)) atTop (nhds (toWeakSpace ℝ H u)) ∧
      Tendsto (fun k => toWeakSpace ℝ H (y k)) atTop (nhds (toWeakSpace ℝ H u)) := by
  have hs := hripa.s_pos
  have halpha0 : 0 < alpha := by linarith
  let g (k : ℕ) := ‖x k - x (k - 1)‖ ^ 2
  have hg (k : ℕ) : 0 ≤ g k := sq_nonneg _
  let L (k : ℕ) := (1 + epsilon) * s * (k : ℝ) ^ 2 / alpha ^ 2
  let c : ℝ := (1 + epsilon) * s / alpha ^ 2
  have hL (k : ℕ) : L k = c * (k : ℝ) ^ 2 := by dsimp [L, c]; ring
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hL0 (k : ℕ) : 0 ≤ L k := by rw [hL]; positivity
  have hmu (k : ℕ) : 0 < L k + s := add_pos_of_nonneg_of_pos (hL0 k) hs
  let q (k : ℕ) := A.yosidaRegularization hA (L k + s) (hmu k) (y k)
  let omega (k : ℕ) := (s / 2) * (L k + s) * ‖q k‖ ^ 2
  have hmomentum_bounds (k : ℕ) (hk : K ≤ k) :
      0 ≤ 1 - alpha / (k : ℝ) ∧ 1 - alpha / (k : ℝ) ≤ 1 := by
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkalpha : alpha ≤ (k : ℝ) := hKalpha.trans (by exact_mod_cast hk)
    exact ⟨sub_nonneg.mpr ((div_le_one₀ hkpos).mpr hkalpha),
      sub_le_self _ (div_nonneg halpha0.le hkpos.le)⟩
  have hdecay (u : H) (hu : u ∈ zeroSet A) :=
    ripa_tail_residual_summable x u alpha K (by linarith) omega g
      (fun k => by dsimp only [omega]; positivity) hg hgs (by
        intro k hk
        have hk1 : 1 ≤ k := by omega
        rcases hmomentum_bounds k hk with ⟨ha0, ha1⟩
        have hd := ripa_anchor_descent_at A hA ha0 ha1 hs (hmu k) hu
          (hripa.momentum k hk1) (hripa.update k hk1)
        have hdrop : 0 ≤ (s / 2) * L k * ‖q k‖ ^ 2 := by positivity
        dsimp only [omega, g]
        change _ + s * (L k + s / 2) * ‖q k‖ ^ 2 ≤ ‖x k - x (k - 1)‖ ^ 2 at hd
        nlinarith only [hd, hdrop])
  have hqs : Summable (fun k : ℕ => (k : ℝ) * ((L k + s) * ‖q k‖ ^ 2)) := by
    refine ((hdecay z hz).2.mul_left (2 / s)).congr ?_
    intro k
    dsimp only [omega]
    field_simp [hs.ne']
  let r (u : H) := s • A.yosidaRegularization hA s hs u
  let a (k : ℕ) := ‖r (x k)‖
  obtain ⟨_, hlip, hgraph, _, _⟩ := A.yosidaRegularization_properties hA s hs
  have hrlip (u v : H) : ‖r u - r v‖ ≤ ‖u - v‖ := by
    dsimp only [r]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc
      _ ≤ s * ((1 / s) * ‖u - v‖) := mul_le_mul_of_nonneg_left (hlip v u) hs.le
      _ = _ := by field_simp [hs.ne']
  have hyx (k : ℕ) (hk : K ≤ k) : ‖y k - x k‖ ≤ ‖x k - x (k - 1)‖ := by
    have hk1 : 1 ≤ k := by omega
    rcases hmomentum_bounds k hk with ⟨ha0, ha1⟩
    rw [hripa.momentum k hk1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha0]
    simpa using mul_le_mul_of_nonneg_right ha1 (norm_nonneg (x k - x (k - 1)))
  have hres (k : ℕ) (hk : K ≤ k) :
      a k ≤ (L k + s) * ‖q k‖ + ‖x k - x (k - 1)‖ := by
    have hqgraph : q k ∈ A (y k - (L k + s) • q k) :=
      (A.yosidaRegularization_properties hA (L k + s) (hmu k)).2.2.1 (y k)
    have hru : ‖r (y k)‖ ≤ (L k + s) * ‖q k‖ := by
      dsimp only [r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      exact ripa_scaled_residual_le A hA hs (le_add_of_nonneg_left (hL0 k)) _ _ _
        (hgraph (y k)) hqgraph
    have htri : a k ≤ ‖r (x k) - r (y k)‖ + ‖r (y k)‖ := by
      dsimp only [a]
      simpa only [sub_add_cancel] using norm_add_le (r (x k) - r (y k)) (r (y k))
    have hlip' : ‖r (x k) - r (y k)‖ ≤ ‖y k - x k‖ := by
      rw [norm_sub_rev (y k) (x k)]
      exact hrlip _ _
    linarith only [htri, hlip', hru, hyx k hk]
  have has : Summable (fun k : ℕ => a k ^ 2 / ((k : ℝ) + 1)) := by
    let F (k : ℕ) := 2 * (c + s) * ((k : ℝ) * ((L k + s) * ‖q k‖ ^ 2)) +
      2 * ((k : ℝ) * g k)
    have hF : Summable F := (hqs.mul_left (2 * (c + s))).add (hgs.mul_left 2)
    have hbound (k : ℕ) (hk : K ≤ k) : a k ^ 2 / ((k : ℝ) + 1) ≤ F k := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      let w := (k : ℝ) + 1
      let t := (L k + s) * ‖q k‖
      let d := ‖x k - x (k - 1)‖
      have hw : 0 < w := by dsimp [w]; positivity
      have hsq : a k ^ 2 ≤ 2 * (t ^ 2 + d ^ 2) := by
        have hle : a k ^ 2 ≤ (t + d) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hres k hk) _
        nlinarith only [hle, sq_nonneg (t - d)]
      have hkw : 1 ≤ (k : ℝ) * w := by
        dsimp [w]
        nlinarith only [hk1, sq_nonneg (k : ℝ)]
      have hLw : L k + s ≤ (c + s) * ((k : ℝ) * w) := by
        rw [hL]
        have hc' := mul_le_mul_of_nonneg_left
          (show (k : ℝ) ^ 2 ≤ (k : ℝ) * w by
            dsimp [w]; nlinarith [Nat.cast_nonneg (α := ℝ) k]) hc
        nlinarith only [hc', mul_le_mul_of_nonneg_left hkw hs.le]
      have hq' := mul_le_mul_of_nonneg_right hLw
        (show 0 ≤ (L k + s) * ‖q k‖ ^ 2 by positivity)
      have hd' := mul_le_mul_of_nonneg_right hkw (sq_nonneg d)
      change a k ^ 2 / w ≤ F k
      apply (div_le_iff₀ hw).mpr
      dsimp only [F, g]
      dsimp only [t, d] at hsq
      dsimp only [d] at hd'
      nlinarith only [hsq, hq', hd']
    apply (summable_nat_add_iff K).mp
    exact ((summable_nat_add_iff K).mpr hF).of_nonneg_of_le (fun k => by positivity)
      (fun k => hbound (k + K) (by omega))
  have har : Tendsto a atTop (nhds 0) := by
    refine ripa_residual_tendsto_zero a (fun k => ‖x (k + 1) - x k‖)
      (fun _ => norm_nonneg _) ?_ has ?_
    · intro k
      exact (abs_norm_sub_norm_le _ _).trans (hrlip _ _)
    · simpa [g, Nat.cast_add, Nat.add_sub_cancel] using (summable_nat_add_iff 1).mpr hgs
  have hr0 : Tendsto (fun k => r (x k)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr har
  have hweak : Continuous (toWeakSpace ℝ H) := (toWeakSpaceCLM ℝ H).continuous
  have hcluster (u : H) (hu : IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
      (toWeakSpace ℝ H u)) : u ∈ zeroSet A := by
    obtain ⟨φ, hφ, hxu⟩ := hu
    have hres0 := hr0.comp hφ.tendsto_atTop
    have hq0 : Tendsto (fun k => A.yosidaRegularization hA s hs (x (φ k))) atTop (nhds 0) := by
      have h := tendsto_const_nhds (x := s⁻¹) |>.smul hres0
      simpa [Function.comp_def, r, smul_smul, inv_mul_cancel₀ hs.ne'] using h
    have hwr := (hweak.tendsto 0).comp hres0
    have hweakgraph : Tendsto (fun k => toWeakSpace ℝ H (x (φ k) - r (x (φ k)))) atTop
        (nhds (toWeakSpace ℝ H u)) := by
      simpa [Function.comp_def] using hxu.sub hwr
    exact maximalMonotoneGraphWeakStrongClosed A hA u 0
      (fun k => x (φ k) - r (x (φ k))) (fun k => A.yosidaRegularization hA s hs (x (φ k)))
      hweakgraph hq0 (fun k => hgraph (x (φ k)))
  obtain ⟨u, hu, hx⟩ := opialDiscretePaperFormulation (zeroSet A) x ⟨z, hz⟩
    (fun v hv => (hdecay v hv).1) hcluster
  refine ⟨u, hu, hx, ?_⟩
  have hg0 : Tendsto g atTop (nhds 0) := by
    apply Summable.tendsto_atTop_zero
    refine hgs.of_nonneg_of_le hg (fun k => ?_)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [g]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (hg k)
  have hd0 : Tendsto (fun k => ‖x k - x (k - 1)‖) atTop (nhds 0) := by
    simpa [g, Real.sqrt_sq (norm_nonneg _)] using hg0.sqrt
  have hdiff : Tendsto (fun k => y k - x k) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop K).mono fun k hk => hyx k hk) hd0
  simpa [Function.comp_def, ← map_add, sub_add_cancel] using ((hweak.tendsto 0).comp hdiff).add hx

theorem ripa_weak_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y : ℕ → H) (alpha epsilon s : ℝ)
    (hS : (zeroSet A).Nonempty) (halpha : 2 < alpha) (hepsilon : 2/(alpha-2) < epsilon)
    (hripa : RIPA A hA alpha x y (fun k => 1 - alpha / k)
      (fun k => (1 + epsilon) * s * k ^ 2 / alpha ^ 2) s) :
    (∃ C, ∀ k ≥ 1, ‖x (k+1)-x k‖ ≤ C/k) ∧ Summable (fun k : ℕ => (k:ℝ)*‖x k-x (k-1)‖^2) ∧
    (∃ z ∈ zeroSet A,
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H z)) ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop
        (nhds (toWeakSpace ℝ H z))) := by
  rcases hS with ⟨z, hz⟩
  have hs : 0 < s := hripa.s_pos
  have halpha0 : 0 < alpha := by linarith
  have halpha_sub : 0 < alpha - 2 := by linarith
  have hepsilon0 : 0 < epsilon := by
    exact lt_trans (div_pos (by norm_num) halpha_sub) hepsilon
  have hmargin : 0 < epsilon - 2 * ((1 + epsilon) / alpha) := by
    have hscaled : 2 < epsilon * (alpha - 2) :=
      (div_lt_iff₀ halpha_sub).mp hepsilon
    field_simp [halpha0.ne']
    nlinarith
  have hrec : ∀ k : ℕ, ∀ hk : 2 ≤ k, alpha ≤ (k : ℝ) →
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
        (1 - alpha / (k : ℝ)) *
          ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
        epsilon * ‖x k - x (k - 1)‖ ^ 2 +
          ((1 + epsilon) / alpha) * (k : ℝ) *
            (‖x (k + 1) - x k‖ ^ 2 - ‖x k - x (k - 1)‖ ^ 2) ≤ 0 := by
    intro k hk hkalpha
    simpa [discreteAnchor] using
      (parameterized_discrete_descent A hA x y alpha epsilon s z hz halpha hepsilon0 hripa k
        (by omega) hkalpha)
  let h : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
  let g : ℕ → ℝ := fun k => ‖x k - x (k - 1)‖ ^ 2
  let beta : ℝ := (1 + epsilon) / alpha
  have hh : ∀ k, 0 ≤ h k := by
    intro k
    dsimp [h]
    positivity
  have hg : ∀ k, 0 ≤ g k := by
    intro k
    dsimp [g]
    positivity
  have hbeta : 0 < beta := by
    dsimp [beta]
    exact div_pos (by linarith) halpha0
  obtain ⟨N, hN⟩ := exists_nat_ge alpha
  let K : ℕ := max 2 N
  have hKtwo : 2 ≤ K := by
    dsimp [K]
    exact le_max_left _ _
  have hKalpha : alpha ≤ (K : ℝ) := by
    calc
      alpha ≤ (N : ℝ) := hN
      _ ≤ (K : ℝ) := by
        exact_mod_cast (show N ≤ K by simp [K])
  have htailrec : ∀ k, K ≤ k →
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
          epsilon * g k + beta * (k : ℝ) * (g (k + 1) - g k) ≤ 0 := by
    intro k hk
    have hk2 : 2 ≤ k := hKtwo.trans hk
    have hkalpha : alpha ≤ (k : ℝ) :=
      hKalpha.trans (by exact_mod_cast hk)
    simpa [h, g, beta] using hrec k hk2 hkalpha
  have htel : ∀ n, K ≤ n →
      (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n +
          beta * (n : ℝ) ^ 2 * g (n + 1) +
          (epsilon - 2 * beta) * ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k +
          beta * ∑ k ∈ Finset.Icc K n, g k ≤
        ((K - 1 : ℕ) : ℝ) * (h K - h (K - 1)) +
          (alpha - 1) * h (K - 1) + beta * ((K - 1 : ℕ) : ℝ) ^ 2 * g K := by
    intro n hn
    exact ripa_tail_telescope h g alpha epsilon beta K n (by omega) htailrec hn
  let Ctel : ℝ :=
    ((K - 1 : ℕ) : ℝ) * (h K - h (K - 1)) + (alpha - 1) * h (K - 1) +
      beta * ((K - 1 : ℕ) : ℝ) ^ 2 * g K
  have hlinear : ∀ n, K ≤ n →
      (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n ≤ Ctel := by
    intro n hn
    have ht := htel n hn
    have hquad : 0 ≤ beta * (n : ℝ) ^ 2 * g (n + 1) := by positivity
    have hsumweighted : 0 ≤ ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (by positivity) (hg k)
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc K n, g k := by
      exact Finset.sum_nonneg fun k _ => hg k
    dsimp [Ctel]
    nlinarith [mul_nonneg hmargin.le hsumweighted, mul_nonneg hbeta.le hsum]
  obtain ⟨Bh, hBh⟩ := ripa_anchor_bounded_of_linear_drift h alpha Ctel K hKalpha
    (by linarith) hh hlinear
  -- This is the uniform orbit bound used in the signed boundary estimate
  -- of the paper's equation (54).  Keeping it explicit also separates the
  -- finite-prefix argument above from the tail product-kernel argument below.
  let R : ℝ := Real.sqrt (2 * max Bh 0)
  have hnormsq : ∀ n, ‖x n - z‖ ^ 2 ≤ 2 * max Bh 0 := by
    intro n
    have h0 := hh n
    have hB := hBh n
    dsimp [h] at h0 hB
    have hmax : Bh ≤ max Bh 0 := le_max_left _ _
    nlinarith
  have hRnonneg : 0 ≤ R := by
    dsimp [R]
    exact Real.sqrt_nonneg _
  have hdist : ∀ n, ‖x n - z‖ ≤ R := by
    intro n
    have hsquare : R ^ 2 = 2 * max Bh 0 := by
      dsimp [R]
      rw [Real.sq_sqrt]
      positivity
    have hn := hnormsq n
    nlinarith [sq_nonneg (‖x n - z‖ - R)]
  have hxbdd : ∀ n, ‖x n‖ ≤ R + ‖z‖ := by
    intro n
    calc
      ‖x n‖ = ‖(x n - z) + z‖ := by congr 1 <;> abel
      _ ≤ ‖x n - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ R + ‖z‖ := by gcongr; exact hdist n
  have hanchor_increment : ∀ n : ℕ,
      |h (n + 1) - h n| ≤ R * ‖x (n + 1) - x n‖ := by
    intro n
    let u : H := x (n + 1) - z
    let v : H := x n - z
    have huv : u - v = x (n + 1) - x n := by
      dsimp [u, v]
      abel
    have hdiff : h (n + 1) - h n =
        (1 / 2 : ℝ) * ((‖u‖ - ‖v‖) * (‖u‖ + ‖v‖)) := by
      dsimp [h, u, v]
      ring
    have hnormdiff : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le _ _
    have hsum : ‖u‖ + ‖v‖ ≤ 2 * R := by
      dsimp [u, v]
      linarith [hdist (n + 1), hdist n]
    have hsum_nonneg : 0 ≤ ‖u‖ + ‖v‖ := by positivity
    have hprod : |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (2 * R) := by
      exact mul_le_mul hnormdiff hsum hsum_nonneg (norm_nonneg _)
    rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
      abs_of_nonneg hsum_nonneg]
    rw [huv] at hprod
    nlinarith
  -- Keep the signed boundary term from the telescope.  This is the input for
  -- the quadratic estimate on `n * ‖x (n + 1) - x n‖` in the next step.
  let C0 : ℝ := max Ctel 0
  have hC0 : 0 ≤ C0 := by
    dsimp [C0]
    exact le_max_right _ _
  have hCtel : Ctel ≤ C0 := by
    dsimp [C0]
    exact le_max_left _ _
  have hboundary : ∀ n : ℕ, K ≤ n →
      (n : ℝ) * (h (n + 1) - h n) + beta * (n : ℝ) ^ 2 * g (n + 1) ≤ C0 := by
    intro n hn
    have ht := htel n hn
    have hhterm : 0 ≤ (alpha - 1) * h n := by
      exact mul_nonneg (by linarith) (hh n)
    have hsumweighted : 0 ≤ ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k := by
      apply Finset.sum_nonneg
      intro k hk
      exact mul_nonneg (by positivity) (hg k)
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc K n, g k := by
      exact Finset.sum_nonneg fun k _ => hg k
    have htail :
        (n : ℝ) * (h (n + 1) - h n) + beta * (n : ℝ) ^ 2 * g (n + 1) ≤ Ctel := by
      nlinarith [mul_nonneg hmargin.le hsumweighted, mul_nonneg hbeta.le hsum]
    exact htail.trans hCtel
  let D : ℝ := (R + C0 + 1) / beta + C0 + 1
  have hqtail : ∀ n : ℕ, K ≤ n →
      (n : ℝ) * ‖x (n + 1) - x n‖ ≤ D := by
    intro n hn
    have hnnonneg : 0 ≤ (n : ℝ) := by positivity
    have hdelta := (abs_le.mp (hanchor_increment n)).1
    have hscaled := mul_le_mul_of_nonneg_left hdelta hnnonneg
    have hb := hboundary n hn
    have hgsq : (n : ℝ) ^ 2 * g (n + 1) =
        ((n : ℝ) * ‖x (n + 1) - x n‖) ^ 2 := by
      dsimp [g]
      ring
    have hb' : (n : ℝ) * (h (n + 1) - h n) +
        beta * ((n : ℝ) ^ 2 * g (n + 1)) ≤ C0 := by
      nlinarith [hb]
    rw [hgsq] at hb'
    have hineq : beta * ((n : ℝ) * ‖x (n + 1) - x n‖) ^ 2 -
        R * ((n : ℝ) * ‖x (n + 1) - x n‖) ≤ C0 := by
      nlinarith [hb']
    dsimp [D]
    exact ripa_quadratic_upper_bound hbeta hRnonneg hC0
      (mul_nonneg hnnonneg (norm_nonneg _)) hineq
  have hgs : Summable (fun k : ℕ => (k : ℝ) * g k) := by
    have hweight : ∀ k : ℕ, 0 ≤ (k : ℝ) * g k :=
      fun k => mul_nonneg (Nat.cast_nonneg k) (hg k)
    let U : ℝ := (C0 + R * D) / (epsilon - 2 * beta)
    have hmargin' : 0 < epsilon - 2 * beta := hmargin
    have hD : 0 ≤ D :=
      (mul_nonneg (Nat.cast_nonneg K) (norm_nonneg _)).trans (hqtail K le_rfl)
    have hU : 0 ≤ U := div_nonneg (add_nonneg hC0 (mul_nonneg hRnonneg hD)) hmargin'.le
    refine summable_of_sum_range_le hweight
      (c := (∑ k ∈ Finset.range K, (k : ℝ) * g k) + U) ?_
    intro n
    have htail : ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k ≤ U := by
      by_cases hn : K ≤ n
      · apply (le_div_iff₀ hmargin').mpr
        have ht := htel n hn
        have hd := mul_le_mul_of_nonneg_left (abs_le.mp (hanchor_increment n)).1
          (Nat.cast_nonneg (α := ℝ) n)
        have hq := mul_le_mul_of_nonneg_left (hqtail n hn) hRnonneg
        have ha : 0 ≤ (alpha - 1) * h n := mul_nonneg (by linarith) (hh n)
        have hg' : 0 ≤ beta * (n : ℝ) ^ 2 * g (n + 1) :=
          mul_nonneg (mul_nonneg hbeta.le (sq_nonneg _)) (hg _)
        have hg'' : 0 ≤ beta * ∑ k ∈ Finset.Icc K n, g k :=
          mul_nonneg hbeta.le (Finset.sum_nonneg fun k _ => hg k)
        change _ ≤ Ctel at ht
        nlinarith only [ht, hd, hq, ha, hg', hg'', hCtel]
      · rwa [Finset.Icc_eq_empty hn, Finset.sum_empty]
    have hsubset : Finset.range n ⊆ Finset.range K ∪ Finset.Icc K n := by
      intro k hk
      have hkn := Finset.mem_range.mp hk
      by_cases hkm : k < K
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkm)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_of_not_gt hkm, hkn.le⟩)
    have hdisj : Disjoint (Finset.range K) (Finset.Icc K n) :=
      Finset.disjoint_left.mpr fun k hk hk' =>
        (not_lt_of_ge (Finset.mem_Icc.mp hk').1) (Finset.mem_range.mp hk)
    calc
      _ ≤ ∑ k ∈ Finset.range K ∪ Finset.Icc K n, (k : ℝ) * g k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun k _ _ => hweight k)
      _ = _ + ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k := Finset.sum_union hdisj
      _ ≤ _ := add_le_add_right htail _
  refine ⟨?_, hgs, ?_⟩
  · let C : ℝ := max D
        (∑ j ∈ Finset.range K, ((j : ℝ) * ‖x (j + 1) - x j‖ + 1))
    refine ⟨C, ?_⟩
    intro k hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
    apply (le_div_iff₀ hkpos).mpr
    by_cases htail : K ≤ k
    · have hq := hqtail k htail
      have hDC : D ≤ C := by
        dsimp [C]
        exact le_max_left _ _
      nlinarith
    · have hkK : k < K := Nat.lt_of_not_ge htail
      have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hkK
      have hterm : (k : ℝ) * ‖x (k + 1) - x k‖ + 1 ≤
          ∑ j ∈ Finset.range K, ((j : ℝ) * ‖x (j + 1) - x j‖ + 1) := by
        let F : ℕ → ℝ := fun j => (j : ℝ) * ‖x (j + 1) - x j‖ + 1
        have hF : F k ≤ ∑ j ∈ Finset.range K, F j :=
          Finset.single_le_sum (s := Finset.range K)
            (by intro j _; dsimp [F]; positivity) hmem
        simpa [F] using hF
      have hsumC : ∑ j ∈ Finset.range K, ((j : ℝ) * ‖x (j + 1) - x j‖ + 1) ≤ C := by
        dsimp [C]
        exact le_max_right _ _
      nlinarith
  · exact ripa_weak_limits A hA x y alpha epsilon s z hz halpha hepsilon0 K hKtwo hKalpha hripa hgs
