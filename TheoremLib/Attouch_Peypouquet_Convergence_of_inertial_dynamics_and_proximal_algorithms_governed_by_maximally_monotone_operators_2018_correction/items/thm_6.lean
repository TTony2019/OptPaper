import Mathlib.Analysis.PSeries
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.def_4
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.thm_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.ext_def_1

open scoped Pointwise
/-! Theorem 5.2: discrete quadratic-growth convergence. -/
private theorem distanceFromSet_singleton_eq_norm_local {H : Type*} [NormedAddCommGroup H]
    (u z : H) :
    distanceFromSet u ({z} : Set H) (Set.singleton_nonempty z) = ‖u - z‖ := by
  unfold distanceFromSet
  simp

private theorem distanceFromSet_le_norm_sub_local {H : Type*} [NormedAddCommGroup H]
    (u z : H) (S : Set H) (hz : z ∈ S) (hS : S.Nonempty) :
    distanceFromSet u S hS ≤ ‖u - z‖ := by
  unfold distanceFromSet
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact norm_nonneg _
  · exact ⟨z, hz, rfl⟩

private theorem distanceFromSet_triangle_local {H : Type*} [NormedAddCommGroup H]
    (u p : H) (S : Set H) (hS : S.Nonempty) :
    distanceFromSet u S hS ≤ ‖u - p‖ + distanceFromSet p S hS := by
  apply le_of_forall_pos_le_add
  intro e he
  have hlt : distanceFromSet p S hS < distanceFromSet p S hS + e := by linarith
  obtain ⟨r, ⟨z, hz, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (hS.image _) hlt
  exact (calc
    distanceFromSet u S hS ≤ ‖u - z‖ := distanceFromSet_le_norm_sub_local u z S hz hS
    _ ≤ ‖u - p‖ + ‖p - z‖ := by
      calc
        ‖u - z‖ = ‖(u - p) + (p - z)‖ := by
          congr 1
          abel
        _ ≤ ‖u - p‖ + ‖p - z‖ := norm_add_le _ _
    _ < ‖u - p‖ + (distanceFromSet p S hS + e) := by linarith
    _ = (‖u - p‖ + distanceFromSet p S hS) + e := by ring).le

/-- The energy inequality for one RIPA step, with the growth term retained. -/
private theorem ripa_raw_cocoercive_descent_tail_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : ℕ → H) (k : ℕ) (a lam s r : ℝ) (z q : H)
    (hs : 0 < s) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hgrowth : r ≤ inner ℝ q (y k - (lam + s) • q - z))
    (hmomentum : y k = x k + a • (x k - x (k - 1)))
    (hxnext : x (k + 1) = y k - s • q) :
    ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
        a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
          (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) +
      s * (lam * ‖q‖ ^ 2 + r) ≤ a * ‖x k - x (k - 1)‖ ^ 2 := by
  have hmomentum_norm : ‖y k - z‖ ^ 2 = ‖x k - z‖ ^ 2 +
      a * (‖x k - z‖ ^ 2 - ‖x (k - 1) - z‖ ^ 2) +
      (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    have huv : x k - x (k - 1) = (x k - z) - (x (k - 1) - z) := by abel
    have hyz : y k - z = (x k - z) + a • (x k - x (k - 1)) := by rw [hmomentum]; abel
    have hcross : 2 * inner ℝ (x k - z) (x k - x (k - 1)) =
        ‖x k - z‖ ^ 2 - ‖x (k - 1) - z‖ ^ 2 + ‖x k - x (k - 1)‖ ^ 2 := by
      have hnorm : ‖x k - x (k - 1)‖ ^ 2 = ‖x k - z‖ ^ 2 -
          2 * inner ℝ (x k - z) (x (k - 1) - z) + ‖x (k - 1) - z‖ ^ 2 := by
        rw [huv]
        exact norm_sub_sq_real _ _
      calc
        2 * inner ℝ (x k - z) (x k - x (k - 1)) =
            2 * (‖x k - z‖ ^ 2 - inner ℝ (x k - z) (x (k - 1) - z)) := by
              rw [huv, inner_sub_right, real_inner_self_eq_norm_sq]
        _ = _ := by rw [hnorm]; ring
    rw [hyz, norm_add_sq_real]
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      ‖x k - z‖ ^ 2 + 2 * (a * inner ℝ (x k - z) (x k - x (k - 1))) +
          a ^ 2 * ‖x k - x (k - 1)‖ ^ 2 =
          ‖x k - z‖ ^ 2 + a * (2 * inner ℝ (x k - z) (x k - x (k - 1))) +
            a ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by ring
      _ = _ := by rw [hcross]; ring
  have h33 :
      ((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2) -
          inner ℝ (x (k + 1) - y k) (x (k + 1) - z) +
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 =
        (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    have hdiff : x (k + 1) - y k = (x (k + 1) - z) - (y k - z) := by abel
    have hsq : ‖x (k + 1) - y k‖ ^ 2 = ‖x (k + 1) - z‖ ^ 2 -
        2 * inner ℝ (x (k + 1) - z) (y k - z) + ‖y k - z‖ ^ 2 := by
      rw [hdiff]
      exact norm_sub_sq_real _ _
    have hhalf : (1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 -
        (1 / 2 : ℝ) * ‖y k - z‖ ^ 2 =
        inner ℝ (x (k + 1) - y k) (x (k + 1) - z) -
          (1 / 2 : ℝ) * ‖x (k + 1) - y k‖ ^ 2 := by
      rw [hsq, hdiff, inner_sub_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (y k - z) (x (k + 1) - z)]
      ring
    linarith [hhalf, hmomentum_norm]
  have hdelta : y k - s • q - y k = -s • q := by
    calc y k - s • q - y k = -(s • q) := by abel
         _ = -s • q := by rw [neg_smul]
  have hterm : -inner ℝ (y k - s • q - y k) (y k - s • q - z) +
      (1 / 2 : ℝ) * ‖y k - s • q - y k‖ ^ 2 =
      s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [hdelta, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hxnext] at h33
  have henergy :
      (((1 / 2 : ℝ) * ‖x (k + 1) - z‖ ^ 2 - (1 / 2 : ℝ) * ‖x k - z‖ ^ 2) -
          a * ((1 / 2 : ℝ) * ‖x k - z‖ ^ 2 -
            (1 / 2 : ℝ) * ‖x (k - 1) - z‖ ^ 2)) +
          s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
        (1 / 2 : ℝ) * (a + a ^ 2) * ‖x k - x (k - 1)‖ ^ 2 := by
    rw [hxnext]
    linarith [h33, hterm]
  have hexpand : s * inner ℝ q (y k - s • q - z) + (s ^ 2 / 2) * ‖q‖ ^ 2 =
      s * inner ℝ q (y k - z) - s ^ 2 * ‖q‖ ^ 2 + (s ^ 2 / 2) * ‖q‖ ^ 2 := by
    rw [show y k - s • q - z = (y k - z) - s • q by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hgrowth' : r + (lam + s) * ‖q‖ ^ 2 ≤ inner ℝ q (y k - z) := by
    rw [show y k - (lam + s) • q - z = (y k - z) - (lam + s) • q by abel,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hgrowth
    linarith
  have habound : (1 / 2 : ℝ) * (a + a ^ 2) ≤ a := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hdrop : 0 ≤ s * (s / 2) * ‖q‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hgrowth' hs.le,
    mul_le_mul_of_nonneg_right habound (sq_nonneg ‖x k - x (k - 1)‖)]

/-- A linear-drift estimate controls a nonnegative anchor energy, including
the finite prefix before the tail estimate starts. -/
private theorem ripa_anchor_bounded_of_linear_drift_local (h : ℕ → ℝ)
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

/-- The raw cocoercive descent can be summed without converting its residual
term into an increment term.  This is the finite estimate used to obtain the
harmonic square bound for the scaled Yosida residual. -/
private theorem ripa_raw_residual_telescope_local (h g r : ℕ → ℝ)
    (alpha s : ℝ) (K n : ℕ) (hKone : 1 ≤ K)
    (hrec : ∀ k, K ≤ k →
      (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
          s * r k ≤ (1 - alpha / (k : ℝ)) * g k)
    (hKn : K ≤ n) :
    (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n +
        s * ∑ k ∈ Finset.Icc K n, (k : ℝ) * r k ≤
      (alpha - 1) * h K + ((K : ℝ) - alpha) * (h K - h (K - 1)) +
        ∑ k ∈ Finset.Icc K n, ((k : ℝ) - alpha) * g k := by
  induction n, hKn using Nat.le_induction with
  | base =>
      have hstep := hrec K le_rfl
      have hKpos : 0 < (K : ℝ) := by exact_mod_cast hKone
      have hmul := mul_le_mul_of_nonneg_left hstep hKpos.le
      simp only [Finset.Icc_self, Finset.sum_singleton]
      have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      field_simp [hKne] at hmul
      ring_nf at hmul ⊢
      linarith
  | succ n hn ih =>
      have hstep := hrec (n + 1) (by omega)
      have hnpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hstep hnpos.le
      have hnne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hnpos
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      field_simp [hnne] at hmul
      simp only [Nat.add_sub_cancel] at hmul
      push_cast at hmul ⊢
      norm_num at ih ⊢
      ring_nf at ih hmul ⊢
      linarith

/-- Harmonic square summability and weighted square increments force decay. -/
private theorem tendsto_zero_of_weighted_squares_local (f : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k)
    (hsquare : Summable fun k : ℕ => (f k) ^ 2 / ((k : ℝ) + 1))
    (hstep : Summable fun k : ℕ => ((k : ℝ) + 1) * (f (k + 1) - f k) ^ 2) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have hshift : Summable fun k : ℕ => (f (k + 1)) ^ 2 / ((k : ℝ) + 1 + 1) := by
    simpa [Nat.cast_add, add_assoc] using (summable_nat_add_iff 1).mpr hsquare
  have hvar : Summable fun k : ℕ => dist ((f k) ^ 2) ((f (k + 1)) ^ 2) := by
    refine ((hstep.mul_left (1 / 2 : ℝ)).add
      (hsquare.add (hshift.mul_left 2))).of_norm_bounded ?_
    intro k
    let t : ℝ := (k : ℝ) + 1
    let u := f k
    let v := f (k + 1)
    have ht : 0 < t := by dsimp [t]; positivity
    have ht1 : 1 ≤ t := le_add_of_nonneg_left (Nat.cast_nonneg k)
    have huv : 0 ≤ u + v := add_nonneg (hf k) (hf (k + 1))
    change ‖dist (u ^ 2) (v ^ 2)‖ ≤
      (1 / 2 : ℝ) * (t * (v - u) ^ 2) + (u ^ 2 / t + 2 * (v ^ 2 / (t + 1)))
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.dist_eq, abs_sub_comm,
      show v ^ 2 - u ^ 2 = (v - u) * (u + v) by ring, abs_mul, abs_of_nonneg huv]
    have hyoung : |v - u| * (u + v) ≤ t * (v - u) ^ 2 / 2 + (u ^ 2 + v ^ 2) / t := by
      calc
        _ ≤ (t * (v - u) ^ 2 / 2 * t + (u ^ 2 + v ^ 2)) / t := by
          apply (le_div_iff₀ ht).mpr
          have habs := congrArg (fun r : ℝ => t ^ 2 * r) (sq_abs (v - u))
          dsimp at habs
          nlinarith only [habs, sq_nonneg (t * |v - u| - (u + v)), sq_nonneg (u - v)]
        _ = _ := by field_simp
    have hratio : v ^ 2 / t ≤ 2 * (v ^ 2 / (t + 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ ht (by linarith : 0 < t + 1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg v)]
    rw [add_div] at hyoung
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hvar)
  have hL0 : 0 ≤ L := ge_of_tendsto' hL (fun k => sq_nonneg (f k))
  have hLzero : L = 0 := by
    by_contra hne
    have hhalf : 0 < L / 2 := by grind
    have hlarge := (tendsto_order.mp hL).1 (L / 2) (by linarith)
    have hcompare : Summable (fun k : ℕ => (L / 2) * (1 / ((k : ℝ) + 1))) := by
      refine hsquare.of_norm_bounded_eventually_nat ?_
      filter_upwards [hlarge] with k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right hk.le (by positivity)
    have hharm : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hhalf.ne', one_mul] using
        hcompare.mul_left (L / 2)⁻¹
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using hharm))
  rw [hLzero] at hL
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall fun k => ha.trans_le (hf k)
  · intro a ha
    filter_upwards [(tendsto_order.mp hL).2 (a ^ 2) (by positivity)] with k hk
    exact lt_of_not_ge fun h => hk.not_ge (pow_le_pow_left₀ ha.le h 2)

theorem discrete_quadratic_growth_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y : ℕ → H) (alpha epsilon s : ℝ)
    (hgrowth : HasQuadraticGrowth A) (halpha : 2 < alpha)
    (hepsilon : 2 / (alpha - 2) < epsilon)
    (hripa : RIPA A hA alpha x y (fun k => 1 - alpha / k)
      (fun k => (1 + epsilon) * s * k ^ 2 / alpha ^ 2) s) :
    Filter.Tendsto (fun k => distanceFromSet (x k) (zeroSet A)
      (by rcases hgrowth with ⟨_, hS, _⟩; exact hS)) Filter.atTop (nhds 0) ∧
      ∀ zbar, zeroSet A = {zbar} → Filter.Tendsto x Filter.atTop (nhds zbar) := by
  rcases hgrowth with ⟨_, hS, nu, hnu, hgrowth_point⟩
  obtain ⟨hinc, hsum_inc, _⟩ := ripa_weak_convergence A hA x y alpha epsilon s hS
    halpha hepsilon hripa
  have hdist : Filter.Tendsto
      (fun k => distanceFromSet (x k) (zeroSet A) hS) Filter.atTop (nhds 0) := by
    have hs : 0 < s := hripa.s_pos
    have halpha0 : 0 < alpha := by linarith
    have hepsilon0 : 0 < epsilon :=
      lt_trans (div_pos (by norm_num) (by linarith)) hepsilon
    let z : H := Classical.choose hS
    let h : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ‖x k - z‖ ^ 2
    let g : ℕ → ℝ := fun k => ‖x k - x (k - 1)‖ ^ 2
    let c : ℝ := (1 + epsilon) * s / alpha ^ 2
    let lam : ℕ → ℝ := fun k => (1 + epsilon) * s * (k : ℝ) ^ 2 / alpha ^ 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hlam : ∀ k, lam k = c * (k : ℝ) ^ 2 := by
      intro k
      dsimp [lam, c]
      ring
    have hlam0 : ∀ k, 0 ≤ lam k := by intro k; rw [hlam]; positivity
    have hrho : ∀ k, 0 < lam k + s := fun k => add_pos_of_nonneg_of_pos (hlam0 k) hs
    let q : ℕ → H := fun k => A.yosidaRegularization hA (lam k + s) (hrho k) (y k)
    let p : ℕ → H := fun k => y k - (lam k + s) • q k
    let d : H → ℝ := fun u => distanceFromSet u (zeroSet A) hS
    let r : ℕ → ℝ := fun k => lam k * ‖q k‖ ^ 2 + nu * (d (p k)) ^ 2
    have hh : ∀ k, 0 ≤ h k := fun k => by dsimp [h]; positivity
    have hg : ∀ k, 0 ≤ g k := fun k => by dsimp [g]; positivity
    have hr : ∀ k, 0 ≤ r k := fun k => by dsimp [r]; positivity
    have hupdate : ∀ k : ℕ, 1 ≤ k → x (k + 1) = y k - s • q k := by
      intro k hk
      exact hripa.update k hk
    obtain ⟨N, hN⟩ := exists_nat_ge alpha
    let K : ℕ := max 2 N
    have hKtwo : 2 ≤ K := le_max_left _ _
    have hKalpha : alpha ≤ (K : ℝ) :=
      hN.trans (by exact_mod_cast (show N ≤ K from le_max_right _ _))
    have hrawrec : ∀ k, K ≤ k →
        (h (k + 1) - h k) - (1 - alpha / (k : ℝ)) * (h k - h (k - 1)) +
            s * r k ≤ (1 - alpha / (k : ℝ)) * g k := by
      intro k hk
      have hk1 : 1 ≤ k := by omega
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk1
      have hkalpha : alpha ≤ (k : ℝ) := hKalpha.trans (by exact_mod_cast hk)
      have ha0 : 0 ≤ 1 - alpha / (k : ℝ) :=
        sub_nonneg.mpr ((div_le_one₀ hkpos).mpr hkalpha)
      have ha1 : 1 - alpha / (k : ℝ) ≤ 1 :=
        sub_le_self _ (div_nonneg halpha0.le hkpos.le)
      have hgraph : q k ∈ A (p k) :=
        (SetValuedOperator.yosidaRegularization_properties A hA (lam k + s) (hrho k)).2.2.1 _
      have hgrowth_k := hgrowth_point hgraph (Classical.choose_spec hS)
      exact ripa_raw_cocoercive_descent_tail_local x y k _ (lam k) s _ z (q k)
        hs ha0 ha1 hgrowth_k (hripa.momentum k hk1) (hupdate k hk1)
    let D : ℝ := (alpha - 1) * h K + ((K : ℝ) - alpha) * (h K - h (K - 1))
    let Minc : ℝ := ∑' k : ℕ, (k : ℝ) * g k
    let C : ℝ := D + Minc
    have htel : ∀ n, K ≤ n →
        (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n +
          s * ∑ k ∈ Finset.Icc K n, (k : ℝ) * r k ≤ C := by
      intro n hn
      refine (ripa_raw_residual_telescope_local h g r alpha s K n
        (by omega) hrawrec hn).trans ?_
      change D + _ ≤ D + Minc
      apply add_le_add_right
      calc
        ∑ k ∈ Finset.Icc K n, ((k : ℝ) - alpha) * g k ≤
            ∑ k ∈ Finset.Icc K n, (k : ℝ) * g k :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (sub_le_self _ halpha0.le) (hg k)
        _ ≤ Minc := hsum_inc.sum_le_tsum _ fun k _ => mul_nonneg (by positivity) (hg k)
    have hlinear : ∀ n, K ≤ n →
        (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n ≤ C := by
      intro n hn
      have hsum : 0 ≤ ∑ k ∈ Finset.Icc K n, (k : ℝ) * r k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hr k)
      linarith [htel n hn, mul_nonneg hs.le hsum]
    obtain ⟨Bh, hBh⟩ := ripa_anchor_bounded_of_linear_drift_local h alpha C K
      hKalpha (by linarith) hh hlinear
    let R : ℝ := Real.sqrt (2 * max Bh 0)
    have hnormsq : ∀ n, ‖x n - z‖ ^ 2 ≤ 2 * max Bh 0 := by
      intro n
      have h0 := hh n
      have hB := hBh n
      dsimp [h] at h0 hB
      nlinarith [le_max_left Bh 0]
    have hRnonneg : 0 ≤ R := by dsimp [R]; exact Real.sqrt_nonneg _
    have hdistz : ∀ n, ‖x n - z‖ ≤ R := by
      intro n
      have hsquare : R ^ 2 = 2 * max Bh 0 := by
        dsimp [R]
        rw [Real.sq_sqrt]
        positivity
      nlinarith [hnormsq n, sq_nonneg (‖x n - z‖ - R)]
    have hanchor_increment : ∀ n : ℕ,
        |h (n + 1) - h n| ≤ R * ‖x (n + 1) - x n‖ := by
      intro n
      let u : H := x (n + 1) - z
      let v : H := x n - z
      have huv : u - v = x (n + 1) - x n := by dsimp [u, v]; abel
      have hdiff : h (n + 1) - h n =
          (1 / 2 : ℝ) * ((‖u‖ - ‖v‖) * (‖u‖ + ‖v‖)) := by
        dsimp [h, u, v]
        ring
      have hnormdiff : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le _ _
      have hsum : ‖u‖ + ‖v‖ ≤ 2 * R := by
        dsimp [u, v]
        linarith [hdistz (n + 1), hdistz n]
      have hsum_nonneg : 0 ≤ ‖u‖ + ‖v‖ := by positivity
      have hprod : |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) ≤ ‖u - v‖ * (2 * R) :=
        mul_le_mul hnormdiff hsum hsum_nonneg (norm_nonneg _)
      rw [hdiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_mul,
        abs_of_nonneg hsum_nonneg]
      rw [huv] at hprod
      nlinarith
    obtain ⟨Cinc, hincbound⟩ := hinc
    have hboundary_lower : ∀ n : ℕ, K ≤ n →
        -R * Cinc ≤ (n : ℝ) * (h (n + 1) - h n) + (alpha - 1) * h n := by
      intro n hn
      have hn1 : 1 ≤ n := (by omega : 1 ≤ K).trans hn
      have hn0 : 0 ≤ (n : ℝ) := by positivity
      have hstep := (abs_le.mp (hanchor_increment n)).1
      have hscaled := mul_le_mul_of_nonneg_left hstep hn0
      have hincn := hincbound n hn1
      have hincscaled := mul_le_mul_of_nonneg_left hincn hn0
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn1
      have henergy : 0 ≤ (alpha - 1) * h n :=
        mul_nonneg (by linarith) (hh n)
      field_simp [hnpos.ne'] at hincscaled
      nlinarith
    have hraw_bound : ∀ n, K ≤ n →
        ∑ k ∈ Finset.Icc K n, (k : ℝ) * r k ≤ (C + R * Cinc) / s := by
      intro n hn
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm]
      linarith [htel n hn, hboundary_lower n hn]
    have hd0 : ∀ u, 0 ≤ d u := by
      intro u
      unfold d distanceFromSet
      refine le_csInf (hS.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact norm_nonneg _
    have hresidual : Summable (fun k : ℕ => (k : ℝ) * r k) := by
      apply (summable_nat_add_iff K).mp
      refine summable_of_sum_range_le (c := (C + R * Cinc) / s)
        (fun k => mul_nonneg (by positivity) (hr _)) ?_
      intro n
      have hbound := hraw_bound (K + n) (by omega)
      have hsubset : Finset.Ico K (K + n) ⊆ Finset.Icc K (K + n) := by
        intro k hk
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_Icc.mpr ⟨hlo, hhi.le⟩
      refine le_trans ?_ (le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun k _ _ => mul_nonneg (by positivity) (hr k))) hbound)
      rw [Finset.sum_Ico_eq_sum_range]
      simp [add_comm]
    let f : ℕ → ℝ := fun k => d (x (k + 1))
    have hfgrowth : Summable (fun k : ℕ => (f k) ^ 2 / ((k : ℝ) + 1)) := by
      let B : ℝ := 2 * (c + 1 / nu)
      refine (hresidual.mul_left B).of_norm_bounded_eventually_nat ?_
      filter_upwards [Filter.eventually_ge_atTop K] with k hk
      have hk1 : 1 ≤ k := by omega
      have hkreal : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hkpos : 0 < (k : ℝ) := by linarith
      have hdiff : x (k + 1) - p k = lam k • q k := by
        dsimp [p]
        rw [hupdate k hk1, add_smul]
        abel
      have htriangle : f k ≤ lam k * ‖q k‖ + d (p k) := by
        have ht := distanceFromSet_triangle_local (x (k + 1)) (p k) (zeroSet A) hS
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam0 k)] at ht
        exact ht
      have hf2 : (f k) ^ 2 ≤ 2 * (lam k * ‖q k‖) ^ 2 + 2 * (d (p k)) ^ 2 := by
        have hsquare := pow_le_pow_left₀ (hd0 _) htriangle 2
        nlinarith only [hsquare, sq_nonneg (lam k * ‖q k‖ - d (p k))]
      have hkr : 1 ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      have hlam_le : lam k ≤ c * ((k : ℝ) * ((k : ℝ) + 1)) := by
        rw [hlam]
        nlinarith [mul_nonneg hc.le hkpos.le]
      have hqbound :=
        mul_le_mul_of_nonneg_right hlam_le (mul_nonneg (hlam0 k) (sq_nonneg ‖q k‖))
      have hpbound := mul_le_mul_of_nonneg_right hkr
        (mul_nonneg hnu.le (sq_nonneg (d (p k))))
      have hnuinv : (1 / nu) * nu = 1 := by field_simp
      have hpbound' := mul_le_mul_of_nonneg_left hpbound (by positivity : 0 ≤ 1 / nu)
      have hcross₁ : 0 ≤ c * ((k : ℝ) * ((k : ℝ) + 1)) * (nu * (d (p k)) ^ 2) := by
        positivity
      have hcross₂ : 0 ≤ (1 / nu) * ((k : ℝ) * ((k : ℝ) + 1)) * (lam k * ‖q k‖ ^ 2) := by
        positivity
      have hpbound'' : (d (p k)) ^ 2 ≤
          (1 / nu) * ((k : ℝ) * ((k : ℝ) + 1)) * (nu * (d (p k)) ^ 2) := by
        rw [one_mul, ← mul_assoc, hnuinv, one_mul] at hpbound'
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr
      dsimp [B, r]
      nlinarith only [hf2, hqbound, hpbound'', hcross₁, hcross₂]
    have hfstep : Summable (fun k : ℕ => ((k : ℝ) + 1) * (f (k + 1) - f k) ^ 2) := by
      have hsum : Summable (fun k : ℕ => ((k : ℝ) + 2) * ‖x (k + 2) - x (k + 1)‖ ^ 2) := by
        simpa [g, Nat.cast_add, show ∀ k : ℕ, k + 2 - 1 = k + 1 by omega]
          using (summable_nat_add_iff 2).mpr hsum_inc
      refine hsum.of_norm_bounded ?_
      intro k
      have ha := distanceFromSet_triangle_local (x (k + 2)) (x (k + 1)) (zeroSet A) hS
      have hb := distanceFromSet_triangle_local (x (k + 1)) (x (k + 2)) (zeroSet A) hS
      rw [norm_sub_rev] at hb
      have habs : |f (k + 1) - f k| ≤ ‖x (k + 2) - x (k + 1)‖ := by
        apply abs_le.mpr
        change -_ ≤ d (x (k + 2)) - d (x (k + 1)) ∧
          d (x (k + 2)) - d (x (k + 1)) ≤ _
        change d (x (k + 2)) ≤ _ + d (x (k + 1)) at ha
        change d (x (k + 1)) ≤ _ + d (x (k + 2)) at hb
        constructor <;> linarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by linarith) hsq (sq_nonneg _) (by positivity)
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (tendsto_zero_of_weighted_squares_local f (fun _ => hd0 _) hfgrowth hfstep)
  refine ⟨hdist, ?_⟩
  intro zbar hsingleton
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm : Filter.Tendsto (fun k => ‖x k - zbar‖) Filter.atTop (nhds 0) := by
    simpa only [hsingleton, distanceFromSet_singleton_eq_norm_local] using hdist
  exact hnorm
