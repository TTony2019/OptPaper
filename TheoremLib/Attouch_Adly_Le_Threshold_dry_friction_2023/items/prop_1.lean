import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.def_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.algo_1
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_2
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_1

private lemma ipahdd_c1_y_succ_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (grad prox : H → H) (h γ β : ℝ)
    (hh : 0 < h)
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    y (k + 1) = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
  rcases hgen k hk with ⟨_, hx⟩
  rcases hgen (k + 1) (by omega) with ⟨hy, _⟩
  simp only [Nat.add_sub_cancel] at hy
  rw [hx] at hy
  have hh0 : h ≠ 0 := ne_of_gt hh
  have hinv_h : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0
  have hinv_bh : h⁻¹ * (β * h) = β := by
    field_simp
  calc
    y (k + 1) = h⁻¹ • (x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) - x k) +
        β • grad (x k) := hy
    _ = prox ((1 + γ * h)⁻¹ • y k +
        (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)) := by
      simp only [smul_sub, smul_add, smul_smul, hinv_h, hinv_bh, one_smul]
      abel

private lemma sq_summable_tendsto_zero {H : Type*} [NormedAddCommGroup H]
    (v : ℕ → H) (hs : Summable (fun k => ‖v k‖ ^ 2)) :
    Filter.Tendsto v Filter.atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hs0 := hs.tendsto_atTop_zero
  have h := (Real.continuous_sqrt.tendsto 0).comp hs0
  convert h using 1
  · ext k
    simp
  · simp

/-- For convex `φ`, the prox point inequality at `w`: `⟨w - prox z, z - prox z⟩ + λφ(prox z) ≤ λφ(w)`.
    Local copy of the private helper of `thm_1`. -/
private lemma prox_inner_add_phi_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (phi : H → ℝ) (prox : H → H) (lam : ℝ) (hlam : 0 < lam)
    (hconv : ConvexOn ℝ Set.univ phi) (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨lam, hlam⟩ : ERealFunction.PosReal) • phi.toEReal) x (prox x)) (z w : H) :
    inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z) ≤ lam * phi w := by
  refine le_of_forall_pos_le_add fun eps heps => ?_
  let delta : ℝ := min 1 (2 * eps / (‖w - prox z‖ ^ 2 + 1))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    refine lt_min (by norm_num) ?_
    positivity
  rcases exists_nat_one_div_lt hdelta_pos with ⟨n, hn⟩
  let alpha : ℝ := 1 / (n + 1 : ℝ)
  have halpha : 0 < alpha := by
    dsimp [alpha]
    positivity
  have halpha_lt_delta : alpha < delta := by
    simpa [alpha] using hn
  have halpha_one : alpha < 1 :=
    lt_of_lt_of_le halpha_lt_delta (min_le_left _ _)
  have halpha_eps : (alpha / 2) * ‖w - prox z‖ ^ 2 ≤ eps := by
    have halpha_lt : alpha < 2 * eps / (‖w - prox z‖ ^ 2 + 1) :=
      lt_of_lt_of_le halpha_lt_delta (min_le_right _ _)
    have hden_pos : 0 < ‖w - prox z‖ ^ 2 + 1 := by positivity
    have hmain : alpha * (‖w - prox z‖ ^ 2 + 1) < 2 * eps :=
      (lt_div_iff₀ hden_pos).mp halpha_lt
    have hle : alpha * ‖w - prox z‖ ^ 2 ≤ alpha * (‖w - prox z‖ ^ 2 + 1) := by
      nlinarith [show 0 ≤ alpha by exact halpha.le]
    have haux : alpha * ‖w - prox z‖ ^ 2 < 2 * eps :=
      lt_of_le_of_lt hle hmain
    nlinarith
  let u : H := (1 - alpha) • prox z + alpha • w
  have hphi_u : phi u ≤ (1 - alpha) * phi (prox z) + alpha * phi w := by
    simpa [u, add_comm, add_left_comm, add_assoc] using
      hconv.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr halpha_one.le)
        halpha.le (by ring)
  have hstep :
      lam * phi (prox z) + ‖z - prox z‖ ^ 2 / 2 ≤
        (lam * ((1 - alpha) * phi (prox z) + alpha * phi w)) + ‖z - u‖ ^ 2 / 2 :=
    le_trans (def_2_of_isProxPoint hprox z u) (add_le_add (mul_le_mul_of_nonneg_left hphi_u hlam.le) le_rfl)
  have hnorm : ‖z - u‖ ^ 2 = ‖z - prox z‖ ^ 2
      - 2 * alpha * inner ℝ (w - prox z) (z - prox z)
      + alpha ^ 2 * ‖w - prox z‖ ^ 2 := by
    have hu : z - u = (z - prox z) - alpha • (w - prox z) := by
      dsimp [u]
      module
    rw [hu]
    simpa [sub_smul,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg halpha.le, pow_two, mul_assoc, mul_left_comm, mul_comm,
      real_inner_comm] using
      (norm_sub_sq_real (z - prox z) (alpha • (w - prox z)))
  have hscaled :
      alpha * (inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z)) ≤
        alpha * (lam * phi w + (alpha / 2) * ‖w - prox z‖ ^ 2) := by
    nlinarith [hstep, hnorm]
  have hbound :
      inner ℝ (w - prox z) (z - prox z) + lam * phi (prox z) ≤
        lam * phi w + (alpha / 2) * ‖w - prox z‖ ^ 2 := by
    exact le_of_mul_le_mul_left hscaled halpha
  nlinarith

/-- The proximal inequality of `def_2` at `ξ = 0`, scaled by `(1 + γh)`.  This is the
    dry-friction balance `(2.15)` of Proposition 2.1 in the paper, without the
    `x`-increment term: `h φ(y_{k+1}) + (1+γh)‖y_{k+1}‖² ≤ ⟨y_k + (γβ-1)h∇f(x_k), y_{k+1}⟩`. -/
private lemma prop_1_prox_core {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (φ : H → ℝ) (grad prox : H → H)
    (h γ β : ℝ) (hh : 0 < h) (hg : 0 < γ) (hconv : ConvexOn ℝ Set.univ φ)
    (hphi0 : φ 0 = 0) (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) :
    h * φ (y (k + 1)) + (1 + γ * h) * ‖y (k + 1)‖ ^ 2 ≤
      inner ℝ (y k + ((γ * β - 1) * h) • grad (x k)) (y (k + 1)) := by
  have hy := ipahdd_c1_y_succ_local x y grad prox h γ β hh hgen k hk
  let z := (1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)
  have ha : 0 < 1 + γ * h := by nlinarith [mul_pos hg hh]
  have ha0 : 1 + γ * h ≠ 0 := ne_of_gt ha
  have hvar := prox_inner_add_phi_le φ prox (h / (1 + γ * h)) hlam hconv hprox z 0
  rw [← hy, hphi0] at hvar
  have hvar' := mul_le_mul_of_nonneg_left hvar ha.le
  have ham : (1 + γ * h) * (h / (1 + γ * h)) = h := by
    field_simp [ha0]
  have haz : (1 + γ * h) • z = y k + ((γ * β - 1) * h) • grad (x k) := by
    dsimp [z]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul]
    congr 1
    field_simp [ha0]
  have hinner : (1 + γ * h) * inner ℝ z (y (k + 1)) =
      inner ℝ (y k + ((γ * β - 1) * h) • grad (x k)) (y (k + 1)) := by
    rw [← real_inner_smul_left, haz]
  simp only [zero_sub, inner_sub_right, inner_neg_left,
    real_inner_self_eq_norm_sq] at hvar'
  rw [real_inner_comm] at hvar'
  ring_nf at hvar'
  simp only [Nat.add_comm] at hvar'
  have hcoef : γ * h ^ 2 * (1 + γ * h)⁻¹ + h * (1 + γ * h)⁻¹ = h := by
    field_simp [ha0]
    ring
  have hvar'' :
      -(1 + γ * h) * inner ℝ z (y (k + 1)) +
        (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) ≤ 0 := by
    calc
      -(1 + γ * h) * inner ℝ z (y (k + 1)) +
          (1 + γ * h) * ‖y (k + 1)‖ ^ 2 + h * φ (y (k + 1)) =
          -(γ * h * inner ℝ z (y (k + 1))) + γ * h * ‖y (k + 1)‖ ^ 2 +
            (γ * h ^ 2 * (1 + γ * h)⁻¹ + h * (1 + γ * h)⁻¹) *
              φ (y (k + 1)) - inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
            rw [hcoef]
            ring
      _ =
          -(γ * h * inner ℝ z (y (k + 1))) + γ * h * ‖y (k + 1)‖ ^ 2 +
            γ * h ^ 2 * (1 + γ * h)⁻¹ * φ (y (k + 1)) +
              h * (1 + γ * h)⁻¹ * φ (y (k + 1)) -
                inner ℝ z (y (k + 1)) + ‖y (k + 1)‖ ^ 2 := by
            ring
      _ ≤ 0 := hvar'
  nlinarith [hvar'', hinner]

/-- The dry-friction step of Proposition 2.1: once `|γβ-1|·‖∇f(x_k)‖ ≤ r`, the
    subgradient inequality `φ(y_{k+1}) ≥ (γβ-1)⟨∇f(x_k), y_{k+1}⟩` holds, obtained
    directly from `(DF)_r` and Cauchy--Schwarz. -/
private lemma prop_1_friction_linear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (r γ β : ℝ) (g p : H)
    (hbound : |γ * β - 1| * ‖g‖ ≤ r) (hfriction : ∀ ξ : H, r * ‖ξ‖ ≤ φ ξ) :
    (γ * β - 1) * inner ℝ g p ≤ φ p := by
  calc
    (γ * β - 1) * inner ℝ g p ≤
        |(γ * β - 1) * inner ℝ g p| := le_abs_self _
    _ = |γ * β - 1| * |inner ℝ g p| := by rw [abs_mul]
    _ ≤ |γ * β - 1| * (‖g‖ * ‖p‖) := by
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g p) (abs_nonneg (γ * β - 1))
    _ ≤ r * ‖p‖ := by nlinarith [hbound, norm_nonneg p]
    _ ≤ φ p := hfriction p

/-- The contraction step of Proposition 2.1: for `k` large enough so that
    `|γβ-1|·‖∇f(x_k)‖ ≤ r`, the balance `(2.15)` together with the dry-friction
    inequality and Cauchy--Schwarz gives `(1+2γh)‖y_{k+1}‖² ≤ ‖y_k‖²`. -/
private lemma prop_1_contraction {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : ℕ → H) (φ : H → ℝ) (grad prox : H → H)
    (h γ β r : ℝ) (hdf : DryFriction r φ) (hh : 0 < h) (hg : 0 < γ)
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k)))
    (k : ℕ) (hk : 1 ≤ k) (hbound : |γ * β - 1| * ‖grad (x k)‖ ≤ r) :
    (1 + 2 * γ * h) * ‖y (k + 1)‖ ^ 2 ≤ ‖y k‖ ^ 2 := by
  rcases hdf with ⟨hconv, _, hphi0, _, hfriction⟩
  have hcore := prop_1_prox_core x y φ grad prox h γ β hh hg hconv hphi0 hlam hprox hgen k hk
  have hfric : (γ * β - 1) * inner ℝ (grad (x k)) (y (k + 1)) ≤ φ (y (k + 1)) :=
    prop_1_friction_linear φ r γ β (grad (x k)) (y (k + 1)) hbound hfriction
  have hfric' : h * ((γ * β - 1) * inner ℝ (grad (x k)) (y (k + 1))) ≤
      h * φ (y (k + 1)) :=
    mul_le_mul_of_nonneg_left hfric hh.le
  have hI : inner ℝ (y k + ((γ * β - 1) * h) • grad (x k)) (y (k + 1)) =
      inner ℝ (y k) (y (k + 1)) + (γ * β - 1) * h * inner ℝ (grad (x k)) (y (k + 1)) := by
    rw [inner_add_left, real_inner_smul_left]
  have hA : inner ℝ (y k) (y (k + 1)) ≤ (‖y k‖ ^ 2 + ‖y (k + 1)‖ ^ 2) / 2 := by
    have hc := real_inner_le_norm (y k) (y (k + 1))
    nlinarith [sq_nonneg (‖y k‖ - ‖y (k + 1)‖)]
  nlinarith [hcore, hfric', hA, hI]

/-- Iterating the geometric contraction from index `k₀` and taking square roots. -/
private lemma prop_1_iterate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : ℕ → H) (h γ : ℝ) (k0 : ℕ) (hh : 0 < h) (hg : 0 < γ)
    (hcontr : ∀ k ≥ k0, (1 + 2 * γ * h) * ‖y (k + 1)‖ ^ 2 ≤ ‖y k‖ ^ 2) :
    ∀ k > k0, ‖y k‖ ≤ (1 / Real.sqrt (1 + 2 * γ * h)) ^ (k - k0) * ‖y k0‖ := by
  intro k hk
  let q : ℝ := 1 / Real.sqrt (1 + 2 * γ * h)
  have hqpos : 0 < 1 + 2 * γ * h := by positivity
  have hq : 0 < q := by
    dsimp [q]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hqpos)
  have hsq_q : q ^ 2 = 1 / (1 + 2 * γ * h) := by
    dsimp [q]
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hqpos)]
  have hiter' : ∀ n : ℕ, (1 + 2 * γ * h) ^ n * ‖y (k0 + n)‖ ^ 2 ≤ ‖y k0‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstepn : (1 + 2 * γ * h) * ‖y (k0 + (n + 1))‖ ^ 2 ≤ ‖y (k0 + n)‖ ^ 2 := by
          have hy' : y (k0 + (n + 1)) = y ((k0 + n) + 1) := by rw [← Nat.add_assoc]
          rw [hy']
          exact hcontr (k0 + n) (Nat.le_add_right k0 n)
        have hpow_succ : (1 + 2 * γ * h) ^ (n + 1) =
            (1 + 2 * γ * h) ^ n * (1 + 2 * γ * h) := by
          rw [pow_succ]
        have hmul := mul_le_mul_of_nonneg_left hstepn (pow_nonneg (le_of_lt hqpos) n)
        rw [← mul_assoc, ← hpow_succ] at hmul
        nlinarith [hmul, ih]
  have hiter : ∀ n : ℕ, ‖y (k0 + n)‖ ^ 2 ≤ (1 / (1 + 2 * γ * h)) ^ n * ‖y k0‖ ^ 2 := by
    intro n
    have hmult := hiter' n
    have hmul_inv : (1 + 2 * γ * h) ^ n * (1 / (1 + 2 * γ * h)) ^ n = 1 := by
      rw [← mul_pow]
      have hone : (1 + 2 * γ * h) * (1 / (1 + 2 * γ * h)) = 1 := by
        field_simp [hqpos.ne']
      rw [hone]
      norm_num
    have hv : 0 ≤ (1 / (1 + 2 * γ * h)) ^ n := by positivity
    nlinarith [hmult, hmul_inv, hv]
  have hkn : k0 + (k - k0) = k := Nat.add_sub_of_le hk.le
  have hsqbound : ‖y k‖ ^ 2 ≤ (1 / (1 + 2 * γ * h)) ^ (k - k0) * ‖y k0‖ ^ 2 := by
    rw [← hkn]
    simpa [Nat.add_sub_cancel] using hiter (k - k0)
  have hpow : (q ^ (k - k0)) ^ 2 = (q ^ 2) ^ (k - k0) := by
    calc
      (q ^ (k - k0)) ^ 2 = q ^ ((k - k0) * 2) := by rw [pow_mul]
      _ = q ^ (2 * (k - k0)) := by rw [mul_comm]
      _ = (q ^ 2) ^ (k - k0) := by rw [← pow_mul]
  have hqsqn : (q ^ (k - k0) * ‖y k0‖) ^ 2 =
      (1 / (1 + 2 * γ * h)) ^ (k - k0) * ‖y k0‖ ^ 2 := by
    rw [mul_pow, hpow, hsq_q]
  have hsqle : ‖y k‖ ^ 2 ≤ (q ^ (k - k0) * ‖y k0‖) ^ 2 := by
    rw [hqsqn]
    exact hsqbound
  calc
    ‖y k‖ = Real.sqrt (‖y k‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (y k))]
    _ ≤ Real.sqrt ((q ^ (k - k0) * ‖y k0‖) ^ 2) := Real.sqrt_le_sqrt hsqle
    _ = q ^ (k - k0) * ‖y k0‖ := by
      rw [Real.sqrt_sq_eq_abs]
      exact abs_of_nonneg (mul_nonneg (pow_nonneg hq.le _) (norm_nonneg (y k0)))

/-- Proposition 2.1: eventual geometric decay of the auxiliary variable `y_k`.
    Inherits the Lipschitz-gradient, dry-friction, and `inf_H f > -∞` assumptions
    from Theorem 2.1. -/
theorem prop_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H) (L r γ h β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : h * L ≤ 2 * γ / (γ * β + 1) ∧ 0 < h ∧ 0 < γ ∧ 0 < β)
    (hlam : 0 < h / (1 + γ * h))
    (hprox : ∀ x : H, ERealFunction.IsProxPoint
      ((⟨h / (1 + γ * h), hlam⟩ : ERealFunction.PosReal) • φ.toEReal) x (prox x))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • grad (x (k - 1)) ∧
      x (k + 1) = x k - (β * h) • grad (x k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • grad (x k))) :
    ∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k > k0,
      ‖y k‖ ≤ (1 / Real.sqrt (1 + 2 * γ * h)) ^ (k - k0) * ‖y k0‖ := by
  rcases hparams with ⟨hpar, hh, hg, hb⟩
  have hgrad0 : Filter.Tendsto (fun k => grad (x k)) Filter.atTop (nhds 0) := by
    have hsum : Summable (fun k => ‖grad (x k)‖ ^ 2) :=
      (summable_nat_add_iff 1).mp
        (thm_1 x y f φ grad prox L r h γ β hL hdf hr hbdd ⟨hh, hg, hb⟩ hpar hlam hprox hgen).2.1
    exact sq_summable_tendsto_zero (fun k => grad (x k)) hsum
  have hgrad0n : Filter.Tendsto (fun k => ‖grad (x k)‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hgrad0
  rcases lt_or_eq_of_le (abs_nonneg (γ * β - 1)) with hne | heq
  · rcases Metric.tendsto_atTop.mp hgrad0n (r / |γ * β - 1|) (div_pos hr hne) with ⟨k0, hk0⟩
    refine ⟨max 1 k0, le_max_left _ _, ?_⟩
    apply prop_1_iterate y h γ (max 1 k0) hh hg ?_
    intro n hn
    have hlt : ‖grad (x n)‖ < r / |γ * β - 1| := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (grad (x n)))] using
        hk0 n (le_trans (le_max_right _ _) hn)
    have hre : |γ * β - 1| * (r / |γ * β - 1|) = r := by field_simp [ne_of_gt hne]
    have hbound : |γ * β - 1| * ‖grad (x n)‖ ≤ r := by
      have h1 := mul_lt_mul_of_pos_left hlt hne
      nlinarith [h1, hre]
    exact prop_1_contraction x y φ grad prox h γ β r hdf hh hg hlam hprox hgen n
      (le_trans (le_max_left _ _) hn) hbound
  · refine ⟨1, le_rfl, ?_⟩
    apply prop_1_iterate y h γ 1 hh hg ?_
    intro n hn
    have hbound : |γ * β - 1| * ‖grad (x n)‖ ≤ r := by
      rw [← heq]
      simpa using hr.le
    exact prop_1_contraction x y φ grad prox h γ β r hdf hh hg hlam hprox hgen n hn hbound
