import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.algo_2
import TheoremLib.Attouch_Peypouquet_Convergence_of_inertial_dynamics_and_proximal_algorithms_governed_by_maximally_monotone_operators_2018_correction.items.thm_4
/-! Remark 4.3: a positive power of decay beyond inverse square preserves
the conclusions of the perturbed RIPA convergence theorem. -/
private theorem perturbation_power_decay_estimates {H : Type*} [NormedAddCommGroup H]
    (f : ℕ → H) (C p : ℝ) (hp : 0 < p)
    (hdecay : ∀ k : ℕ, ‖f k‖ ≤ C / ((k + 1 : ℝ) ^ (2 + p))) :
    Summable (fun k : ℕ => (k:ℝ) * ‖f k‖) ∧ Summable (fun k : ℕ => (k:ℝ)^3 * ‖f k‖^2) ∧
      Filter.Tendsto (fun k : ℕ => (k:ℝ)^2 * ‖f k‖) Filter.atTop (nhds 0) := by
  have hC : 0 ≤ C := by
    have h := hdecay 0
    norm_num at h
    exact (norm_nonneg _).trans h
  have hmajor1 : Summable (fun k : ℕ => C / ((k + 1 : ℝ) ^ (1 + p))) := by
    have hs := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + p)
    have hs' := (summable_nat_add_iff 1).mpr hs
    simpa [Nat.cast_add_one, mul_div_assoc] using hs'.mul_left C
  have hf1 : Summable (fun k : ℕ => (k : ℝ) * ‖f k‖) := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Nat.cast_nonneg k) (norm_nonneg _)) ?_ hmajor1
    intro k
    let b : ℝ := (k : ℝ) + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hk : (k : ℝ) ≤ b := by dsimp [b]; linarith
    have hpow : b ^ (2 + p) = b * b ^ (1 + p) := by
      calc
        b ^ (2 + p) = b ^ (1 + (1 + p)) := by congr 1 <;> ring
        _ = b ^ (1 : ℝ) * b ^ (1 + p) := Real.rpow_add hb _ _
        _ = b * b ^ (1 + p) := by norm_num
    calc
      (k : ℝ) * ‖f k‖ ≤ (k : ℝ) * (C / (b ^ (2 + p))) :=
        mul_le_mul_of_nonneg_left (by simpa [b, Nat.cast_add_one] using hdecay k) (Nat.cast_nonneg k)
      _ ≤ b * (C / (b ^ (2 + p))) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = C / (b ^ (1 + p)) := by
        rw [hpow]
        field_simp [hb.ne']
      _ = C / ((k + 1 : ℝ) ^ (1 + p)) := by simp [b]
  have hmajor2 : Summable (fun k : ℕ => C ^ 2 / ((k + 1 : ℝ) ^ (1 + 2 * p))) := by
    have hs := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + 2 * p)
    have hs' := (summable_nat_add_iff 1).mpr hs
    simpa [Nat.cast_add_one, mul_div_assoc] using hs'.mul_left (C ^ 2)
  have hf2 : Summable (fun k : ℕ => (k : ℝ) ^ 3 * ‖f k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hmajor2
    intro k
    let b : ℝ := (k : ℝ) + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hk : (k : ℝ) ≤ b := by dsimp [b]; linarith
    have hk3 : (k : ℝ) ^ 3 ≤ b ^ 3 := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
    have hD : 0 ≤ C / (b ^ (2 + p)) := div_nonneg hC (by positivity)
    have hsq : ‖f k‖ ^ 2 ≤ (C / (b ^ (2 + p))) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hD).mpr (by simpa [b, Nat.cast_add_one] using hdecay k)
    have hpow : (b ^ (2 + p)) ^ 2 = b ^ (4 + 2 * p) := by
      calc
        (b ^ (2 + p)) ^ 2 = b ^ ((2 + p) * (2 : ℝ)) := by
          rw [← Real.rpow_mul_natCast hb.le]
          norm_num
        _ = b ^ (4 + 2 * p) := by congr 1 <;> ring
    have hpow' : b ^ (4 + 2 * p) = b ^ 3 * b ^ (1 + 2 * p) := by
      calc
        b ^ (4 + 2 * p) = b ^ (3 + (1 + 2 * p)) := by congr 1 <;> ring
        _ = b ^ (3 : ℝ) * b ^ (1 + 2 * p) := Real.rpow_add hb _ _
        _ = b ^ 3 * b ^ (1 + 2 * p) := by norm_num
    calc
      (k : ℝ) ^ 3 * ‖f k‖ ^ 2 ≤ (k : ℝ) ^ 3 * (C / (b ^ (2 + p))) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (k : ℝ) ^ 3 * (C ^ 2 / (b ^ (4 + 2 * p))) := by
        rw [div_pow, hpow]
      _ ≤ b ^ 3 * (C ^ 2 / (b ^ (4 + 2 * p))) :=
        mul_le_mul_of_nonneg_right hk3 (by positivity)
      _ = C ^ 2 / (b ^ (1 + 2 * p)) := by
        rw [hpow']
        field_simp [hb.ne']
      _ = C ^ 2 / ((k + 1 : ℝ) ^ (1 + 2 * p)) := by simp [b]
  have hmajorlim : Filter.Tendsto (fun k : ℕ => C / ((k + 1 : ℝ) ^ p)) Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop]
      intro n
      filter_upwards [Filter.eventually_ge_atTop n] with k hk
      omega
    have ht := (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.comp hadd)
    have ht' := ht.const_mul C
    have ht0 : Filter.Tendsto (fun x => C * ((fun x : ℝ => x ^ (-p)) ∘ Nat.cast ∘ fun k : ℕ => k + 1) x)
        Filter.atTop (nhds 0) := by simpa using ht'
    convert ht0 using 1
    ext k
    change C / ((k : ℝ) + 1) ^ p = C * ((↑(k + 1) : ℝ) ^ (-p))
    rw [Nat.cast_add_one, Real.rpow_neg (by positivity : 0 ≤ (k : ℝ) + 1)]
    ring
  have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * ‖f k‖) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun k => by positivity) (fun k => ?_) hmajorlim
    let b : ℝ := (k : ℝ) + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hk : (k : ℝ) ≤ b := by dsimp [b]; linarith
    have hk2 : (k : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
    have hpow : b ^ (2 + p) = b ^ 2 * b ^ p := by
      calc
        b ^ (2 + p) = b ^ (2 + p) := rfl
        _ = b ^ (2 : ℝ) * b ^ p := Real.rpow_add hb _ _
        _ = b ^ 2 * b ^ p := by norm_num
    calc
      (k : ℝ) ^ 2 * ‖f k‖ ≤ (k : ℝ) ^ 2 * (C / (b ^ (2 + p))) :=
        mul_le_mul_of_nonneg_left (by simpa [b, Nat.cast_add_one] using hdecay k) (by positivity)
      _ = (k : ℝ) ^ 2 * (C / (b ^ 2 * b ^ p)) := by rw [← hpow]
      _ ≤ b ^ 2 * (C / (b ^ 2 * b ^ p)) :=
        mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = C / (b ^ p) := by
        field_simp [hb.ne']
      _ = C / ((k + 1 : ℝ) ^ p) := by simp [b]
  exact ⟨hf1, hf2, hlim⟩

theorem perturbations_smaller_than_inverse_square_are_admissible {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone)
    (x y f : ℕ → H) (alpha epsilon s C p : ℝ)
    (hS : (zeroSet A).Nonempty) (halpha : 2 < alpha)
    (hepsilon : (2 + s) / (alpha - 2) < epsilon) (hp : 0 < p)
    (hdecay : ∀ k : ℕ, ‖f k‖ ≤ C / ((k + 1 : ℝ) ^ (2 + p)))
    (hripa : PerturbedRIPA A hA alpha x y f (fun k => 1 - alpha / (k : ℝ))
      (fun k => (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2) s) :
    let lambda : ℕ → ℝ := fun k =>
      (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2
    (∀ k : ℕ, ∀ hk : 1 ≤ k,
      let v := y k + s • f k
      v = x k + (1 - alpha / (k : ℝ)) • (x k - x (k - 1)) + s • f k ∧
      x (k + 1) = (lambda k / (lambda k + s)) • v +
        (s / (lambda k + s)) • A.resolventMap hA (lambda k + s)
          (hripa.parameter_pos k hk) v) ∧
    (∃ B : ℝ, ∀ k ≥ 1, ‖x (k + 1) - x k‖ ≤ B / (k : ℝ)) ∧
    Summable (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
    (∃ z ∈ zeroSet A,
      Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop (nhds (toWeakSpace ℝ H z)) ∧
      Filter.Tendsto (fun k => toWeakSpace ℝ H (y k)) Filter.atTop (nhds (toWeakSpace ℝ H z))) := by
  obtain ⟨hf1, hf2, _⟩ := perturbation_power_decay_estimates f C p hp hdecay
  dsimp only
  refine ⟨?_, perturbed_ripa_weak_convergence A hA x y f alpha epsilon s
    hS halpha hepsilon hf1 hf2 hripa⟩
  intro k hk
  constructor
  · rw [hripa.momentum k hk]
  · let lambda : ℝ := (1 + s / 2 + epsilon) * 2 * s * (k : ℝ) ^ 2 / alpha ^ 2
    have hpos : 0 < lambda + s := hripa.parameter_pos k hk
    have hcoeff : 1 - s / (lambda + s) = lambda / (lambda + s) := by
      field_simp [hpos.ne']
      ring
    change x (k + 1) = (lambda / (lambda + s)) • (y k + s • f k) +
      (s / (lambda + s)) • A.resolventMap hA (lambda + s) hpos (y k + s • f k)
    rw [hripa.update k hk]
    change _ - s • A.yosidaRegularization hA (lambda + s) hpos _ = _
    rw [SetValuedOperator.yosidaRegularization, smul_smul, ← div_eq_mul_inv, smul_sub,
      ← hcoeff, sub_smul, one_smul]
    abel
