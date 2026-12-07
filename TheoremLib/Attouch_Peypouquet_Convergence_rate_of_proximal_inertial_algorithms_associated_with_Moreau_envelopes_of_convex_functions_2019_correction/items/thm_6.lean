import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_2
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_5
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.lem_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1

open ERealFunction

private noncomputable def realInertialWLocal {H : Type*} [NormedAddCommGroup H]
    (F : ℕ → H → ℝ) (m : ℝ) (x : ℕ → H) (s : ℕ → ℝ) (k : ℕ) : ℝ :=
  F k (x k) - m + (2 * s k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2

private def extendedMoreauOfRealLocal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {l : ℝ} (D : MoreauData H f l) :
    ExtendedMoreauData H (fun x => (f x : EReal)) l where
  proper := D.proper
  lower_semicontinuous := continuous_coe_real_ereal.comp_lowerSemicontinuous
    D.lower_semicontinuous EReal.coe_strictMono.monotone
  convex := by
    intro x y a b ha hb hab
    simpa only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, smul_eq_mul] using
      D.convex.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  parameter_pos := D.parameter_pos
  prox := D.prox
  envelope := fun x => (D.envelope x : EReal)
  gradient := D.gradient
  envelope_eq := by
    intro z
    have hval (w : H) := D.prox_is_argmin z w
    have heq : D.envelope z = f (D.prox z) + (2 * l)⁻¹ * ‖z - D.prox z‖ ^ 2 := by
      rw [D.envelope_eq]
      apply le_antisymm
      · refine csInf_le ⟨f (D.prox z) + (2 * l)⁻¹ * ‖z - D.prox z‖ ^ 2, ?_⟩
          ⟨D.prox z, rfl⟩
        rintro _ ⟨v, rfl⟩
        exact hval v
      · refine le_csInf ⟨_, ⟨D.prox z, rfl⟩⟩ ?_
        rintro _ ⟨v, rfl⟩
        exact hval v
    rw [heq]
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨v, rfl⟩
      simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using hval v
    · simpa only [EReal.coe_add] using
        (sInf_le (Set.mem_range_self (D.prox z)) :
          sInf (Set.range (fun v : H => (f v : EReal) +
            ↑((2 * l)⁻¹ * ‖z - v‖ ^ 2))) ≤ _)
  prox_is_argmin := by
    intro z v
    simpa only [← EReal.coe_add, EReal.coe_le_coe_iff] using D.prox_is_argmin z v
  gradient_eq := D.gradient_eq

/-- A nonnegative antitone sequence which is not summable has no zero term. -/
private theorem ripa_delta_pos_of_not_summable_local (δ : ℕ → ℝ)
    (hδ0 : ∀ k, 0 ≤ δ k) (hanti : Antitone δ) (hns : ¬ Summable δ) :
    ∀ k, 0 < δ k := by
  intro k
  apply lt_of_le_of_ne (hδ0 k)
  intro hk
  apply hns
  apply summable_of_hasFiniteSupport
  refine (Set.finite_Iio k).subset ?_
  intro j hj
  rw [Function.mem_support] at hj
  simp only [Set.mem_Iio]
  by_contra hjk
  have hkj : k ≤ j := by omega
  have hle : δ j ≤ δ k := hanti hkj
  rw [← hk] at hle
  exact (hj (le_antisymm hle (hδ0 j))).elim

/-- The coefficient estimate controlling the corrected RIPA energy. -/
private theorem ripa_corrected_bracket_bound_local {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    |(1 / 3 : ℝ) * (1 - a ^ 2) * (1 - b ^ 2) * a +
        (1 - b ^ 2) * a - (1 - a ^ 2)| ≤
      2 * (1 - a) ^ 2 + 2 * (b - a) := by
  have ha1 : a ≤ 1 := le_trans hab hb1
  have hb0 : 0 ≤ b := le_trans ha0 hab
  have hA0 : 0 ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hB0 : 0 ≤ 1 - b ^ 2 := by
    nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
  have hBA : 1 - b ^ 2 ≤ 1 - a ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ b + a) (sub_nonneg.mpr hab)]
  have hA2 : 1 - a ^ 2 ≤ 2 * (1 - a) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hprod0 : 0 ≤ (1 - a ^ 2) * (1 - b ^ 2) * a := by positivity
  have hprod : (1 - a ^ 2) * (1 - b ^ 2) * a ≤ 4 * (1 - a) ^ 2 := by
    have hsq : (1 - a ^ 2) ^ 2 * a ≤ 4 * (1 - a) ^ 2 := by
      rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
      nlinarith [sq_nonneg (1 - a), mul_nonneg ha0 (sub_nonneg.mpr ha1)]
    have hpre : (1 - a ^ 2) * (1 - b ^ 2) * a ≤
        (1 - a ^ 2) * (1 - a ^ 2) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBA hA0) ha0
    calc
      (1 - a ^ 2) * (1 - b ^ 2) * a ≤ (1 - a ^ 2) * (1 - a ^ 2) * a := hpre
      _ = (1 - a ^ 2) ^ 2 * a := by ring
      _ ≤ 4 * (1 - a) ^ 2 := by
        exact hsq
  have hd0 : 0 ≤ (1 - a ^ 2) - (1 - b ^ 2) * a := by
    rw [show (1 - a ^ 2) - (1 - b ^ 2) * a =
      (1 - a ^ 2) * (1 - a) + (b ^ 2 - a ^ 2) * a by ring]
    have hba : 0 ≤ b ^ 2 - a ^ 2 := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]
      exact mul_nonneg (sub_nonneg.mpr hab) (by linarith)
    exact add_nonneg (mul_nonneg hA0 (sub_nonneg.mpr ha1)) (mul_nonneg hba ha0)
  have hd : (1 - a ^ 2) - (1 - b ^ 2) * a ≤
      2 * (1 - a) ^ 2 + 2 * (b - a) := by
    rw [show (1 - a ^ 2) - (1 - b ^ 2) * a =
      (1 - a ^ 2) * (1 - a) + (b ^ 2 - a ^ 2) * a by ring]
    have hfirst : (1 - a ^ 2) * (1 - a) ≤ 2 * (1 - a) ^ 2 := by
      convert mul_le_mul_of_nonneg_right hA2 (sub_nonneg.mpr ha1) using 1 <;> ring
    have hsecond : (b ^ 2 - a ^ 2) * a ≤ 2 * (b - a) := by
      rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) ha0]
    linarith
  apply abs_le.2
  constructor <;> nlinarith

/- Equation (28), isolated as a reusable scalar consequence of the two
   energy inequalities. -/
private theorem ripa_energy_to_28_local (α h W d : ℕ → ℝ) (s : ℝ) (hs : 0 < s)
    (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hmono : ∀ k, α k ≤ α (k + 1)) (h27 : ∀ k, 1 ≤ k →
      h (k + 1) - h k - α k * (h k - h (k - 1)) + s * W (k + 1) ≤
        d k + d (k + 1) / 2)
    (henergy : ∀ k, 1 ≤ k → W (k + 1) - W k ≤
      -(1 - α k ^ 2) / (2 * s) * d k)
    (hd : ∀ k, 0 ≤ d k) (k : ℕ) (hk : 1 ≤ k) :
    (1 - α (k + 1) ^ 2) *
        (h (k + 1) - h k - α k * (h k - h (k - 1))) +
      s * (1 - α (k + 1) ^ 2) * W (k + 1) ≤
        2 * s * (W k - W (k + 1)) + s * (W (k + 1) - W (k + 2)) := by
  have hsne : s ≠ 0 := ne_of_gt hs
  have hb0 : 0 ≤ 1 - α (k + 1) ^ 2 := by
    nlinarith [mul_nonneg (hα0 (k + 1)) (sub_nonneg.mpr (hα1 (k + 1)))]
  have hsqmono : α k ^ 2 ≤ α (k + 1) ^ 2 := by
    nlinarith [mul_nonneg (hα0 k) (sub_nonneg.mpr (hmono k)),
      mul_nonneg (hα0 (k + 1)) (sub_nonneg.mpr (hmono k))]
  have hble : 1 - α (k + 1) ^ 2 ≤ 1 - α k ^ 2 := by linarith
  have hmult := mul_le_mul_of_nonneg_left (h27 k hk) hb0
  have hdk : (1 - α (k + 1) ^ 2) * d k ≤ 2 * s * (W k - W (k + 1)) := by
    calc
      (1 - α (k + 1) ^ 2) * d k ≤ (1 - α k ^ 2) * d k :=
        mul_le_mul_of_nonneg_right hble (hd k)
      _ = -(2 * s) * (-(1 - α k ^ 2) / (2 * s) * d k) := by field_simp [hsne]
      _ ≤ -(2 * s) * (W (k + 1) - W k) :=
        mul_le_mul_of_nonpos_left (henergy k hk) (by linarith)
      _ = 2 * s * (W k - W (k + 1)) := by ring
  have hdnext : (1 - α (k + 1) ^ 2) * (d (k + 1) / 2) ≤
      s * (W (k + 1) - W (k + 2)) := by
    calc
      (1 - α (k + 1) ^ 2) * (d (k + 1) / 2) =
          -s * (-(1 - α (k + 1) ^ 2) / (2 * s) * d (k + 1)) := by
            field_simp [hsne]
      _ ≤ -s * (W (k + 2) - W (k + 1)) :=
        mul_le_mul_of_nonpos_left (henergy (k + 1) (by omega)) (by linarith)
      _ = s * (W (k + 1) - W (k + 2)) := by ring
  nlinarith [hmult, hdk, hdnext]

/- The averaging step from equation (28) to equation (30). -/
private theorem ripa_eq30_local (α h W What : ℕ → ℝ) (s : ℝ) (k : ℕ)
    (hWhat : ∀ j, What j = (2 / 3 : ℝ) * W j + (1 / 3 : ℝ) * W (j + 1))
    (hs : 0 ≤ s) (hcoef : 0 ≤ 1 - α (k + 1) ^ 2)
    (hWmono : W (k + 2) ≤ W (k + 1))
    (h28 :
      (1 - α (k + 1) ^ 2) *
          (h (k + 1) - h k - α k * (h k - h (k - 1))) +
        s * (1 - α (k + 1) ^ 2) * W (k + 1) ≤
          2 * s * (W k - W (k + 1)) + s * (W (k + 1) - W (k + 2))) :
    (1 - α (k + 1) ^ 2) *
        (h (k + 1) - h k - α k * (h k - h (k - 1))) +
      s * ((1 - α (k + 1) ^ 2) * What (k + 1) +
        3 * (What (k + 1) - What k)) ≤ 0 := by
  rw [hWhat k, hWhat (k + 1)]
  have hsucc : k + 1 + 1 = k + 2 := by omega
  rw [hsucc]
  have hWhat_le : (2 / 3 : ℝ) * W (k + 1) + (1 / 3 : ℝ) * W (k + 2) ≤
      W (k + 1) := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hWhat_le hcoef
  have hscaled' := mul_le_mul_of_nonneg_left hscaled hs
  nlinarith [h28, hscaled']

/- The purely algebraic corrected-energy form of (1.33).  Keeping this
   separate makes the later analytic estimates independent of the expansion
   of the correction term. -/
private theorem ripa_corrected_recurrence_local
    (α h What Wtilde : ℕ → ℝ) (s : ℝ) (k : ℕ) (hs : 0 < s)
    (hWtilde : ∀ j, Wtilde j = What j +
      ((1 - α (j + 1) ^ 2) * α j * (h j - h (j - 1))) / (3 * s))
    (h30 :
      (1 - α (k + 1) ^ 2) *
          (h (k + 1) - h k - α k * (h k - h (k - 1))) +
        s * ((1 - α (k + 1) ^ 2) * What (k + 1) +
          3 * (What (k + 1) - What k)) ≤ 0) :
    ((1 / 3 : ℝ) * (1 - α (k + 1) ^ 2)) * Wtilde (k + 1) +
        Wtilde (k + 1) - Wtilde k ≤
      (((1 / 3 : ℝ) * (1 - α (k + 1) ^ 2) *
          (1 - α (k + 2) ^ 2) * α (k + 1) +
        (1 - α (k + 2) ^ 2) * α (k + 1) -
          (1 - α (k + 1) ^ 2)) / (3 * s)) *
        (h (k + 1) - h k) := by
  rw [hWtilde k, hWtilde (k + 1)]
  have hs0 : 3 * s ≠ 0 := by positivity
  have hidx : k + 1 + 1 = k + 2 := by omega
  rw [hidx]
  simp only [Nat.add_sub_cancel]
  field_simp [hs0]
  ring_nf at h30 ⊢
  nlinarith [h30]

/-/ The finite-product estimate used to turn a positive scalar recurrence
   into an exponential bound. -/
private theorem ripa_product_exp_bound_local (A r : ℕ → ℝ) (K : ℕ)
    (hA : ∀ n, K ≤ n → 0 ≤ A n) (hr : ∀ j, K < j → 0 < r j)
    (hstep : ∀ j, K ≤ j → A (j + 1) * r (j + 1) ≤ A j) :
    ∀ n, K ≤ n →
      A n ≤ A K * Real.exp (-∑ j ∈ Finset.Icc (K + 1) n, Real.log (r j)) := by
  intro n hn
  have hprod : A n * ∏ j ∈ Finset.Icc (K + 1) n, r j ≤ A K := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
        rw [Finset.prod_Icc_succ_top (by omega) r]
        calc
          A (n + 1) * ((∏ j ∈ Finset.Icc (K + 1) n, r j) * r (n + 1)) =
              (A (n + 1) * r (n + 1)) * ∏ j ∈ Finset.Icc (K + 1) n, r j := by ring
          _ ≤ A n * ∏ j ∈ Finset.Icc (K + 1) n, r j :=
            mul_le_mul_of_nonneg_right (hstep n hn) (Finset.prod_nonneg fun j hj =>
              (hr j (by have hKj := (Finset.mem_Icc.mp hj).1; omega)).le)
          _ ≤ A K := ih
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc (K + 1) n, r j :=
    Finset.prod_pos fun j hj => hr j (by
      have hKj := (Finset.mem_Icc.mp hj).1
      omega)
  have hdiv : A n ≤ A K / (∏ j ∈ Finset.Icc (K + 1) n, r j) :=
    (le_div_iff₀ hprod_pos).mpr hprod
  have hprod_exp : (∏ j ∈ Finset.Icc (K + 1) n, r j) =
      Real.exp (∑ j ∈ Finset.Icc (K + 1) n, Real.log (r j)) := by
    rw [Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    exact (Real.exp_log (hr j (by
      have hKj := (Finset.mem_Icc.mp hj).1
      omega))).symm
  rw [hprod_exp] at hdiv
  calc
    A n ≤ A K / Real.exp (∑ j ∈ Finset.Icc (K + 1) n, Real.log (r j)) := hdiv
    _ = A K * Real.exp (-∑ j ∈ Finset.Icc (K + 1) n, Real.log (r j)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]

/-- Splitting a finite prefix into its fixed initial part and a tail interval. -/
private theorem ripa_sum_range_split_local (f : ℕ → ℝ) {K n : ℕ} (hKn : K ≤ n) :
    (∑ i ∈ Finset.range (n + 1), f i) =
      (∑ i ∈ Finset.range (K + 1), f i) + ∑ i ∈ Finset.Icc (K + 1) n, f i := by
  rw [← Finset.sum_range_add_sum_Ico f (Nat.succ_le_succ hKn)]
  simp only [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]

/-- Divergence of partial sums for a nonnegative nonsummable real sequence. -/
private theorem ripa_partial_sums_tendsto_atTop_local (f : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ f n) (hns : ¬ Summable f) :
    Filter.Tendsto (fun n => ∑ i ∈ Finset.range (n + 1), f i) Filter.atTop Filter.atTop := by
  have ht : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, f i) Filter.atTop Filter.atTop := by
    by_contra hnot
    exact hns ((summable_iff_not_tendsto_nat_atTop_of_nonneg hf).mpr hnot)
  simpa using ht.comp (Filter.tendsto_add_atTop_nat 1)

/-/ Nonnegative increments of a bounded monotone real sequence are summable. -/
private theorem ripa_alpha_increment_summable_local (α : ℕ → ℝ)
    (hmono : ∀ k, α k ≤ α (k + 1)) (hupper : ∀ k, α k ≤ 1) :
    Summable (fun k => α (k + 1) - α k) := by
  have hnonneg : ∀ k, 0 ≤ α (k + 1) - α k := fun k => sub_nonneg.mpr (hmono k)
  apply (summable_iff_not_tendsto_nat_atTop_of_nonneg hnonneg).2
  intro ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.tendsto_atTop.1 ht (2 - α 0))
  have htel : ∑ i ∈ Finset.range N, (α (i + 1) - α i) = α N - α 0 :=
    Finset.sum_range_sub α N
  have hbelow : ∑ i ∈ Finset.range N, (α (i + 1) - α i) ≤ 1 - α 0 := by
    rw [htel]
    linarith [hupper N]
  have habove := hN N le_rfl
  linarith

/-- A real-valued Moreau envelope is attained at its specified proximal point. -/
private theorem ripa_moreau_envelope_eq_prox_value_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : H → ℝ) (ell : ℝ)
    (Q : MoreauData H Φ ell) (z : H) :
    Q.envelope z = Φ (Q.prox z) + (2 * ell)⁻¹ * ‖z - Q.prox z‖ ^ 2 := by
  rw [Q.envelope_eq]
  apply le_antisymm
  · refine csInf_le ?_ ⟨Q.prox z, rfl⟩
    refine ⟨Φ (Q.prox z) + (2 * ell)⁻¹ * ‖z - Q.prox z‖ ^ 2, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact Q.prox_is_argmin z v
  · refine le_csInf ⟨_, ⟨Q.prox z, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact Q.prox_is_argmin z v

/-- A uniform, deliberately coarse, strong-minimum lower bound for a Moreau
envelope.  The weaker constant avoids any differentiability assumptions. -/
private theorem ripa_moreau_strong_lower_local {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : H → ℝ) (xstar : H)
    (β ell : ℝ) (hβ : 0 < β)
    (hstrong : ∀ v : H, Φ xstar + β / 2 * ‖v - xstar‖ ^ 2 ≤ Φ v)
    (Q : MoreauData H Φ ell) (z : H) :
    β / (4 * (1 + β * ell)) * ‖z - xstar‖ ^ 2 ≤ Q.envelope z - Φ xstar := by
  have hell : 0 < ell := Q.parameter_pos
  have hden : 0 < 4 * (1 + β * ell) := by positivity
  have hc : 0 ≤ β / (4 * (1 + β * ell)) := (div_nonneg hβ.le hden.le)
  let p := Q.prox z
  have htri : ‖z - xstar‖ ≤ ‖z - p‖ + ‖p - xstar‖ := by
    calc
      ‖z - xstar‖ = ‖(z - p) + (p - xstar)‖ := by congr 1 <;> module
      _ ≤ ‖z - p‖ + ‖p - xstar‖ := norm_add_le _ _
  have hsq : ‖z - xstar‖ ^ 2 ≤ 2 * (‖z - p‖ ^ 2 + ‖p - xstar‖ ^ 2) := by
    have hn0 : 0 ≤ ‖z - xstar‖ := norm_nonneg _
    have ha0 : 0 ≤ ‖z - p‖ := norm_nonneg _
    have hb0 : 0 ≤ ‖p - xstar‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖z - p‖ - ‖p - xstar‖)]
  have hca : 2 * (β / (4 * (1 + β * ell))) ≤ (2 * ell)⁻¹ := by
    rw [show (2 * ell)⁻¹ = 1 / (2 * ell) by ring]
    field_simp [ne_of_gt hell, ne_of_gt hden]
    nlinarith [mul_pos hβ hell]
  have hcb : 2 * (β / (4 * (1 + β * ell))) ≤ β / 2 := by
    field_simp [ne_of_gt hden]
    nlinarith [mul_pos hβ hell]
  have hquad : β / (4 * (1 + β * ell)) * ‖z - xstar‖ ^ 2 ≤
      (2 * ell)⁻¹ * ‖z - p‖ ^ 2 + β / 2 * ‖p - xstar‖ ^ 2 := by
    calc
      β / (4 * (1 + β * ell)) * ‖z - xstar‖ ^ 2 ≤
          β / (4 * (1 + β * ell)) * (2 * (‖z - p‖ ^ 2 + ‖p - xstar‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq hc
      _ ≤ (2 * ell)⁻¹ * ‖z - p‖ ^ 2 + β / 2 * ‖p - xstar‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hca (sq_nonneg ‖z - p‖),
          mul_le_mul_of_nonneg_right hcb (sq_nonneg ‖p - xstar‖)]
  have hp := hstrong p
  have henv := ripa_moreau_envelope_eq_prox_value_local Φ ell Q z
  dsimp [p] at hquad hp
  rw [henv]
  nlinarith

/-/ The distance correction in the averaged energy is controlled by the
   averaged energy itself.  This is independent of the underlying algorithm. -/
private theorem ripa_correction_abs_le_local (α h What : ℕ → ℝ) (s C : ℝ)
    (hs : 0 < s) (hα0 : ∀ k, 0 ≤ α k) (hα1 : ∀ k, α k ≤ 1)
    (hC0 : 0 ≤ C)
    (hfactor : ∀ k, 1 - α (k + 2) ^ 2 ≤ 2 * (1 - α (k + 1)))
    (hdiff : ∀ k, 1 ≤ k → |h (k + 1) - h k| ≤ 6 * s * C * What (k + 1))
    (hWhat0 : ∀ k, 0 ≤ What k) (j : ℕ) (hj : 2 ≤ j) :
    |((1 - α (j + 1) ^ 2) * α j * (h j - h (j - 1))) / (3 * s)| ≤
      4 * C * (1 - α j) * What j := by
  have hs3 : 0 < 3 * s := by positivity
  have ha0 : 0 ≤ α j := hα0 j
  have ha1 : α j ≤ 1 := hα1 j
  have hδ0 : 0 ≤ 1 - α j := sub_nonneg.mpr ha1
  have hfac : 1 - α (j + 1) ^ 2 ≤ 2 * (1 - α j) := by
    have hj1 : 1 ≤ j := by omega
    have hsub1 : j - 1 + 1 = j := Nat.sub_add_cancel hj1
    have hsub2 : j - 1 + 2 = j + 1 := by omega
    simpa [hsub1, hsub2] using hfactor (j - 1)
  have hfac0 : 0 ≤ 1 - α (j + 1) ^ 2 := by
    nlinarith [mul_nonneg (hα0 (j + 1)) (sub_nonneg.mpr (hα1 (j + 1)))]
  have hdiff' : |h j - h (j - 1)| ≤ 6 * s * C * What j := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hdiff (j - 1) (by omega)
  have hblock0 : 0 ≤ 6 * s * C * What j := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs.le) hC0) (hWhat0 j)
  rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hfac0, abs_of_nonneg ha0,
    abs_of_nonneg hs3.le]
  apply (div_le_iff₀ hs3).2
  calc
    (1 - α (j + 1) ^ 2) * α j * |h j - h (j - 1)| ≤
        (2 * (1 - α j)) * α j * (6 * s * C * What j) := by gcongr
    _ ≤ (2 * (1 - α j)) * (6 * s * C * What j) := by
      have hrest0 : 0 ≤ 2 * (1 - α j) := by positivity
      have hbound : α j * (6 * s * C * What j) ≤ 6 * s * C * What j := by
        nlinarith [mul_nonneg ha0 hblock0]
      nlinarith
    _ = (4 * C * (1 - α j) * What j) * (3 * s) := by ring

/-- A positive recurrence with summable losses gives an exponential rate. -/
private theorem ripa_log_rate_local (W A δ a e : ℕ → ℝ) (m : ℝ) (K : ℕ)
    (hW : ∀ k, 0 ≤ W k) (hA : ∀ k, K ≤ k → W k ≤ 3 * A k)
    (ha : ∀ k, 0 ≤ a k) (he : ∀ k, 0 ≤ e k)
    (hrec : ∀ k, K ≤ k → (1 + a (k + 1)) * A (k + 1) ≤ (1 + e (k + 1)) * A k)
    (err : ℕ → ℝ) (herr : Summable err) (herr0 : ∀ k, 0 ≤ err k)
    (hlog : ∀ k, K < k → m * δ k - err k ≤ a k - a k ^ 2 - e k) :
    Asymptotics.IsBigO Filter.atTop W
      (fun k => Real.exp (-m * ∑ i ∈ Finset.range (k + 1), δ i)) := by
  let r : ℕ → ℝ := fun k => (1 + a k) / (1 + e k)
  have hae (k : ℕ) : 0 < 1 + e k := by linarith [he k]
  have haa (k : ℕ) : 0 < 1 + a k := by linarith [ha k]
  have hlower (k : ℕ) (hk : K < k) : m * δ k - err k ≤ Real.log (r k) := by
    have hquad : a k - a k ^ 2 ≤ 1 - (1 + a k)⁻¹ := by
      rw [show 1 - (1 + a k)⁻¹ = a k / (1 + a k) by
        field_simp [(haa k).ne']; ring]
      exact (le_div_iff₀ (haa k)).2 (by nlinarith [pow_nonneg (ha k) 3])
    have hla := Real.one_sub_inv_le_log_of_pos (haa k)
    have hle := Real.log_le_sub_one_of_pos (hae k)
    dsimp [r]
    rw [Real.log_div (haa k).ne' (hae k).ne']
    linarith [hlog k hk]
  have hprod := ripa_product_exp_bound_local A r K
    (fun k hk => by linarith [hW k, hA k hk])
    (fun k _ => div_pos (haa k) (hae k))
    (fun k hk => by
      dsimp [r]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (hae _)).2
      simpa only [mul_comm] using hrec k hk)
  let B := m * (∑ i ∈ Finset.range (K + 1), δ i) + ∑' i, err i
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨3 * A K * Real.exp B, Filter.eventually_atTop.mpr ⟨K, ?_⟩⟩
  intro k hk
  have hsum := Finset.sum_le_sum
    (s := Finset.Icc (K + 1) k)
    (fun j hj => hlower j (by have := (Finset.mem_Icc.mp hj).1; omega))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have herror := herr.sum_le_tsum (Finset.Icc (K + 1) k) (fun i _ => herr0 i)
  have hexp : -(∑ j ∈ Finset.Icc (K + 1) k, Real.log (r j)) ≤
      B + (-m * ∑ i ∈ Finset.range (k + 1), δ i) := by
    dsimp [B]
    rw [ripa_sum_range_split_local δ hk]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (hW k), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_assoc (3 * A K), ← Real.exp_add]
  calc
    W k ≤ 3 * A k := hA k hk
    _ ≤ 3 * (A K * Real.exp (-(∑ j ∈ Finset.Icc (K + 1) k, Real.log (r j)))) := by
      exact mul_le_mul_of_nonneg_left (hprod k hk) (by norm_num)
    _ ≤ 3 * A K * Real.exp (B + (-m * ∑ i ∈ Finset.range (k + 1), δ i)) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      linarith [hA K le_rfl, hW K]

set_option maxHeartbeats 500000 in
/-- Strong-minimum convergence rates of Theorem 1.4.1. -/
theorem strong_minimum_ripa_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Φ : H → ℝ) (x y : ℕ → H) (xstar : H) (W : ℕ → ℝ)
    (α ρ μ t : ℕ → ℝ) (M : ∀ k, MoreauData H Φ (μ k))
    (L : ∀ k, MoreauData H Φ (ripaLambda ρ μ k))
    (MS : ∀ k, MoreauData H (L k).envelope (ripaS ρ μ k))
    (P : ∀ k, MoreauData H Φ (ripaLambda ρ μ k))
    (hA : RealStandingAssumptions H Φ α ρ μ)
    (hgen : RIPA x y α ρ μ (fun v => (Φ v : EReal)) (fun k _ => extendedMoreauOfRealLocal (M k)))
    (hαt : ∀ k, α k = (t k - 1) / t (k + 1))
    (hW : ∀ k, W k = realInertialWLocal (fun j => (L j).envelope) (sInf (Set.range Φ)) x (ripaS ρ μ) k)
    (hstrong : HasStrongMinimum Φ xstar) (halpha_unit : ∀ k, α k ∈ Set.Icc 0 1)
    (hK0 : HasK0 α) (hmono : Antitone (fun k => 1 - α k))
    (htend : Filter.Tendsto (fun k => 1 - α k) Filter.atTop (nhds 0))
    (hsum : ¬ Summable (fun k => 1 - α k)) (hmu_bdd : BddAbove (Set.range μ))
    (hconst : ∀ k, ripaS ρ μ k = ripaS ρ μ 0) :
    (Asymptotics.IsLittleO Filter.atTop (fun k => α (k + 1) - α k) (fun k => 1 - α k) →
      ∀ m : ℝ, 0 < m → m < 2/3 → Asymptotics.IsBigO Filter.atTop W
        (fun k => Real.exp (-m * ∑ i ∈ Finset.range (k + 1), (1 - α i)))) ∧
    (Summable (fun k => (1 - α k)^2) → Asymptotics.IsBigO Filter.atTop W
      (fun k => Real.exp (-(2/3 : ℝ) * ∑ i ∈ Finset.range (k + 1), (1 - α i)))) ∧
    (∀ q : ℕ → ℝ, Asymptotics.IsBigO Filter.atTop W q →
      Asymptotics.IsBigO Filter.atTop
        (fun k => (L k).envelope (x k) - sInf (Set.range Φ)) q ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k => Φ ((P k).prox (x k)) - sInf (Set.range Φ)) q ∧
      Asymptotics.IsBigO Filter.atTop (fun k => ‖(P k).prox (x k) - x k‖ ^ 2) q ∧
      Asymptotics.IsBigO Filter.atTop (fun k => ‖x k - xstar‖ ^ 2) q) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) ∧
    Filter.Tendsto (fun k => (P k).prox (x k)) Filter.atTop (nhds xstar) := by
  rcases hstrong with ⟨β, hβ, hstrongβ⟩
  have hmin : ∀ z : H, Φ xstar ≤ Φ z := by
    intro z
    have hz := hstrongβ z
    nlinarith [sq_nonneg ‖z - xstar‖]
  have hinf : sInf (Set.range Φ) = Φ xstar := by
    apply le_antisymm
    · exact csInf_le ⟨Φ xstar, by rintro _ ⟨z, rfl⟩; exact hmin z⟩ ⟨xstar, rfl⟩
    · exact le_csInf ⟨Φ xstar, ⟨xstar, rfl⟩⟩ (by rintro _ ⟨z, rfl⟩; exact hmin z)
  have hα0 : ∀ k, 0 ≤ α k := fun k => (halpha_unit k).1
  have hα1 : ∀ k, α k ≤ 1 := fun k => (halpha_unit k).2
  have hαmono : ∀ k, α k ≤ α (k + 1) := by
    intro k
    have hk := hmono (Nat.le_succ k)
    dsimp at hk
    linarith
  have hδpos : ∀ k, 0 < 1 - α k :=
    ripa_delta_pos_of_not_summable_local _ (fun k => sub_nonneg.mpr (hα1 k)) hmono hsum
  rcases hmu_bdd with ⟨Bμ, hμB⟩
  have hμ_upper : ∀ k, μ k ≤ Bμ := by
    intro k
    exact hμB ⟨k, rfl⟩
  let B : ℝ := max 1 Bμ
  have hB_one : 1 ≤ B := by simp [B]
  have hBμ : Bμ ≤ B := by simp [B]
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB_one
  have hlambda_upper : ∀ k, ripaLambda ρ μ k ≤ B := by
    intro k
    have hle_mu : ripaLambda ρ μ k ≤ μ k := by
      have hstep := (MS k).parameter_pos
      change 0 < ρ k * μ k at hstep
      change (1 - ρ k) * μ k ≤ μ k
      linarith
    exact hle_mu.trans ((hμ_upper k).trans hBμ)
  have henv_nonneg : ∀ k, 0 ≤ (L k).envelope (x k) - sInf (Set.range Φ) := by
    intro k
    rw [(L k).envelope_eq, hinf]
    apply sub_nonneg.mpr
    refine le_csInf ⟨Φ xstar + (2 * ripaLambda ρ μ k)⁻¹ * ‖x k - xstar‖ ^ 2,
      ⟨xstar, rfl⟩⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact (hmin v).trans (le_add_of_nonneg_right
      (mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (L k).parameter_pos)))
        (sq_nonneg _)))
  have hW_nonneg : ∀ k, 0 ≤ W k := by
    intro k
    rw [hW k, realInertialWLocal, hconst k]
    exact add_nonneg (henv_nonneg k)
      (mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (MS 0).parameter_pos)))
        (sq_nonneg _))
  have hgapW (k : ℕ) : (L k).envelope (x k) - sInf (Set.range Φ) ≤ W k := by
    rw [hW k, realInertialWLocal, hconst k]
    exact le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) (MS 0).parameter_pos.le)) (sq_nonneg _))
  let D : ℝ := 4 * (1 + β * B) / β
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hdist (k : ℕ) : ‖x k - xstar‖ ^ 2 ≤ D * W k := by
    have hmoreau := ripa_moreau_strong_lower_local Φ xstar β
      (ripaLambda ρ μ k) hβ hstrongβ (L k) (x k)
    have hdenL : 0 < 4 * (1 + β * ripaLambda ρ μ k) := by
      have := (L k).parameter_pos
      positivity
    have hdenB : 0 < 4 * (1 + β * B) := by positivity
    have hcoef : β / (4 * (1 + β * B)) ≤
        β / (4 * (1 + β * ripaLambda ρ μ k)) := by
      apply (div_le_div_iff_of_pos_left hβ hdenB hdenL).2
      nlinarith [hlambda_upper k]
    have hlow := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x k - xstar‖)).trans hmoreau
    rw [← hinf] at hlow
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans (hgapW k)) hDpos.le
    have hcancel : D * (β / (4 * (1 + β * B))) = 1 := by
      dsimp [D]
      field_simp [hβ.ne', hdenB.ne']
    simpa only [← mul_assoc, hcancel, one_mul] using hmul
  let f (v : H) : EReal := Φ v
  let LM (k : ℕ) (_ : 1 ≤ k) := extendedMoreauOfRealLocal (L k)
  let LMS (k : ℕ) (hk : 1 ≤ k) :
      ExtendedMoreauData H (LM k hk).envelope (ripaS ρ μ k) :=
    extendedMoreauOfRealLocal (MS k)
  have hA' : StandingAssumptions H f α ρ μ := by
    refine ⟨?_, ?_, hA.proper, ?_, hA.alpha_mem, hA.k0, hA.rho_mem, hA.mu_pos,
      hA.lambda_mono, hA.s_mono, hA.lambda_pos, hA.s_pos⟩
    · exact (extendedMoreauOfRealLocal (L 1)).convex
    · exact (extendedMoreauOfRealLocal (L 1)).lower_semicontinuous
    · exact ⟨xstar, fun v => EReal.coe_le_coe_iff.mpr (hmin v)⟩
  have hmin' (v : H) : f xstar ≤ f v := EReal.coe_le_coe_iff.mpr (hmin v)
  have hinf' : sInf (Set.range f) = (Φ xstar : EReal) :=
    le_antisymm (sInf_le ⟨xstar, rfl⟩) (le_sInf (by rintro _ ⟨v, rfl⟩; exact hmin' v))
  have henv' (k : ℕ) (hk : 1 ≤ k) (z : H) :
      moreauEnvelope f ⟨ripaLambda ρ μ k, hA'.lambda_pos k hk⟩ z = (↑((L k).envelope z) : EReal) := by
    change _ = (LM k hk).envelope z
    rw [(LM k hk).envelope_eq, moreauEnvelope_apply, one_div]
    rfl
  have hW' (k : ℕ) (hk : 1 ≤ k) : inertialW hA' x k hk = W k := by
    rw [hW k, realInertialWLocal, inertialW, hinf]
    change (moreauEnvelope f ⟨ripaLambda ρ μ k, hA'.lambda_pos k hk⟩ (x k)).toReal -
      (sInf (Set.range f)).toReal + _ = _
    rw [henv' k hk, hinf', EReal.toReal_coe, EReal.toReal_coe]
  have hdescent :=
    (ripa_energy_inequalities x y α ρ μ f xstar hA' hmin' _ LM LMS hgen).2.1
  have hW_mono : ∀ k, 1 ≤ k → W (k + 1) ≤ W k := by
    intro k hk
    have hd := hdescent k hk
    rw [hW' (k + 1) (by omega), hW' k hk, hconst k] at hd
    have hfac : 0 ≤ 1 - α k ^ 2 := by
      nlinarith [mul_nonneg (hα0 k) (sub_nonneg.mpr (hα1 k))]
    have hden : 0 < 2 * ripaS ρ μ 0 := mul_pos (by norm_num) (MS 0).parameter_pos
    have hterm : 0 ≤ (1 - α k ^ 2) / (2 * ripaS ρ μ 0) *
        ‖x k - x (k - 1)‖ ^ 2 := by
      exact mul_nonneg (div_nonneg hfac hden.le) (sq_nonneg _)
    rw [show -(1 - α k ^ 2) / (2 * ripaS ρ μ 0) * ‖x k - x (k - 1)‖ ^ 2 =
      -((1 - α k ^ 2) / (2 * ripaS ρ μ 0) * ‖x k - x (k - 1)‖ ^ 2) by ring] at hd
    nlinarith
  have h27 : ∀ k, 1 ≤ k →
      ‖x (k + 1) - xstar‖ ^ 2 / 2 - ‖x k - xstar‖ ^ 2 / 2 -
          α k * (‖x k - xstar‖ ^ 2 / 2 - ‖x (k - 1) - xstar‖ ^ 2 / 2) +
          ripaS ρ μ 0 * W (k + 1) ≤
        ‖x k - x (k - 1)‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 / 2 := by
    intro k hk
    have hd := (ripa_distance_identity x y α ρ μ f xstar hA' _ LM LMS hgen k hk).2 hmin'
    change _ ≤ _ - ripaS ρ μ k *
      (((↑((L k).envelope (x (k + 1))) : EReal)).toReal - (sInf (Set.range f)).toReal) at hd
    rw [hconst k, hinf', EReal.toReal_coe, EReal.toReal_coe, ← hinf] at hd
    have hcoeff : (α k ^ 2 + α k) / 2 ≤ 1 := by
      nlinarith [mul_nonneg (hα0 k) (sub_nonneg.mpr (hα1 k))]
    have hkin : (α k ^ 2 + α k) / 2 * ‖x k - x (k - 1)‖ ^ 2 ≤
        ‖x k - x (k - 1)‖ ^ 2 := by
      simpa [mul_comm] using
        (mul_le_of_le_one_right (sq_nonneg ‖x k - x (k - 1)‖) hcoeff)
    have henvmono : (L (k + 1)).envelope (x (k + 1)) ≤ (L k).envelope (x (k + 1)) := by
      rw [(L k).envelope_eq, (L (k + 1)).envelope_eq]
      let f : H → ℝ := fun v => Φ v +
        (2 * ripaLambda ρ μ (k + 1))⁻¹ * ‖x (k + 1) - v‖ ^ 2
      have hb : BddBelow (Set.range f) := by
        refine ⟨f ((L (k + 1)).prox (x (k + 1))), ?_⟩
        rintro _ ⟨v, rfl⟩
        exact (L (k + 1)).prox_is_argmin _ _
      refine le_csInf ⟨Φ (x (k + 1)) +
          (2 * ripaLambda ρ μ k)⁻¹ * ‖x (k + 1) - x (k + 1)‖ ^ 2,
          ⟨x (k + 1), rfl⟩⟩ ?_
      rintro _ ⟨v, rfl⟩
      have hinv : (2 * ripaLambda ρ μ (k + 1))⁻¹ ≤
          (2 * ripaLambda ρ μ k)⁻¹ := by
        rw [show (2 * ripaLambda ρ μ (k + 1))⁻¹ = 1 / (2 * ripaLambda ρ μ (k + 1)) by ring,
          show (2 * ripaLambda ρ μ k)⁻¹ = 1 / (2 * ripaLambda ρ μ k) by ring]
        apply one_div_le_one_div_of_le
        · exact mul_pos (by norm_num) (L k).parameter_pos
        · have hk' : k ∈ Set.Ici (1 : ℕ) := hk
          have hsuc : k + 1 ∈ Set.Ici (1 : ℕ) := show 1 ≤ k + 1 by omega
          have hle : ripaLambda ρ μ k ≤ ripaLambda ρ μ (k + 1) :=
            hA.lambda_mono hk' hsuc (Nat.le_succ k)
          exact mul_le_mul_of_nonneg_left hle (by norm_num)
      apply (csInf_le hb ⟨v, rfl⟩).trans
      change Φ v + (2 * ripaLambda ρ μ (k + 1))⁻¹ * ‖x (k + 1) - v‖ ^ 2 ≤
        Φ v + (2 * ripaLambda ρ μ k)⁻¹ * ‖x (k + 1) - v‖ ^ 2
      simpa [add_comm] using add_le_add_left
        (mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖x (k + 1) - v‖)) (Φ v)
    have hs : 0 < ripaS ρ μ 0 := (MS 0).parameter_pos
    have henv : -ripaS ρ μ 0 * ((L k).envelope (x (k + 1)) - sInf (Set.range Φ)) ≤
        -ripaS ρ μ 0 * ((L (k + 1)).envelope (x (k + 1)) - sInf (Set.range Φ)) := by
      nlinarith
    have henergy : ripaS ρ μ 0 * W (k + 1) =
        ripaS ρ μ 0 * ((L (k + 1)).envelope (x (k + 1)) - sInf (Set.range Φ)) +
          ‖x k - x (k + 1)‖ ^ 2 / 2 := by
      have hks : ripaS ρ μ (k + 1) = ripaS ρ μ 0 := hconst (k + 1)
      rw [hW (k + 1), realInertialWLocal, hks, Nat.add_sub_cancel]
      field_simp [ne_of_gt hs]
    rw [norm_sub_rev] at henergy
    nlinarith
  let s : ℝ := ripaS ρ μ 0
  let h : ℕ → ℝ := fun j => ‖x j - xstar‖ ^ 2 / 2
  let d : ℕ → ℝ := fun j => ‖x j - x (j - 1)‖ ^ 2
  let What : ℕ → ℝ := fun j => (2 / 3 : ℝ) * W j + (1 / 3 : ℝ) * W (j + 1)
  let Wtilde : ℕ → ℝ := fun j => What j +
    ((1 - α (j + 1) ^ 2) * α j * (h j - h (j - 1))) / (3 * s)
  have hs : 0 < s := (MS 0).parameter_pos
  have hd : ∀ j, 0 ≤ d j := fun j => sq_nonneg _
  have h27' : ∀ j, 1 ≤ j →
      h (j + 1) - h j - α j * (h j - h (j - 1)) + s * W (j + 1) ≤
        d j + d (j + 1) / 2 := by
    intro j hj
    simpa [h, d, s] using h27 j hj
  have henergy : ∀ j, 1 ≤ j → W (j + 1) - W j ≤
      -(1 - α j ^ 2) / (2 * s) * d j := by
    intro j hj
    have hj' := hdescent j hj
    rw [hW' (j + 1) (by omega), hW' j hj, hconst j] at hj'
    simpa [s, d] using hj'
  have h28 : ∀ j, 1 ≤ j →
      (1 - α (j + 1) ^ 2) *
          (h (j + 1) - h j - α j * (h j - h (j - 1))) +
        s * (1 - α (j + 1) ^ 2) * W (j + 1) ≤
          2 * s * (W j - W (j + 1)) + s * (W (j + 1) - W (j + 2)) := by
    intro j hj
    exact ripa_energy_to_28_local α h W d s hs hα0 hα1 hαmono h27' henergy hd j hj
  have hWhat : ∀ j, What j = (2 / 3 : ℝ) * W j + (1 / 3 : ℝ) * W (j + 1) :=
    fun j => rfl
  have h30 : ∀ j, 1 ≤ j →
      (1 - α (j + 1) ^ 2) *
          (h (j + 1) - h j - α j * (h j - h (j - 1))) +
        s * ((1 - α (j + 1) ^ 2) * What (j + 1) +
          3 * (What (j + 1) - What j)) ≤ 0 := by
    intro j hj
    apply ripa_eq30_local α h W What s j hWhat hs.le
    · nlinarith [mul_nonneg (hα0 (j + 1)) (sub_nonneg.mpr (hα1 (j + 1)))]
    · exact hW_mono (j + 1) (by omega)
    · exact h28 j hj
  have hWtilde : ∀ j, Wtilde j = What j +
      ((1 - α (j + 1) ^ 2) * α j * (h j - h (j - 1))) / (3 * s) := fun j => rfl
  have hcorrected : ∀ j, 1 ≤ j →
      ((1 / 3 : ℝ) * (1 - α (j + 1) ^ 2)) * Wtilde (j + 1) +
          Wtilde (j + 1) - Wtilde j ≤
        (((1 / 3 : ℝ) * (1 - α (j + 1) ^ 2) *
            (1 - α (j + 2) ^ 2) * α (j + 1) +
          (1 - α (j + 2) ^ 2) * α (j + 1) -
            (1 - α (j + 1) ^ 2)) / (3 * s)) *
          (h (j + 1) - h j) := by
    intro j hj
    exact ripa_corrected_recurrence_local α h What Wtilde s j hs hWtilde (h30 j hj)
  have hdW (k : ℕ) : d k ≤ 2 * s * W k := by
    have hpart : (2 * s)⁻¹ * d k ≤ W k := by
      rw [hW k, realInertialWLocal, hconst k]
      dsimp [d, s]
      rw [norm_sub_rev]
      exact le_add_of_nonneg_left (henv_nonneg k)
    have hmul := mul_le_mul_of_nonneg_left hpart (show 0 ≤ 2 * s by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (show 2 * s ≠ 0 by positivity), one_mul] at hmul
    exact hmul
  have hdiff (k : ℕ) : |h (k + 1) - h k| ≤ (D / 2 + 2 * s) * W (k + 1) := by
    let u := x (k + 1) - xstar
    let v := x (k + 1) - x k
    have huv : x k - xstar = u - v := by dsimp [u, v]; abel
    have hdv : ‖v‖ ^ 2 = d (k + 1) := by simp [d, v]
    have hin : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm _ _
    have hdist' : ‖u‖ ^ 2 ≤ D * W (k + 1) := hdist _
    have hd' : ‖v‖ ^ 2 ≤ 2 * s * W (k + 1) := by rw [hdv]; exact hdW _
    change |‖u‖ ^ 2 / 2 - ‖x k - xstar‖ ^ 2 / 2| ≤ _
    rw [huv, norm_sub_sq_real u v, abs_le]
    have hleft := (abs_le.mp hin).1
    have hright := (abs_le.mp hin).2
    constructor <;> nlinarith only [hleft, hright, hdist', hd',
      sq_nonneg (‖u‖ - ‖v‖), sq_nonneg ‖v‖]
  have hWhat0 (k : ℕ) : 0 ≤ What k := by
    rw [hWhat]
    linarith [hW_nonneg k, hW_nonneg (k + 1)]
  have hWhatW (k : ℕ) : (2 / 3 : ℝ) * W k ≤ What k := by
    rw [hWhat]
    linarith [hW_nonneg (k + 1)]
  let δ : ℕ → ℝ := fun k => 1 - α k
  let Δ : ℕ → ℝ := fun k => α (k + 1) - α k
  have hδ0 (k : ℕ) : 0 ≤ δ k := (hδpos k).le
  have hΔ0 (k : ℕ) : 0 ≤ Δ k := sub_nonneg.mpr (hαmono k)
  let C : ℝ := (D / 2 + 2 * s) / (4 * s)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hfactor (k : ℕ) : 1 - α (k + 2) ^ 2 ≤ 2 * δ (k + 1) := by
    dsimp [δ]
    nlinarith [sq_nonneg (1 - α (k + 2)), hαmono (k + 1)]
  have hcorr (k : ℕ) (hk : 2 ≤ k) :
      |Wtilde k - What k| ≤ 4 * C * δ k * What k := by
    rw [hWtilde, add_sub_cancel_left]
    apply ripa_correction_abs_le_local α h What s C hs hα0 hα1 hC0 hfactor
      _ hWhat0 k hk
    intro j _
    refine (hdiff j).trans ?_
    have hcoef : 6 * s * C = (D / 2 + 2 * s) * (3 / 2) := by
      dsimp [C]
      field_simp [hs.ne']
      <;> ring
    rw [hcoef, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hWhatW (j + 1)]
  have htail : ∀ᶠ k in Filter.atTop, 4 * C * δ k ≤ 1 / 2 := by
    have ht : Filter.Tendsto (fun k => 4 * C * δ k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 4 * C)).mul htend
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (fun _ hk => hk.le)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp htail
  have hcompare (k : ℕ) (hk : max 2 K₀ ≤ k) : W k ≤ 3 * Wtilde k := by
    have hhalf := mul_le_mul_of_nonneg_right (hK₀ k (by omega)) (hWhat0 k)
    have hneg := (abs_le.mp (hcorr k (by omega))).1
    linarith [hWhatW k]
  let a : ℕ → ℝ := fun k => (1 - α k ^ 2) / 3
  let J : ℝ := 2 * (D / 2 + 2 * s) / s
  have hJ0 : 0 ≤ J := by dsimp [J]; positivity
  let e : ℕ → ℝ := fun k => J * (δ k ^ 2 + Δ k)
  have ha0 (k : ℕ) : 0 ≤ a k := by
    dsimp [a]
    nlinarith [mul_nonneg (hα0 k) (sub_nonneg.mpr (hα1 k))]
  have he0 (k : ℕ) : 0 ≤ e k :=
    mul_nonneg hJ0 (add_nonneg (sq_nonneg _) (hΔ0 k))
  have hrec (k : ℕ) (hk : max 2 K₀ ≤ k) :
      (1 + a (k + 1)) * Wtilde (k + 1) ≤ (1 + e (k + 1)) * Wtilde k := by
    let b : ℝ := (1 / 3 : ℝ) * (1 - α (k + 1) ^ 2) *
      (1 - α (k + 2) ^ 2) * α (k + 1) + (1 - α (k + 2) ^ 2) * α (k + 1) -
      (1 - α (k + 1) ^ 2)
    have hb : |b| ≤ 2 * δ (k + 1) ^ 2 + 2 * Δ (k + 1) :=
      ripa_corrected_bracket_bound_local (hα0 _) (hαmono _) (hα1 _)
    have hD : 0 ≤ D / 2 + 2 * s := by positivity
    have hden : 0 < 3 * s := by positivity
    have hbound : b / (3 * s) * (h (k + 1) - h k) ≤ e (k + 1) * Wtilde k := by
      calc
        _ ≤ |b / (3 * s) * (h (k + 1) - h k)| := le_abs_self _
        _ = |b| / (3 * s) * |h (k + 1) - h k| := by
          rw [abs_mul, abs_div, abs_of_pos hden]
        _ ≤ (2 * δ (k + 1) ^ 2 + 2 * Δ (k + 1)) / (3 * s) *
              ((D / 2 + 2 * s) * W (k + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right hb hden.le) (hdiff k)
            (abs_nonneg _) (div_nonneg ((abs_nonneg _).trans hb) hden.le)
        _ ≤ (2 * δ (k + 1) ^ 2 + 2 * Δ (k + 1)) / (3 * s) *
              ((D / 2 + 2 * s) * (3 * Wtilde k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((hW_mono k (by omega)).trans (hcompare k hk)) hD)
            (div_nonneg ((abs_nonneg _).trans hb) hden.le)
        _ = e (k + 1) * Wtilde k := by
          dsimp [e, J]
          ring
    have hstep := hcorrected k (by omega)
    change _ ≤ b / (3 * s) * (h (k + 1) - h k) at hstep
    dsimp [a]
    linarith [hstep.trans hbound]
  have ha_eq (k : ℕ) : a k = (2 / 3 : ℝ) * δ k - δ k ^ 2 / 3 := by
    dsimp [a, δ]
    ring
  have ha_sq (k : ℕ) : a k ^ 2 ≤ δ k ^ 2 := by
    have hle : a k ≤ δ k := by rw [ha_eq]; nlinarith [sq_nonneg (δ k), hδ0 k]
    exact (sq_le_sq₀ (ha0 k) (hδ0 k)).mpr hle
  have hΔsum : Summable Δ := ripa_alpha_increment_summable_local α hαmono hα1
  have hstrict (m : ℝ) (hm : m < 2 / 3) :
      Asymptotics.IsBigO Filter.atTop W
        (fun k => Real.exp (-m * ∑ i ∈ Finset.range (k + 1), δ i)) := by
    have hsmall : ∀ᶠ k in Filter.atTop, (2 + J) * δ k ≤ 2 / 3 - m := by
      have ht : Filter.Tendsto (fun k => (2 + J) * δ k) Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := 2 + J)).mul htend
      exact (ht.eventually (gt_mem_nhds (sub_pos.mpr hm))).mono (fun _ hk => hk.le)
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hsmall
    apply ripa_log_rate_local W Wtilde δ a e m (max (max 2 K₀) K₁)
      hW_nonneg (fun k hk => hcompare k (by omega)) ha0 he0
      (fun k hk => hrec k (by omega)) (fun k => J * Δ k)
      (hΔsum.mul_left J) (fun k => mul_nonneg hJ0 (hΔ0 k))
    intro k hk
    have hmul := mul_le_mul_of_nonneg_right (hK₁ k (by omega)) (hδ0 k)
    have ha' := ha_eq k
    dsimp [e]
    nlinarith [ha_sq k, sq_nonneg (δ k)]
  have hendpoint (hsq : Summable (fun k => δ k ^ 2)) :
      Asymptotics.IsBigO Filter.atTop W
        (fun k => Real.exp (-(2 / 3 : ℝ) * ∑ i ∈ Finset.range (k + 1), δ i)) := by
    apply ripa_log_rate_local W Wtilde δ a e (2 / 3) (max 2 K₀)
      hW_nonneg hcompare ha0 he0 hrec (fun k => (2 + J) * δ k ^ 2 + J * Δ k)
      ((hsq.mul_left (2 + J)).add (hΔsum.mul_left J))
      (fun k => add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg hJ0 (hΔ0 k)))
    intro k _
    have ha' := ha_eq k
    dsimp [e]
    nlinarith [ha_sq k, sq_nonneg (δ k)]
  have hrates : ∀ q : ℕ → ℝ, Asymptotics.IsBigO Filter.atTop W q →
      Asymptotics.IsBigO Filter.atTop
        (fun k => (L k).envelope (x k) - sInf (Set.range Φ)) q ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k => Φ ((P k).prox (x k)) - sInf (Set.range Φ)) q ∧
      Asymptotics.IsBigO Filter.atTop (fun k => ‖(P k).prox (x k) - x k‖ ^ 2) q ∧
      Asymptotics.IsBigO Filter.atTop (fun k => ‖x k - xstar‖ ^ 2) q := by
    intro q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases Asymptotics.isBigO_iff.mp hq with ⟨C, hC⟩
      refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono ?_⟩
      intro k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (henv_nonneg k)]
      have hkin : 0 ≤ (2 * ripaS ρ μ 0)⁻¹ *
          ‖x (k - 1) - x k‖ ^ 2 := by
        exact mul_nonneg (le_of_lt (inv_pos.mpr
          (mul_pos (by norm_num) (MS 0).parameter_pos))) (sq_nonneg _)
      have hgap : (L k).envelope (x k) - sInf (Set.range Φ) ≤ W k := by
        rw [hW k, realInertialWLocal, hconst k]
        linarith
      have hk' : W k ≤ C * ‖q k‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg k)] using hk
      exact hgap.trans hk'
    · rcases Asymptotics.isBigO_iff.mp hq with ⟨C, hC⟩
      refine Asymptotics.isBigO_iff.mpr ⟨C, hC.mono ?_⟩
      intro k hk
      have hPenv : (P k).envelope (x k) = (L k).envelope (x k) := by
        rw [(P k).envelope_eq, (L k).envelope_eq]
      have hform := ripa_moreau_envelope_eq_prox_value_local Φ
        (ripaLambda ρ μ k) (P k) (x k)
      have hquad : 0 ≤ (2 * ripaLambda ρ μ k)⁻¹ *
          ‖x k - (P k).prox (x k)‖ ^ 2 := by
        exact mul_nonneg (le_of_lt (inv_pos.mpr
          (mul_pos (by norm_num) (L k).parameter_pos))) (sq_nonneg _)
      have hgap : Φ ((P k).prox (x k)) - sInf (Set.range Φ) ≤ W k := by
        rw [hPenv] at hform
        have hLgap : (L k).envelope (x k) - sInf (Set.range Φ) ≤ W k := by
          rw [hW k, realInertialWLocal, hconst k]
          have hkin : 0 ≤ (2 * ripaS ρ μ 0)⁻¹ *
              ‖x (k - 1) - x k‖ ^ 2 := by
            exact mul_nonneg (le_of_lt (inv_pos.mpr
              (mul_pos (by norm_num) (MS 0).parameter_pos))) (sq_nonneg _)
          linarith
        nlinarith only [hform, hquad, hLgap]
      have hnonneg : 0 ≤ Φ ((P k).prox (x k)) - sInf (Set.range Φ) := by
        rw [hinf]
        exact sub_nonneg.mpr (hmin _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      have hk' : W k ≤ C * ‖q k‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg k)] using hk
      exact hgap.trans hk'
    · rcases Asymptotics.isBigO_iff.mp hq with ⟨C, hC⟩
      refine Asymptotics.isBigO_iff.mpr ⟨(2 * B) * C, hC.mono ?_⟩
      intro k hk
      have hPenv : (P k).envelope (x k) = (L k).envelope (x k) := by
        rw [(P k).envelope_eq, (L k).envelope_eq]
      have hform := ripa_moreau_envelope_eq_prox_value_local Φ
        (ripaLambda ρ μ k) (P k) (x k)
      have hquad : 0 ≤ (2 * ripaLambda ρ μ k)⁻¹ *
          ‖x k - (P k).prox (x k)‖ ^ 2 := by
        exact mul_nonneg (le_of_lt (inv_pos.mpr
          (mul_pos (by norm_num) (L k).parameter_pos))) (sq_nonneg _)
      have hval : 0 ≤ Φ ((P k).prox (x k)) - sInf (Set.range Φ) := by
        rw [hinf]
        exact sub_nonneg.mpr (hmin _)
      have hLgap : (L k).envelope (x k) - sInf (Set.range Φ) ≤ W k := by
        rw [hW k, realInertialWLocal, hconst k]
        exact le_add_of_nonneg_right (mul_nonneg (le_of_lt (inv_pos.mpr
          (mul_pos (by norm_num) (MS 0).parameter_pos))) (sq_nonneg _))
      have hscaled : (2 * ripaLambda ρ μ k)⁻¹ *
          ‖x k - (P k).prox (x k)‖ ^ 2 ≤ W k := by
        rw [hPenv] at hform
        nlinarith only [hform, hval, hLgap]
      have hlpos : 0 < ripaLambda ρ μ k := (L k).parameter_pos
      have hres : ‖x k - (P k).prox (x k)‖ ^ 2 ≤ 2 * B * W k := by
        have hmul := mul_le_mul_of_nonneg_left hscaled
          (show 0 ≤ 2 * ripaLambda ρ μ k from (mul_pos (by norm_num) hlpos).le)
        have hcoef : 2 * ripaLambda ρ μ k ≤ 2 * B := by
          gcongr
          exact hlambda_upper k
        have hW0 := hW_nonneg k
        rw [show (2 * ripaLambda ρ μ k) *
            ((2 * ripaLambda ρ μ k)⁻¹ * ‖x k - (P k).prox (x k)‖ ^ 2) =
            ‖x k - (P k).prox (x k)‖ ^ 2 by
              field_simp [ne_of_gt hlpos]] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right hcoef hW0)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_sub_rev]
      have hk' : W k ≤ C * ‖q k‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg k)] using hk
      calc
        ‖x k - (P k).prox (x k)‖ ^ 2 ≤ 2 * B * W k := hres
        _ ≤ 2 * B * (C * ‖q k‖) :=
          mul_le_mul_of_nonneg_left hk' (by positivity)
        _ = (2 * B) * C * ‖q k‖ := by ring
    · rcases Asymptotics.isBigO_iff.mp hq with ⟨C, hC⟩
      refine Asymptotics.isBigO_iff.mpr ⟨D * C, hC.mono ?_⟩
      intro k hk
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hk' : W k ≤ C * ‖q k‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hW_nonneg k)] using hk
      calc
        ‖x k - xstar‖ ^ 2 ≤ D * W k := hdist k
        _ ≤ D * (C * ‖q k‖) := mul_le_mul_of_nonneg_left hk' hDpos.le
        _ = (D * C) * ‖q k‖ := by ring
  let q : ℕ → ℝ := fun k => Real.exp (-(1 / 3 : ℝ) * ∑ i ∈ Finset.range (k + 1), δ i)
  have hq := hstrict (1 / 3) (by norm_num)
  have hpref := ripa_partial_sums_tendsto_atTop_local δ hδ0 hsum
  have hq0 : Filter.Tendsto q Filter.atTop (nhds 0) := by
    have hpos : (0 : ℝ) < 1 / 3 := by norm_num
    simpa only [q, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hpref.const_mul_atTop hpos)
  have hnorm (z : ℕ → H) (hz : Asymptotics.IsBigO Filter.atTop
      (fun k => ‖z k‖ ^ 2) q) : Filter.Tendsto (fun k => ‖z k‖) Filter.atTop (nhds 0) := by
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hz
    have hupper : Filter.Tendsto (fun k => c * q k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := c)).mul hq0
    have hbound : ∀ᶠ k in Filter.atTop, ‖z k‖ ^ 2 ≤ c * q k := by
      filter_upwards [hc] with k hk
      simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖z k‖),
        abs_of_pos (Real.exp_pos _), q] using hk
    have hzero : Filter.Tendsto (fun k => ‖z k‖ ^ 2) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun k => sq_nonneg ‖z k‖) hbound
    simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hzero.sqrt
  obtain ⟨_, _, hprox, hx⟩ := hrates q hq
  have hx0 := hnorm (fun k => x k - xstar) hx
  have hprox0 := hnorm (fun k => (P k).prox (x k) - x k) hprox
  refine ⟨fun _ m _ hm => hstrict m hm, hendpoint, hrates, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_eq_norm] using hx0)
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    have hupper : Filter.Tendsto
        (fun k => ‖(P k).prox (x k) - x k‖ + ‖x k - xstar‖) Filter.atTop (nhds 0) := by
      simpa using hprox0.add hx0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k => norm_nonneg _) (fun k => by
        simpa only [dist_eq_norm] using dist_triangle ((P k).prox (x k)) (x k) xstar)
