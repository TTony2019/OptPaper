import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.algo_3
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_lem_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.def_1
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_4
import TheoremLib.Attouch_Chbani_Riahi_Fast_proximal_methods_via_time_scaling_of_damped_inertial_dynamics_2019_correction.items.ext_def_1

/-! Bridges from the extended-real subgradient formulation to the real-valued
energy used in the perturbed estimate. -/

private theorem finite_value_of_extended_subgradient_perturbed {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : H → EReal)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    {y ξ : H} (hξ : ξ ∈ extendedConvexSubdifferential Φ hΦ y) :
    Φ y ≠ ⊤ ∧ Φ y ≠ ⊥ := by
  constructor
  · rcases hΦ.1.2 with ⟨u, hu⟩
    rw [ERealFunction.mem_dom_iff] at hu
    intro hy
    have hsub := hξ u
    change Φ u ≥ Φ y + (inner ℝ ξ (u - y) : EReal) at hsub
    rw [hy] at hsub
    simp at hsub
    exact hu.ne hsub
  · exact hΦ.1.1 y

private theorem ereal_subgradient_toReal_perturbed {A B : EReal} {r : ℝ}
    (hA : A ≠ ⊤ ∧ A ≠ ⊥) (hB : B ≠ ⊤ ∧ B ≠ ⊥)
    (h : B + (r : EReal) ≤ A) : r ≤ EReal.toReal A - EReal.toReal B := by
  have hleftbot : B + (r : EReal) ≠ ⊥ := by
    exact EReal.add_ne_bot_iff.mpr ⟨hB.2, EReal.coe_ne_bot r⟩
  have hreal := EReal.toReal_le_toReal h hleftbot hA.1
  rw [EReal.toReal_add hB.1 hB.2 (EReal.coe_ne_top r) (EReal.coe_ne_bot r),
    show EReal.toReal (r : EReal) = r by simp] at hreal
  linarith

/-! The change of variables used in the paper does not lose the weighted
summability assumption.  Keeping this scalar estimate separate makes the
index-zero convention explicit. -/
private theorem summable_weighted_forcing_of_summable_error {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (α : ℝ) (e : ℕ → H)
    (he : Summable (fun k : ℕ => (k : ℝ) * ‖e k‖)) :
    Summable (fun k : ℕ => (k : ℝ) * ‖if k = 0 then (0 : H) else
      (((k : ℝ) + α - 1) / (k : ℝ)) • e k‖) := by
  let C : ℝ := 1 + |α - 1|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hbound : ∀ k : ℕ,
      0 ≤ (k : ℝ) * ‖if k = 0 then (0 : H) else
        (((k : ℝ) + α - 1) / (k : ℝ)) • e k‖ ∧
      (k : ℝ) * ‖if k = 0 then (0 : H) else
        (((k : ℝ) + α - 1) / (k : ℝ)) • e k‖ ≤
        C * ((k : ℝ) * ‖e k‖) := by
    intro k
    by_cases hk : k = 0
    · subst k
      simp
    · have hkpos : 0 < (k : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hk
      have hk0 : (k : ℝ) ≠ 0 := ne_of_gt hkpos
      have habs : |(k : ℝ) + α - 1| ≤ C * (k : ℝ) := by
        rw [show (k : ℝ) + α - 1 = (k : ℝ) + (α - 1) by ring]
        calc
          |(k : ℝ) + (α - 1)| ≤ |(k : ℝ)| + |α - 1| := abs_add_le _ _
          _ = (k : ℝ) + |α - 1| := by rw [abs_of_pos hkpos]
          _ ≤ C * (k : ℝ) := by
            dsimp [C]
            have hkone : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
            nlinarith [abs_nonneg (α - 1)]
      constructor
      · positivity
      · rw [if_neg hk, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos hkpos]
        have hmul := mul_le_mul_of_nonneg_right habs (norm_nonneg (e k))
        field_simp [hk0]
        nlinarith
  exact (he.mul_left C).of_nonneg_of_le (fun k => (hbound k).1)
    (fun k => (hbound k).2)

/-! A shifted form of Lemma A.4.  Keeping the shift here avoids repeatedly
unfolding the `K + n` bookkeeping in the energy argument below. -/
private theorem forced_velocity_bound {H : Type*} [NormedAddCommGroup H]
    (K : ℕ) (E : ℕ → ℝ) (v : ℕ → H) (q : ℕ → ℝ)
    (hE : ∀ j, K ≤ j → 0 ≤ E j) (hq : ∀ k, 0 ≤ q k)
    (hsq : Summable q)
    (hstep : ∀ k, K ≤ k → E (k + 1) - E k ≤ q k * ‖v (k + 1)‖)
    (hkin : ∀ j, K ≤ j → (1 / 2 : ℝ) * ‖v j‖ ^ 2 ≤ E j) :
    ∃ C, 0 ≤ C ∧ ∀ j, K ≤ j → ‖v j‖ ≤ C := by
  let A : ℕ → ℝ := fun n => ‖v (K + n)‖
  let B : ℕ → ℝ := fun j => if j = 0 then 0 else 2 * q (K + j - 1)
  let c : ℝ := Real.sqrt (2 * E K)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hA : ∀ n, 0 ≤ A n := fun n => norm_nonneg _
  have hB : ∀ j, 0 ≤ B j := by
    intro j
    by_cases hj : j = 0
    · simp [B, hj]
    · simp only [B, if_neg hj]
      exact mul_nonneg (by norm_num) (hq _)
  have hBsum : Summable B := by
    have hshiftq : Summable (fun n : ℕ => q (n + K)) :=
      (summable_nat_add_iff K).mpr hsq
    have hshiftq' : Summable (fun n : ℕ => q (K + n)) := by
      simpa [Nat.add_comm] using hshiftq
    have htail : Summable (fun n : ℕ => B (n + 1)) := by
      simpa [B, Nat.add_assoc, Nat.add_sub_cancel] using hshiftq'.mul_left 2
    exact (summable_nat_add_iff (f := B) 1).mp htail
  have htel : ∀ n : ℕ,
      E (K + n) - E K ≤ ∑ i ∈ Finset.range n, q (K + i) * ‖v (K + i + 1)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs' : E (K + (n + 1)) - E (K + n) ≤
          q (K + n) * ‖v (K + n + 1)‖ := by
        simpa [Nat.add_assoc] using hstep (K + n) (Nat.le_add_right K n)
      calc
        E (K + (n + 1)) - E K =
            (E (K + (n + 1)) - E (K + n)) + (E (K + n) - E K) := by ring
        _ ≤ q (K + n) * ‖v (K + n + 1)‖ +
            ∑ i ∈ Finset.range n, q (K + i) * ‖v (K + i + 1)‖ :=
          add_le_add hs' ih
        _ = ∑ i ∈ Finset.range (n + 1), q (K + i) * ‖v (K + i + 1)‖ := by
          rw [Finset.sum_range_succ]
          ring
  have hrec : ∀ n, A n ^ 2 ≤ c ^ 2 + ∑ j ∈ Finset.Icc 1 n, B j * A j := by
    intro n
    have hk : K ≤ K + n := Nat.le_add_right _ _
    have hkin' := hkin (K + n) hk
    have ht := htel n
    have hcSq : c ^ 2 = 2 * E K := by
      dsimp [c]
      rw [Real.sq_sqrt]
      exact mul_nonneg (by norm_num) (hE K le_rfl)
    have hsum :
        ∑ i ∈ Finset.range n, (2 * q (K + i)) * ‖v (K + i + 1)‖ =
          ∑ j ∈ Finset.Icc 1 n, B j * A j := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Icc]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        change i₁ + 1 = i₂ + 1 at heq
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j - 1, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · change (j - 1) + 1 = j
          omega
      · intro i hi
        simp [B, A, Nat.add_assoc, Nat.add_sub_cancel]
    dsimp [A]
    have ht' : E (K + n) ≤ E K +
        ∑ i ∈ Finset.range n, q (K + i) * ‖v (K + i + 1)‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)
    have hmul' : 2 * E (K + n) ≤ 2 * E K +
        ∑ i ∈ Finset.range n, (2 * q (K + i)) * ‖v (K + i + 1)‖ := by
      calc
        2 * E (K + n) ≤ 2 * (E K + ∑ i ∈ Finset.range n,
            q (K + i) * ‖v (K + i + 1)‖) := hmul
        _ = 2 * E K + 2 * ∑ i ∈ Finset.range n,
            q (K + i) * ‖v (K + i + 1)‖ := by ring
        _ = 2 * E K + ∑ i ∈ Finset.range n,
            (2 * q (K + i)) * ‖v (K + i + 1)‖ := by
          rw [Finset.mul_sum]
          apply congrArg (fun t : ℝ => 2 * E K + t)
          apply Finset.sum_congr rfl
          intro i hi
          ring
    have hvSq : ‖v (K + n)‖ ^ 2 ≤ 2 * E K +
        ∑ i ∈ Finset.range n, (2 * q (K + i)) * ‖v (K + i + 1)‖ := by
      nlinarith [hkin', hmul']
    calc
      ‖v (K + n)‖ ^ 2 ≤ 2 * E K +
          ∑ i ∈ Finset.range n, (2 * q (K + i)) * ‖v (K + i + 1)‖ := hvSq
      _ = c ^ 2 + ∑ j ∈ Finset.Icc 1 n, B j * ‖v (K + j)‖ := by
        rw [← hcSq, hsum]
  have hG := discrete_gronwall_A4 A B c hc hA hB hBsum hrec
  refine ⟨c + ∑' j, B j, add_nonneg hc (tsum_nonneg hB), ?_⟩
  intro j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  simpa [A] using hG n

/-! A strict lower bound on the energy coefficient upgrades the already
summable coefficient-gap product to the corresponding weighted gap. -/
private theorem summable_strict_gamma_weighted_gap (L : ℕ) (c : ℝ)
    (β Γ gap : ℕ → ℝ) (hc : 0 < c) (hβ : ∀ k, 0 < β k)
    (hgap : ∀ k, L ≤ k → 0 ≤ gap (k + 1))
    (hstrict : ∀ k, L ≤ k → c * ((k : ℝ) * β k) ≤ Γ k)
    (hs : Summable (fun k => Γ k * gap (k + 1))) :
    Summable (fun k : ℕ => (k : ℝ) * β k * gap (k + 1)) := by
  have hshift : Summable (fun i : ℕ => Γ (L + i) * gap (L + i + 1)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff L).mpr hs
  have hmajor : Summable (fun i : ℕ => c⁻¹ *
      (Γ (L + i) * gap (L + i + 1))) := hshift.mul_left _
  have hnonneg : ∀ i : ℕ, 0 ≤ ((L + i : ℕ) : ℝ) * β (L + i) * gap (L + i + 1) := by
    intro i
    exact mul_nonneg
      (mul_nonneg (by positivity) (le_of_lt (hβ _)))
      (hgap _ (Nat.le_add_right _ _))
  have hle : ∀ i : ℕ, ((L + i : ℕ) : ℝ) * β (L + i) * gap (L + i + 1) ≤
      c⁻¹ * (Γ (L + i) * gap (L + i + 1)) := by
    intro i
    have hprod := mul_le_mul_of_nonneg_right
      (hstrict (L + i) (Nat.le_add_right _ _))
      (hgap (L + i) (Nat.le_add_right _ _))
    have hrewrite : ((L + i : ℕ) : ℝ) * β (L + i) * gap (L + i + 1) =
        c⁻¹ * ((c * (((L + i : ℕ) : ℝ) * β (L + i))) * gap (L + i + 1)) := by
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hc.le)
  have htail := Summable.of_nonneg_of_le hnonneg hle hmajor
  apply (summable_nat_add_iff L).mp
  simpa [Nat.add_comm] using htail

/-! Finite tails are used by the perturbed summation-by-parts argument.  This
identity deliberately stays finite: passing to an infinite tail requires the
separate analytic tail estimate. -/
private theorem finite_tail_sub_succ {H : Type*} [AddCommGroup H]
    (g : ℕ → H) (k N : ℕ) (hkN : k < N) :
    (∑ j ∈ Finset.Ico k N, g j) - (∑ j ∈ Finset.Ico (k + 1) N, g j) = g k := by
  rw [Finset.sum_Ico_eq_sub _ (Nat.le_of_lt hkN),
    Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hkN), Finset.sum_range_succ]
  abel

/-! Absolutely summable forcing admits a tail primitive.  Absolute
summability is essential here: vector summability alone does not bound the
norm of a tail in an infinite-dimensional Hilbert space. -/
private theorem summable_vector_tail_succ {H : Type*} [NormedAddCommGroup H]
    [CompleteSpace H] (r : ℕ → H) (hr : Summable (fun k => ‖r k‖)) :
    ∃ T : ℕ → H, (∀ k, T k - T (k + 1) = r k) ∧
      (∀ k, ‖T k‖ ≤ ∑' j, ‖r j‖) ∧ Filter.Tendsto T Filter.atTop (nhds 0) := by
  let T : ℕ → H := fun k => ∑' j, r (j + k)
  have hr' : Summable r := hr.of_norm
  have hshift : ∀ k : ℕ, Summable (fun j => r (j + k)) := by
    intro k
    exact (summable_nat_add_iff k).mpr hr'
  have hdecomp : ∀ k : ℕ, r k + T (k + 1) = T k := by
    intro k
    simpa [T, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (hshift k).tsum_eq_zero_add.symm
  refine ⟨T, ?_, ?_, ?_⟩
  · intro k
    rw [← hdecomp k]
    abel
  · intro k
    have hnormshift : Summable (fun j => ‖r (j + k)‖) := by
      exact (summable_nat_add_iff k).mpr hr
    calc
      ‖T k‖ ≤ ∑' j, ‖r (j + k)‖ := by
        exact norm_tsum_le_tsum_norm hnormshift
      _ ≤ ∑' j, ‖r j‖ := by
        rw [← hr.sum_add_tsum_nat_add k]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · have hsum : Filter.Tendsto (fun k => ∑ j ∈ Finset.range k, r j) Filter.atTop
        (nhds (∑' j, r j)) := hr'.hasSum.tendsto_sum_nat
    have hT_eq : ∀ k : ℕ, T k = (∑' j, r j) - ∑ j ∈ Finset.range k, r j := by
      intro k
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm]
      simpa [T, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hr'.sum_add_tsum_nat_add k
    have hconst : Filter.Tendsto (fun _ : ℕ => ∑' j, r j) Filter.atTop
        (nhds (∑' j, r j)) := tendsto_const_nhds
    have hsub := hconst.sub hsum
    have hsub0 : Filter.Tendsto
        (fun k => (∑' j, r j) - ∑ j ∈ Finset.range k, r j) Filter.atTop
        (nhds 0) := by
      simpa using hsub
    exact hsub0.congr fun k => (hT_eq k).symm

/-! A one-sided summable increment bound is enough for convergence of a
nonnegative scalar energy.  This is kept local because the corresponding
Theorem 3.4 helper is private to that item. -/
private theorem one_sided_increment_tendsto_perturbed (A omega : ℕ → ℝ)
    (hA : ∀ k, 0 ≤ A k) (homega : Summable omega)
    (hstep : ∀ k, A (k + 1) - A k ≤ omega k) :
    ∃ c : ℝ, Filter.Tendsto A Filter.atTop (nhds c) := by
  let B : ℕ → ℝ := fun k => A k - ∑ i ∈ Finset.range k, omega i
  have hBanti : Antitone B := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [B]
    rw [Finset.sum_range_succ]
    linarith [hstep k]
  have homegaabs : Summable (fun i : ℕ => |omega i|) := by
    simpa only [Real.norm_eq_abs] using homega.norm
  have hbound : BddBelow (Set.range B) := by
    refine ⟨-∑' i, |omega i|, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp [B]
    have hsum : |∑ i ∈ Finset.range k, omega i| ≤ ∑' i, |omega i| := by
      calc
        |∑ i ∈ Finset.range k, omega i| ≤ ∑ i ∈ Finset.range k, |omega i| := by
          simpa only [Real.norm_eq_abs] using (norm_sum_le (s := Finset.range k) omega)
        _ ≤ ∑' i, |omega i| := homegaabs.sum_le_tsum _ (fun i _ => abs_nonneg _)
    have hsum' : ∑ i ∈ Finset.range k, omega i ≤ ∑' i, |omega i| :=
      (abs_le.mp hsum).2
    linarith [hA k]
  have hBlim : Filter.Tendsto B Filter.atTop (nhds (⨅ k, B k)) :=
    tendsto_atTop_ciInf hBanti hbound
  have hsumlim : Filter.Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, omega i)
      Filter.atTop (nhds (∑' i, omega i)) := homega.hasSum.tendsto_sum_nat
  refine ⟨(⨅ k, B k) + ∑' i, omega i, ?_⟩
  exact (hBlim.add hsumlim).congr (fun k => by dsimp [B]; ring)

/-! Shifting the retained weighted-gap summability does not require the
unperturbed trajectory equation.  This is the scalar shift used in the
little-o tail argument below. -/
private theorem shifted_gap_summability_perturbed (alpha : ℝ) (beta gap : ℕ → ℝ)
    (hbeta_pos : ∀ k, 0 < beta k)
    (hord : ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      beta (k + 1) ≤ (k : ℝ) * ((k : ℝ) + alpha - 1) /
        ((k + 1 : ℕ) : ℝ)^2 * beta k)
    (hsum : Summable (fun k : ℕ => (k : ℝ) * beta k * gap (k + 1))) :
    Summable (fun k : ℕ => (k : ℝ) * beta k * gap k) := by
  rcases hord with ⟨k0, hk0⟩
  let s : ℕ → ℝ := fun j => (j : ℝ) * beta j * gap (j + 1)
  let t : ℕ → ℝ := fun j => (j : ℝ) * beta j * gap j
  have hs : Summable s := by simpa [s] using hsum
  let K : ℕ := max 1 k0
  have hKone : 1 ≤ K := le_max_left _ _
  let C : ℝ := 1 + |alpha - 2|
  have hratio : ∀ j : ℕ, K ≤ j →
      0 ≤ ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ∧
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤ C := by
    intro j hj
    have hjone : 1 ≤ j := hKone.trans hj
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hjone
    have hpr : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    have hden : 0 < (j : ℝ) * beta j := mul_pos hjr (hbeta_pos j)
    have hnum : 0 < ((j + 1 : ℕ) : ℝ) * beta (j + 1) :=
      mul_pos hpr (hbeta_pos (j + 1))
    have hmul : ((j + 1 : ℕ) : ℝ) * beta (j + 1) ≤
        ((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
          ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) ≤
            ((j + 1 : ℕ) : ℝ) *
              ((j : ℝ) * ((j : ℝ) + alpha - 1) /
                ((j + 1 : ℕ) : ℝ) ^ 2 * beta j) :=
          mul_le_mul_of_nonneg_left
            (hk0 j ((le_max_right 1 k0).trans hj)) hpr.le
        _ = ((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
              ((j + 1 : ℕ) : ℝ) := by field_simp
    have hratio' : ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤
        ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) := by
      calc
        ((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j) ≤
            (((j : ℝ) * ((j : ℝ) + alpha - 1) * beta j) /
              ((j + 1 : ℕ) : ℝ)) / ((j : ℝ) * beta j) :=
          div_le_div_of_nonneg_right hmul hden.le
        _ = ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) := by
          field_simp [ne_of_gt (hbeta_pos j)]
    have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      push_cast
      ring
    have hC : ((j : ℝ) + alpha - 1) / ((j + 1 : ℕ) : ℝ) ≤ C := by
      apply (div_le_iff₀ hpr).2
      dsimp [C]
      rw [hcast]
      nlinarith [le_abs_self (alpha - 2),
        mul_nonneg (abs_nonneg (alpha - 2)) (show 0 ≤ (j : ℝ) from hjr.le)]
    exact ⟨div_nonneg hnum.le hden.le, hratio'.trans hC⟩
  have hbound : ∀ i : ℕ, ‖t (K + i + 1)‖ ≤ C * ‖s (K + i)‖ := by
    intro i
    let j := K + i
    have hj : K ≤ j := Nat.le_add_right _ _
    rcases hratio j hj with ⟨hrnonneg, hrle⟩
    have hjr : 0 < (j : ℝ) := by exact_mod_cast hKone.trans hj
    have hrewrite : t (j + 1) =
        (((j + 1 : ℕ) : ℝ) * beta (j + 1) / ((j : ℝ) * beta j)) * s j := by
      dsimp [t, s]
      field_simp [ne_of_gt (mul_pos hjr (hbeta_pos j)), ne_of_gt (hbeta_pos j)]
    change ‖t (j + 1)‖ ≤ C * ‖s j‖
    rw [hrewrite, norm_mul, Real.norm_of_nonneg hrnonneg]
    exact mul_le_mul_of_nonneg_right hrle (norm_nonneg _)
  have hsTail : Summable (fun i : ℕ => ‖s (K + i)‖) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hs.norm
  have hmajor : Summable (fun i : ℕ => C * ‖s (K + i)‖) := hsTail.mul_left C
  have htTail : Summable (fun i : ℕ => t (K + i + 1)) :=
    hmajor.of_norm_bounded hbound
  have htTail' : Summable (fun i : ℕ => t (i + (K + 1))) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htTail
  have ht : Summable t := (summable_nat_add_iff (K + 1)).mp htTail'
  simpa [t] using ht

/-! Once a nonnegative value energy has a limit, summability of its
one-power weighted version forces that limit to vanish. -/
private theorem tail_limit_zero_of_summable_weighted_perturbed {A : ℕ → ℝ}
    {K : ℕ} {c : ℝ} (hK : 1 ≤ K) (hA_nonneg : ∀ i, 0 ≤ A (K + i))
    (hlim : Filter.Tendsto (fun i => A (K + i)) Filter.atTop (nhds c))
    (hweighted : Summable (fun i => A (K + i) / ((K + i : ℕ) : ℝ))) : c = 0 := by
  have hc0 : 0 ≤ c := ge_of_tendsto hlim (by
    filter_upwards with i
    exact hA_nonneg i)
  by_contra hne
  have hc : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
  have hevent : ∀ᶠ i : ℕ in Filter.atTop, c / 2 ≤ A (K + i) := by
    have hnear : ∀ᶠ i : ℕ in Filter.atTop, A (K + i) ∈ Set.Ioi (c / 2) :=
      hlim (Ioi_mem_nhds (by linarith))
    filter_upwards [hnear] with i hi
    exact le_of_lt hi
  have hmajor : ∀ᶠ i : ℕ in Filter.atTop,
      (c / 2) / ((K + i : ℕ) : ℝ) ≤ A (K + i) / ((K + i : ℕ) : ℝ) := by
    filter_upwards [hevent] with i hi
    have hki : 0 < ((K + i : ℕ) : ℝ) := by
      have : 0 < K + i := by omega
      exact_mod_cast this
    exact div_le_div_of_nonneg_right hi hki.le
  have hscaled : Summable (fun i : ℕ => (c / 2) / ((K + i : ℕ) : ℝ)) :=
    Summable.of_norm_bounded_eventually_nat hweighted (by
      filter_upwards [hmajor] with i hi
      rw [Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      exact hi)
  have hharmonic : Summable (fun i : ℕ => 1 / ((K + i : ℕ) : ℝ)) := by
    have hscale := hscaled.mul_left (c / 2)⁻¹
    convert hscale using 1
    ext i
    field_simp [ne_of_gt (by linarith : 0 < c / 2)]
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff K).mp (by
    simpa [Nat.cast_add, add_comm] using hharmonic))

/-! The finite integration-by-parts identity for the summable forcing tail. -/
private theorem perturbed_tail_summation_by_parts {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u T r : ℕ → H)
    (hT : ∀ k, T k - T (k + 1) = r k) (K N : ℕ) (hKN : K ≤ N) :
    (∑ k ∈ Finset.Ico K N, inner ℝ (u (k + 1) - u k) (T (k + 1))) =
      inner ℝ (u N) (T N) - inner ℝ (u K) (T K) +
        ∑ k ∈ Finset.Ico K N, inner ℝ (u k) (r k) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ N hKN ih =>
    rw [Finset.sum_Ico_succ_top hKN]
    rw [Finset.sum_Ico_succ_top hKN]
    rw [ih]
    rw [inner_sub_left]
    have hendpoint : inner ℝ (u N) (T N) - inner ℝ (u N) (T (N + 1)) =
        inner ℝ (u N) (r N) := by
      rw [← inner_sub_right, hT N]
    linarith [hendpoint]

set_option maxHeartbeats 1600000 in
/-- The second energy includes the kinetic factor `k (k - 1)`, which cancels
the previous-velocity term in the perturbed recurrence. -/
private theorem perturbed_weighted_gap_little_o {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : ℕ) (α : ℝ) (β gap : ℕ → ℝ) (x ξ g : ℕ → H) (z : H) (C : ℝ)
    (hKtwo : 2 ≤ K) (hαpos : 0 < α - 1) (hβpos : ∀ k, 0 < β k)
    (hgap_tail : ∀ k : ℕ, 0 < k → 0 ≤ gap (k + 1))
    (hgap_tail' : ∀ j : ℕ, K ≤ j → 0 ≤ gap j)
    (hΓ_nonneg : ∀ k : ℕ, K ≤ k →
      0 ≤ (k : ℝ) * ((k : ℝ) + α - 1) * β k - ((k + 1 : ℕ) : ℝ)^2 * β (k + 1))
    (hsubx : ∀ k : ℕ, 1 < k →
      inner ℝ (ξ k) (x k - x (k + 1)) ≤ gap k - gap (k + 1))
    (hweighted_gap : Summable (fun k : ℕ => (k : ℝ) * β k * gap (k + 1)))
    (hweighted_gap_same_index : Summable (fun k : ℕ => (k : ℝ) * β k * gap k))
    (hC : 0 ≤ C) :
    let v : ℕ → H := fun j =>
      (α - 1) • (x j - z) + ((j : ℝ) - 1) • (x j - x (j - 1))
    let q : ℕ → ℝ := fun k => ‖(k : ℝ) • g k‖
    (∀ k : ℕ, 0 < k → v (k + 1) - v k = -((k : ℝ) * β k) • ξ k + (k : ℝ) • g k) →
    (∀ j : ℕ, K ≤ j → ‖v j‖ ≤ C) →
    Summable q →
    IsLittleOAtTop (fun k => gap (k + 1))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
  intro v q hvel hvelC hq_summable
  have hq_nonneg (k : ℕ) : 0 ≤ q k := norm_nonneg _
  let M : ℝ := max ‖x K - z‖ (C / (α - 1))
  have hCM : C ≤ (α - 1) * M := by
    have h := (div_le_iff₀ hαpos).mp (le_max_right ‖x K - z‖ (C / (α - 1)))
    simpa [mul_comm] using h
  have hxbound (j : ℕ) (hj : K ≤ j) : ‖x j - z‖ ≤ M := by
    induction j, hj using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ j hj ih =>
      have hp : 0 < (j : ℝ) + (α - 1) :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hαpos
      have hvec : ((j : ℝ) + (α - 1)) • (x (j + 1) - z) =
          (j : ℝ) • (x j - z) + v (j + 1) := by
        dsimp [v]
        norm_num [Nat.cast_add, Nat.cast_one] <;> module
      have htri := norm_add_le ((j : ℝ) • (x j - z)) (v (j + 1))
      rw [← hvec, norm_smul, norm_smul, Real.norm_of_nonneg hp.le,
        Real.norm_of_nonneg (Nat.cast_nonneg _)] at htri
      have h := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) j)
      have hin := hvelC (j + 1) (by omega)
      apply (mul_le_mul_iff_of_pos_left hp).mp
      linarith only [htri, h, hin, hCM]
  let w : ℕ → H := fun k => x k - x (k - 1)
  let d : ℕ → H := fun k => x (k + 1) - 2 • x k + x (k - 1)
  have hdifference (k : ℕ) : d k = w (k + 1) - w k := by
    dsimp [d, w]
    module
  have hnormdiff (k : ℕ) :
      (1 / 2 : ℝ) * ‖w (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖w k‖ ^ 2 =
        -(1 / 2 : ℝ) * ‖d k‖ ^ 2 + inner ℝ (d k) (w (k + 1)) := by
    rw [hdifference k, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (w k) (w (k + 1))]
    ring
  have hcross (k : ℕ) :
      2 * inner ℝ (w (k + 1)) (w k) =
        ‖w (k + 1)‖ ^ 2 + ‖w k‖ ^ 2 - ‖d k‖ ^ 2 := by
    rw [hdifference k, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (w k) (w (k + 1))]
    ring
  let B : ℝ := C + (α - 1) * M
  have hwbound (k : ℕ) (hk : K ≤ k) : (k : ℝ) * ‖w (k + 1)‖ ≤ B := by
    have hv : (k : ℝ) • w (k + 1) =
        v (k + 1) - (α - 1) • (x (k + 1) - z) := by
      dsimp [v, w]
      norm_num [Nat.cast_add, Nat.cast_one] <;> module
    have h := norm_sub_le (v (k + 1)) ((α - 1) • (x (k + 1) - z))
    rw [← hv, norm_smul, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg hαpos.le] at h
    have hs := mul_le_mul_of_nonneg_left (hxbound (k + 1) (by omega)) hαpos.le
    dsimp [B]
    linarith only [h, hs, hvelC (k + 1) (by omega)]
  let A : ℕ → ℝ := fun k =>
    (k : ℝ)^2 * β k * gap k + (k : ℝ) * ((k : ℝ) - 1) / 2 * ‖w k‖ ^ 2
  let R : ℕ → ℝ := fun k => (α - 1) * ((k : ℝ) * β k * gap (k + 1)) + B * q k
  let U : ℕ → ℝ := fun k => (k : ℝ) * ‖w k‖ ^ 2
  let cVel : ℝ := (α - 1) / 2
  have hcVel : 0 < cVel := div_pos hαpos (by norm_num)
  have hA (k : ℕ) (hk : K ≤ k) :
      0 ≤ (k : ℝ)^2 * β k * gap k ∧ (k : ℝ)^2 * β k * gap k ≤ A k := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hkin : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * ‖w k‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by norm_num))
        (sq_nonneg _)
    refine ⟨mul_nonneg (mul_nonneg (sq_nonneg _) (hβpos k).le) (hgap_tail' k hk), ?_⟩
    dsimp [A]
    linarith only [hkin]
  have hUn (k : ℕ) : 0 ≤ U k := by dsimp [U]; positivity
  have hdesc (k : ℕ) (hk : K ≤ k) :
      A (k + 1) - A k + cVel * U (k + 1) ≤ R k := by
    have hkpos : 0 < k := by omega
    have hkreal : 0 < (k : ℝ) := by exact_mod_cast hkpos
    have hkone : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    have hs : (k : ℝ) • d k + (α - 1) • w (k + 1) + w k +
        ((k : ℝ) * β k) • ξ k = (k : ℝ) • g k := by
      have hv : (k : ℝ) • d k + (α - 1) • w (k + 1) + w k =
          v (k + 1) - v k := by
        dsimp [d, w, v]
        norm_num [Nat.cast_add, Nat.cast_one] <;> module
      rw [hv, hvel k hkpos]
      module
    have hi := congrArg (fun y : H => inner ℝ y (w (k + 1))) hs
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hi
    have hinner := congrArg (fun r : ℝ => (k : ℝ) * r) hi
    have hsub := hsubx k (by omega)
    rw [show x k - x (k + 1) = -w (k + 1) by dsimp [w]; abel, inner_neg_right] at hsub
    have hobj := mul_le_mul_of_nonneg_left
      (show gap (k + 1) - gap k ≤ inner ℝ (ξ k) (w (k + 1)) by linarith only [hsub])
      (mul_nonneg (sq_nonneg (k : ℝ)) (hβpos k).le)
    have hΓgap := mul_nonneg (hΓ_nonneg k hk) (hgap_tail _ hkpos)
    have hforce : (k : ℝ) * inner ℝ ((k : ℝ) • g k) (w (k + 1)) ≤ B * q k := by
      calc
        _ ≤ (k : ℝ) * (q k * ‖w (k + 1)‖) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
            hkreal.le
        _ = ((k : ℝ) * ‖w (k + 1)‖) * q k := by ring
        _ ≤ B * q k := mul_le_mul_of_nonneg_right (hwbound k hk) (hq_nonneg k)
    have hd0 : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * ‖d k‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hkreal.le (by linarith)) (by norm_num))
        (sq_nonneg _)
    have hcstep : cVel * ((k : ℝ) + 1) ≤ (α - 1) * (k : ℝ) := by
      dsimp [cVel]
      nlinarith only [mul_nonneg hαpos.le (sub_nonneg.mpr hkone)]
    have hv0 := mul_le_mul_of_nonneg_right hcstep (sq_nonneg ‖w (k + 1)‖)
    dsimp [A, R, U]
    simp only [Nat.cast_add, Nat.cast_one] at hΓgap ⊢
    rw [real_inner_comm (w (k + 1)) (w k)] at hinner
    simp only [real_inner_smul_left] at hforce
    linarith only [hinner, hobj, hΓgap, hforce, hd0, hv0,
      congrArg (fun s : ℝ => (k : ℝ)^2 * s) (hnormdiff k),
      congrArg (fun s : ℝ => (k : ℝ) / 2 * s) (hcross k)]
  have hRs : Summable R := (hweighted_gap.mul_left (α - 1)).add (hq_summable.mul_left B)
  have hRtail : Summable (fun i : ℕ => R (K + i)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hRs
  have hRn (i : ℕ) : 0 ≤ R (K + i) := by
    have hi : 0 < K + i := by omega
    have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
    dsimp [R, B]
    exact add_nonneg (mul_nonneg hαpos.le (mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hβpos _).le) (hgap_tail _ hi)))
      (mul_nonneg (add_nonneg hC (mul_nonneg hαpos.le hM)) (hq_nonneg _))
  have hpartial (n : ℕ) :
      (∑ i ∈ Finset.range n, cVel * U (K + i + 1)) + A (K + n) ≤
        A K + ∑ i ∈ Finset.range n, R (K + i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc]
      linarith only [ih, hdesc (K + n) (Nat.le_add_right _ _)]
  have hUs : Summable U := by
    have htail : Summable (fun i : ℕ => cVel * U (K + i + 1)) := by
      apply summable_of_sum_range_le (c := A K + ∑' i, R (K + i))
        (fun i => mul_nonneg hcVel.le (hUn _))
      intro n
      have ha := (hA (K + n) (Nat.le_add_right _ _)).1.trans
        (hA (K + n) (Nat.le_add_right _ _)).2
      linarith only [hpartial n, ha, hRtail.sum_le_tsum (Finset.range n) (fun i _ => hRn i)]
    have h := (summable_nat_add_iff (f := fun k => cVel * U k) (K + 1)).mp (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htail :
      Summable (fun i : ℕ => cVel * U (i + (K + 1))))
    exact (h.mul_left cVel⁻¹).congr (fun k => by
      rw [← mul_assoc, inv_mul_cancel₀ hcVel.ne', one_mul])
  let W : ℕ → ℝ := fun k => β k * gap k + (1 / 2 : ℝ) * ‖w k‖ ^ 2
  have hW : Summable (fun k : ℕ => (k : ℝ) * W k) := by
    apply Summable.congr (hweighted_gap_same_index.add (hUs.mul_left (1 / 2 : ℝ)))
    intro k
    dsimp [W, U]
    ring
  have hWA (k : ℕ) (hk : K ≤ k) : A k / (k : ℝ) ≤ (k : ℝ) * W k := by
    have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    apply (div_le_iff₀ hp).mpr
    dsimp [A, W]
    nlinarith only [mul_nonneg hp.le (sq_nonneg ‖w k‖)]
  let AT : ℕ → ℝ := fun i => A (K + i)
  have hAT (i : ℕ) : 0 ≤ AT i := by
    have h := hA (K + i) (Nat.le_add_right _ _)
    exact h.1.trans h.2
  obtain ⟨c, hc⟩ := one_sided_increment_tendsto_perturbed AT
    (fun i => R (K + i)) hAT hRtail (by
      intro i
      have h := hdesc (K + i) (Nat.le_add_right _ _)
      have ht := mul_nonneg hcVel.le (hUn (K + i + 1))
      dsimp [AT]
      rw [← Nat.add_assoc]
      linarith only [h, ht])
  have hATsum : Summable (fun i : ℕ => AT i / ((K + i : ℕ) : ℝ)) := by
    have htail : Summable (fun i : ℕ => ((K + i : ℕ) : ℝ) * W (K + i)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hW
    exact htail.of_nonneg_of_le (fun i => div_nonneg (hAT i) (Nat.cast_nonneg _))
      (fun i => hWA (K + i) (Nat.le_add_right _ _))
  have hc0 := tail_limit_zero_of_summable_weighted_perturbed (by omega : 1 ≤ K)
    hAT hc hATsum
  rw [hc0] at hc
  refine ⟨fun k => one_div_pos.mpr (mul_pos (by positivity) (hβpos _)), ?_⟩
  intro ε hε
  have hevent : ∀ᶠ i in Filter.atTop, AT i < ε := hc (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
  refine ⟨K + N, fun k hk => ?_⟩
  have ha : A (k + 1) < ε := by
    simpa [AT, show K + (k + 1 - K) = k + 1 by omega] using hN (k + 1 - K) (by omega)
  have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := mul_pos (by positivity) (hβpos _)
  rw [abs_of_nonneg (hgap_tail _ (by omega)), mul_one_div]
  exact (le_div_iff₀ hden).mpr (by
    simpa [mul_comm] using ((hA (k + 1) (by omega)).2.trans ha.le))

set_option maxHeartbeats 1600000 in
/-- Theorem 6.1: robustness of the IPA under summable perturbations. -/
theorem perturbed_ipa_rate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (α : ℝ) (β a l : ℕ → ℝ) (e x : ℕ → H) (hα : 1 ≤ α)
    (hΦ : ERealFunction.IsProper Φ ∧ Convex ℝ (ERealFunction.epigraph Φ))
    (hΦlsc : LowerSemicontinuous Φ)
    (hminfinite : ERealFunction.minimumValue Φ ≠ ⊤ ∧ ERealFunction.minimumValue Φ ≠ ⊥)
    (hargmin : (ERealFunction.argminOn Φ Set.univ).Nonempty)
    (hparams : ∀ k : ℕ, 0 < k → a k = ((k : ℝ) - 1) / ((k : ℝ) + α - 1) ∧
      l k = (k : ℝ) * β k / ((k : ℝ) + α - 1))
    (hβ : ∃ k₁ : ℕ, ∀ k : ℕ, k ≥ k₁ →
      β (k + 1) ≤ (k : ℝ) * ((k : ℝ) + α - 1) / ((k + 1 : ℕ) : ℝ)^2 * β k)
    (htraj : ∀ k : ℕ, 0 < k → 0 < l k ∧
      (l k)⁻¹ • (x k + a k • (x k - x (k - 1)) + e k - x (k + 1)) ∈
        extendedConvexSubdifferential Φ hΦ (x (k + 1)))
    (he : Summable (fun k : ℕ => (k : ℝ) * ‖e k‖)) (hβpos : ∀ k, 0 < β k) :
    (IsBigOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) ∧
      Summable (fun k : ℕ => ((k : ℝ) * ((k : ℝ) + α - 1) * β k -
        ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)) *
          (EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ)))) ∧
    (1 < α → SatisfiesGrowthConditionPlus α β →
      IsLittleOAtTop (fun k => EReal.toReal (Φ (x (k + 1))) - EReal.toReal
      (ERealFunction.minimumValue Φ))
        (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1)))) := by
  have hαweak : 1 ≤ α := hα
  rcases hargmin with ⟨z, hz⟩
  rw [ERealFunction.mem_argmin_iff_eq_sInf] at hz
  change Φ z = ERealFunction.minimumValue Φ at hz
  have hfinite : ∀ k : ℕ, 0 < k →
      Φ (x (k + 1)) ≠ ⊤ ∧ Φ (x (k + 1)) ≠ ⊥ := by
    intro k hk
    exact finite_value_of_extended_subgradient_perturbed Φ hΦ (htraj k hk).2
  have hgap_nonneg : ∀ k : ℕ, 0 < k →
      0 ≤ EReal.toReal (Φ (x (k + 1))) - EReal.toReal (ERealFunction.minimumValue Φ) := by
    intro k hk
    have hle : ERealFunction.minimumValue Φ ≤ Φ (x (k + 1)) := by
      unfold ERealFunction.minimumValue
      exact csInf_le' ⟨x (k + 1), rfl⟩
    exact sub_nonneg.mpr (EReal.toReal_le_toReal hle hminfinite.2 (hfinite k hk).1)
  let gap : ℕ → ℝ := fun j =>
    EReal.toReal (Φ (x j)) - EReal.toReal (ERealFunction.minimumValue Φ)
  have hgap_tail : ∀ k : ℕ, 0 < k → 0 ≤ gap (k + 1) := by
    intro k hk
    simpa [gap] using hgap_nonneg k hk
  let ξ : ℕ → H := fun k => (l k)⁻¹ •
    (x k + a k • (x k - x (k - 1)) + e k - x (k + 1))
  let g : ℕ → H := fun k => if k = 0 then 0 else
    (((k : ℝ) + α - 1) / (k : ℝ)) • e k
  have hξ : ∀ k : ℕ, 0 < k →
      ξ k ∈ extendedConvexSubdifferential Φ hΦ (x (k + 1)) := by
    intro k hk
    simpa [ξ] using (htraj k hk).2
  have hscaled : ∀ k : ℕ, 0 < k →
      x k + a k • (x k - x (k - 1)) + e k - x (k + 1) = l k • ξ k := by
    intro k hk
    have hl : l k ≠ 0 := ne_of_gt (htraj k hk).1
    dsimp [ξ]
    rw [smul_smul, mul_inv_cancel₀ hl, one_smul]
  have hg_summable : Summable (fun k : ℕ => (k : ℝ) * ‖g k‖) := by
    simpa [g] using summable_weighted_forcing_of_summable_error α e he
  rcases hβ with ⟨k₁, hk₁⟩
  let K : ℕ := max 2 k₁
  let v : ℕ → H := fun j =>
    (α - 1) • (x j - z) + ((j : ℝ) - 1) • (x j - x (j - 1))
  let E : ℕ → ℝ := fun j =>
    (j : ℝ)^2 * β j * gap j + (1 / 2 : ℝ) * ‖v j‖^2
  let Γ : ℕ → ℝ := fun k =>
    (k : ℝ) * ((k : ℝ) + α - 1) * β k -
      ((k + 1 : ℕ) : ℝ)^2 * β (k + 1)
  have hKtwo : 2 ≤ K := le_max_left _ _
  have hKβ : k₁ ≤ K := le_max_right _ _
  have hgap_tail' : ∀ j : ℕ, K ≤ j → 0 ≤ gap j := by
    intro j hj
    have hjpos : 0 < j - 1 := by omega
    have hjform : j = (j - 1) + 1 := by omega
    rw [hjform]
    exact hgap_tail _ hjpos
  have hE_nonneg : ∀ j : ℕ, K ≤ j → 0 ≤ E j := by
    intro j hj
    dsimp [E]
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hβpos j)))
        (hgap_tail' j hj)
    · positivity
  have hΓ_nonneg : ∀ k : ℕ, K ≤ k → 0 ≤ Γ k := by
    intro k hk
    have hgrowth := hk₁ k (le_trans hKβ hk)
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hgrowth' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + α - 1) * β k) /
          ((k + 1 : ℕ) : ℝ)^2 := by
      convert hgrowth using 1 <;> ring
    have hmul := (le_div_iff₀ hden).mp hgrowth'
    dsimp [Γ]
    nlinarith
  have hres : ∀ k : ℕ, 0 < k →
      (x (k + 1) - 2 • x k + x (k - 1)) +
        ((α - 1) / (k : ℝ)) • (x (k + 1) - x k) +
        (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k = g k := by
    intro k hk
    rcases hparams k hk with ⟨ha, hl⟩
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hdenpos : 0 < (k : ℝ) + α - 1 := by
      have : 0 < (k : ℝ) := by exact_mod_cast hk
      linarith
    have hden : (k : ℝ) + α - 1 ≠ 0 := ne_of_gt hdenpos
    have hmul' :
        ((k : ℝ) + α - 1) •
            (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) •
              (x k - x (k - 1)) + e k - x (k + 1)) =
          ((k : ℝ) * β k) • ξ k := by
      calc
        ((k : ℝ) + α - 1) •
            (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) •
              (x k - x (k - 1)) + e k - x (k + 1)) =
            ((k : ℝ) + α - 1) •
              (x k + a k • (x k - x (k - 1)) + e k - x (k + 1)) := by
                rw [ha]
        _ = ((k : ℝ) + α - 1) • (l k • ξ k) :=
              congrArg (((k : ℝ) + α - 1) • ·) (hscaled k hk)
        _ = ((k : ℝ) * β k) • ξ k := by
              rw [hl, smul_smul]
              congr 1
              field_simp [hden]
    apply smul_right_injective H hk0
    calc
      (k : ℝ) • ((x (k + 1) - 2 • x k + x (k - 1)) +
          ((α - 1) / (k : ℝ)) • (x (k + 1) - x k) +
          (1 / (k : ℝ)) • (x k - x (k - 1)) + β k • ξ k) =
          -(((k : ℝ) + α - 1) •
            (x k + (((k : ℝ) - 1) / ((k : ℝ) + α - 1)) •
              (x k - x (k - 1)) + e k - x (k + 1))) +
            ((k : ℝ) + α - 1) • e k + ((k : ℝ) * β k) • ξ k := by
              simp only [smul_add, smul_sub, smul_smul]
              field_simp [hk0, hden]
              module
      _ = ((k : ℝ) + α - 1) • e k := by rw [hmul']; module
      _ = (k : ℝ) • g k := by
        rw [show g k = (((k : ℝ) + α - 1) / (k : ℝ)) • e k by simp [g, hk.ne']]
        rw [smul_smul]
        field_simp [hk0]
  have hvel : ∀ k : ℕ, 0 < k →
      v (k + 1) - v k = -((k : ℝ) * β k) • ξ k + (k : ℝ) • g k := by
    intro k hk
    have hr := hres k hk
    have hscaled := congrArg (fun u : H => (k : ℝ) • u) hr
    generalize hξk : ξ k = η at hscaled ⊢
    simp only [smul_add, smul_sub, smul_smul] at hscaled
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
    have hcoef1 : (k : ℝ) * ((α - 1) / (k : ℝ)) = α - 1 := by
      field_simp
    have hcoef2 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by
      field_simp
    rw [hcoef1, hcoef2] at hscaled
    dsimp [v]
    norm_num [Nat.cast_add, Nat.cast_one]
    have hright : -(((k : ℝ) * β k) • η) + (k : ℝ) • g k =
        (k : ℝ) • g k - ((k : ℝ) * β k) • η := by module
    rw [hright]
    apply (eq_sub_iff_add_eq).2
    convert hscaled using 1 <;> module
  have hsubz : ∀ k : ℕ, 0 < k →
      inner ℝ (ξ k) (z - x (k + 1)) ≤ -gap (k + 1) := by
    intro k hk
    have hsub := hξ k hk z
    change Φ z ≥ Φ (x (k + 1)) +
      (inner ℝ (ξ k) (z - x (k + 1)) : EReal) at hsub
    have hzfinite : Φ z ≠ ⊤ ∧ Φ z ≠ ⊥ := by rw [hz]; exact hminfinite
    have hreal := ereal_subgradient_toReal_perturbed hzfinite (hfinite k hk) hsub
    dsimp [gap]
    rw [hz] at hreal
    linarith
  have hsubx : ∀ k : ℕ, 1 < k →
      inner ℝ (ξ k) (x k - x (k + 1)) ≤ gap k - gap (k + 1) := by
    intro k hk
    have hk' : 0 < k - 1 := by omega
    have hkform : k = (k - 1) + 1 := by omega
    have hsub := hξ k (by omega) (x k)
    change Φ (x k) ≥ Φ (x (k + 1)) +
      (inner ℝ (ξ k) (x k - x (k + 1)) : EReal) at hsub
    have hreal := ereal_subgradient_toReal_perturbed
      (by rw [hkform]; exact hfinite (k - 1) hk') (hfinite k (by omega)) hsub
    dsimp [gap]
    convert hreal using 1 <;> ring
  have hnorm (k : ℕ) :
      (1 / 2 : ℝ) * ‖v (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖v k‖ ^ 2 =
        inner ℝ (v (k + 1) - v k) (v (k + 1)) -
          (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (v k) (v (k + 1))]
    ring
  have hinner : ∀ k : ℕ, K ≤ k →
      inner ℝ (-((k : ℝ) * β k) • ξ k) (v (k + 1)) ≤
        -((α - 1) * (k : ℝ) * β k) * gap (k + 1) +
          ((k : ℝ)^2 * β k) * (gap k - gap (k + 1)) := by
    intro k hk
    have hkpos : 0 < k := by omega
    have hkgt : 1 < k := by omega
    have hvnext : v (k + 1) =
        (α - 1) • (x (k + 1) - z) +
          (k : ℝ) • (x (k + 1) - x k) := by
      dsimp [v]
      norm_num [Nat.cast_add, Nat.cast_one]
    have hc1 : 0 ≤ (α - 1) * (k : ℝ) * β k := by
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hαweak)
        (by exact_mod_cast (le_of_lt hkpos))) (le_of_lt (hβpos k))
    have hc2 : 0 ≤ (k : ℝ)^2 * β k :=
      mul_nonneg (sq_nonneg _) (le_of_lt (hβpos k))
    have hs1 := mul_le_mul_of_nonneg_left (hsubz k hkpos) hc1
    have hs2 := mul_le_mul_of_nonneg_left (hsubx k hkgt) hc2
    rw [hvnext]
    have heq :
        inner ℝ (-((k : ℝ) * β k) • ξ k)
            ((α - 1) • (x (k + 1) - z) +
              (k : ℝ) • (x (k + 1) - x k)) =
          ((α - 1) * (k : ℝ) * β k) *
            inner ℝ (ξ k) (z - x (k + 1)) +
          ((k : ℝ)^2 * β k) *
            inner ℝ (ξ k) (x k - x (k + 1)) := by
      have h1 : inner ℝ (ξ k) (x (k + 1) - z) =
          - inner ℝ (ξ k) (z - x (k + 1)) := by
        rw [show x (k + 1) - z = -(z - x (k + 1)) by module, inner_neg_right]
      have h2 : inner ℝ (ξ k) (x (k + 1) - x k) =
          - inner ℝ (ξ k) (x k - x (k + 1)) := by
        rw [show x (k + 1) - x k = -(x k - x (k + 1)) by module, inner_neg_right]
      simp only [inner_add_right, inner_smul_left, inner_smul_right, map_neg,
        starRingEnd_apply, star_trivial, h1, h2]
      ring
    rw [heq]
    nlinarith
  have hdescent : ∀ k : ℕ, K ≤ k →
      E (k + 1) - E k + Γ k * gap (k + 1) ≤
        ‖(k : ℝ) • g k‖ * ‖v (k + 1)‖ := by
    intro k hk
    have hkpos : 0 < k := by omega
    have hEexpand : E (k + 1) - E k =
        ((((k + 1 : ℕ) : ℝ)^2 * β (k + 1) - (k : ℝ)^2 * β k) * gap (k + 1)) +
          (k : ℝ)^2 * β k * (gap (k + 1) - gap k) +
          ((1 / 2 : ℝ) * ‖v (k + 1)‖^2 - (1 / 2 : ℝ) * ‖v k‖^2) := by
      dsimp [E]
      ring
    have hi := hinner k hk
    have hforce : inner ℝ ((k : ℝ) • g k) (v (k + 1)) ≤
        ‖(k : ℝ) • g k‖ * ‖v (k + 1)‖ := by
      exact le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    rw [hEexpand, hnorm k]
    rw [hvel k hkpos]
    simp only [inner_add_left]
    dsimp [Γ]
    nlinarith [sq_nonneg ‖v (k + 1) - v k‖]
  have hdescent_exact : ∀ k : ℕ, K ≤ k →
      E (k + 1) - E k + Γ k * gap (k + 1) +
        (1 / 2 : ℝ) * ‖v (k + 1) - v k‖ ^ 2 ≤
          inner ℝ ((k : ℝ) • g k) (v (k + 1)) := by
    intro k hk
    have hkpos : 0 < k := by omega
    have hEexpand : E (k + 1) - E k =
        ((((k + 1 : ℕ) : ℝ)^2 * β (k + 1) - (k : ℝ)^2 * β k) * gap (k + 1)) +
          (k : ℕ)^2 * β k * (gap (k + 1) - gap k) +
          ((1 / 2 : ℝ) * ‖v (k + 1)‖^2 - (1 / 2 : ℝ) * ‖v k‖^2) := by
      dsimp [E]
      ring
    have hi := hinner k hk
    rw [hEexpand, hnorm k]
    rw [hvel k hkpos]
    simp only [inner_add_left]
    dsimp [Γ]
    linarith
  have hstep : ∀ k : ℕ, K ≤ k →
      E (k + 1) - E k ≤ ‖(k : ℝ) • g k‖ * ‖v (k + 1)‖ := by
    intro k hk
    have hd := hdescent k hk
    have hγ : 0 ≤ Γ k * gap (k + 1) :=
      mul_nonneg (hΓ_nonneg k hk) (hgap_tail' (k + 1) (by omega))
    linarith
  have hsumE : ∀ N : ℕ,
      (∑ i ∈ Finset.range N, (E (K + i) - E (K + i + 1))) = E K - E (K + N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hnat : K + N + 1 = K + (N + 1) := by omega
      rw [hnat]
      ring
  have htel_forcing : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i)) ≤
        ∑ i ∈ Finset.range N, ‖((K + i : ℕ) : ℝ) • g (K + i)‖ * ‖v (K + i + 1)‖ := by
    intro N
    apply Finset.sum_le_sum
    intro i hi
    exact hstep (K + i) (Nat.le_add_right _ _)
  let q : ℕ → ℝ := fun k => ‖(k : ℝ) • g k‖
  have hq_nonneg : ∀ k, 0 ≤ q k := fun k => norm_nonneg _
  have hq_eq : ∀ k : ℕ, q k = (k : ℝ) * ‖g k‖ := by
    intro k
    dsimp [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  have hq_summable : Summable q := by
    exact hg_summable.congr fun k => (hq_eq k).symm
  have hkin : ∀ j, K ≤ j → (1 / 2 : ℝ) * ‖v j‖ ^ 2 ≤ E j := by
    intro j hj
    dsimp [E]
    have hmain : 0 ≤ (j : ℝ)^2 * β j * gap j :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (hβpos _))) (hgap_tail' _ hj)
    linarith
  rcases forced_velocity_bound K E v q hE_nonneg hq_nonneg hq_summable
    (by intro k hk; simpa [q] using hstep k hk) hkin with ⟨C, hC, hvelC⟩
  have hret : ∀ k : ℕ, K ≤ k →
      E (k + 1) - E k + Γ k * gap (k + 1) ≤ C * q k := by
    intro k hk
    have hd := hdescent k hk
    have hv := hvelC (k + 1) (by omega)
    have hmul := mul_le_mul_of_nonneg_left hv (hq_nonneg k)
    dsimp [q] at hmul ⊢
    nlinarith
  have hsumq : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, q (K + i) ≤ ∑' i, q (K + i) := by
    intro N
    have hshiftq : Summable (fun i : ℕ => q (K + i)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff K).mpr hq_summable
    exact hshiftq.sum_le_tsum _ (fun i _ => hq_nonneg _)
  let Q : ℝ := ∑' i, q (K + i)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact tsum_nonneg fun i => hq_nonneg _
  have htel_ret : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i) +
        Γ (K + i) * gap (K + i + 1)) ≤ C * ∑ i ∈ Finset.range N, q (K + i) := by
    intro N
    calc
      ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i) +
        Γ (K + i) * gap (K + i + 1)) ≤
          ∑ i ∈ Finset.range N, C * q (K + i) := by
            apply Finset.sum_le_sum
            intro i hi
            exact hret _ (Nat.le_add_right _ _)
      _ = C * ∑ i ∈ Finset.range N, q (K + i) := by rw [Finset.mul_sum]
  let D : ℝ := E K + C * Q
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    exact add_nonneg (hE_nonneg _ le_rfl) (mul_nonneg hC hQ)
  have hgammaSum : ∀ N : ℕ,
      ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) ≤ D := by
    intro N
    have ht := htel_ret N
    have hsumE' :
        ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i)) = E (K + N) - E K := by
      calc
        ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i)) =
            -(∑ i ∈ Finset.range N, (E (K + i) - E (K + i + 1))) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = -(E K - E (K + N)) := by rw [hsumE]
        _ = E (K + N) - E K := by ring
    have hsplit :
        (∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i))) +
          ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) ≤
          C * ∑ i ∈ Finset.range N, q (K + i) := by
      simpa only [Finset.sum_add_distrib] using ht
    have hqle := hsumq N
    have hCqle := mul_le_mul_of_nonneg_left hqle hC
    rw [hsumE'] at hsplit
    dsimp [D]
    linarith [hE_nonneg (K + N) (Nat.le_add_right _ _)]
  have hEbound : ∀ j : ℕ, K ≤ j → E j ≤ D := by
    intro j hj
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hj
    have ht := htel_ret N
    have hsumE' :
        ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i)) = E (K + N) - E K := by
      calc
        ∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i)) =
            -(∑ i ∈ Finset.range N, (E (K + i) - E (K + i + 1))) := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = -(E K - E (K + N)) := by rw [hsumE]
        _ = E (K + N) - E K := by ring
    have hsplit :
        (∑ i ∈ Finset.range N, (E (K + i + 1) - E (K + i))) +
          ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) ≤
          C * ∑ i ∈ Finset.range N, q (K + i) := by
      simpa only [Finset.sum_add_distrib] using ht
    have hg : 0 ≤ ∑ i ∈ Finset.range N, Γ (K + i) * gap (K + i + 1) := by
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _)) (hgap_tail' _ (by omega))
    have hqle := hsumq N
    have hCqle := mul_le_mul_of_nonneg_left hqle hC
    rw [hsumE'] at hsplit
    dsimp [D]
    linarith
  have hgammaSummable : Summable (fun k : ℕ => Γ k * gap (k + 1)) := by
    have hs : Summable (fun i : ℕ => Γ (K + i) * gap (K + i + 1)) :=
      summable_of_sum_range_le (fun i =>
        mul_nonneg (hΓ_nonneg _ (Nat.le_add_right _ _)) (hgap_tail' _ (by omega))) hgammaSum
    apply (summable_nat_add_iff K).mp
    simpa [Nat.add_comm] using hs
  have hBigO : IsBigOAtTop (fun k => gap (k + 1))
      (fun k => 1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) := by
    unfold IsBigOAtTop
    have hw : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) := by
      intro k
      exact mul_pos (sq_pos_of_pos (by positivity)) (hβpos _)
    refine ⟨fun k => one_div_pos.mpr (hw k), ?_⟩
    let M : ℝ := max D 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨M, hM, K, ?_⟩
    intro k hk
    rw [abs_of_nonneg (hgap_tail' _ (by omega))]
    have hweight : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ E (k + 1) := by
      dsimp [E]
      nlinarith [sq_nonneg ‖v (k + 1)‖]
    have hbound : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) * gap (k + 1) ≤ M :=
      hweight.trans ((hEbound _ (by omega)).trans (le_max_left _ _))
    rw [show M * (1 / (((k + 1 : ℕ) : ℝ)^2 * β (k + 1))) =
        M / (((k + 1 : ℕ)^2 : ℝ) * β (k + 1)) by ring]
    apply (le_div_iff₀ (hw k)).mpr
    simpa [M, mul_comm, mul_left_comm, mul_assoc] using hbound
  refine ⟨⟨by simpa [gap] using hBigO, by simpa [Γ, gap] using hgammaSummable⟩, ?_⟩
  intro hαstrict hplus
  rcases hplus with ⟨kρ, ρ, hρ, hρgrowth⟩
  let L : ℕ := max K kρ
  have hL : K ≤ L := le_max_left _ _
  have hρa : 0 < ρ * (α - 1) := mul_pos hρ (sub_pos.mpr hαstrict)
  have hΓstrict : ∀ k : ℕ, L ≤ k →
      ρ * (α - 1) * (k : ℝ) * β k ≤ Γ k := by
    intro k hk
    have hkρ : kρ ≤ k := le_trans (le_max_right _ _) hk
    have hp := hρgrowth k hkρ
    have hden : 0 < ((k + 1 : ℕ) : ℝ)^2 := by positivity
    have hp' : β (k + 1) ≤
        ((k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) * β k) /
          ((k + 1 : ℕ) : ℝ)^2 := by
      convert hp using 1 <;> ring
    have hmul_raw := (le_div_iff₀ hden).mp hp'
    have hmul : ((k + 1 : ℕ) : ℝ)^2 * β (k + 1) ≤
        (k : ℝ) * ((k : ℝ) + (α - 1) * (1 - ρ)) * β k := by
      simpa [mul_comm] using hmul_raw
    dsimp [Γ]
    nlinarith [hmul]
  have hΓstrictAssoc : ∀ k : ℕ, L ≤ k →
      (ρ * (α - 1)) * ((k : ℝ) * β k) ≤ Γ k := by
    intro k hk
    simpa [mul_assoc] using hΓstrict k hk
  have hweighted_gap : Summable (fun k : ℕ =>
      (k : ℝ) * β k * gap (k + 1)) :=
    summable_strict_gamma_weighted_gap L (ρ * (α - 1)) β Γ gap hρa hβpos
      (by
        intro k hk
        exact hgap_tail' _ (by omega))
      hΓstrictAssoc hgammaSummable
  have hweighted_gap_same_index : Summable (fun k : ℕ =>
      (k : ℝ) * β k * gap k) :=
    shifted_gap_summability_perturbed α β gap hβpos ⟨k₁, hk₁⟩ hweighted_gap
  exact perturbed_weighted_gap_little_o K α β gap x ξ g z C hKtwo
    (sub_pos.mpr hαstrict) hβpos hgap_tail hgap_tail' hΓ_nonneg hsubx
    hweighted_gap hweighted_gap_same_index hC hvel hvelC hq_summable
