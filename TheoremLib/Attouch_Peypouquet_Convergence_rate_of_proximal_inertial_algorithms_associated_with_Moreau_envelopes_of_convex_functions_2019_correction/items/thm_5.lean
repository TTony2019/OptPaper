import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.thm_4
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_3

open Filter

/-- Read finite objective values as reals, with a harmless value at the
initial indices where the objective may be infinite. -/
private noncomputable def ipaValue {H : Type*} (f : H → EReal) (u : H) : ℝ :=
  if f u = ⊤ then (sInf (Set.range f)).toReal else (f u).toReal

private theorem ipaValue_coe {H : Type*} {f : H → EReal} {u : H}
    (ht : f u ≠ ⊤) (hb : f u ≠ ⊥) : (ipaValue f u : EReal) = f u := by
  rw [ipaValue, if_neg ht, EReal.coe_toReal ht hb]

private theorem ipa_prox_ne_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {s : ℝ} (M : ExtendedMoreauData H f s) (y w : H)
    (hw : f w ≠ ⊤) : f (M.prox y) ≠ ⊤ := by
  have hp := M.prox_is_argmin y w
  intro h
  rw [h, EReal.top_add_coe] at hp
  exact (EReal.add_ne_top hw (EReal.coe_ne_top _)) (top_le_iff.mp hp)

private theorem ipa_three_point_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {s : ℝ}
    (M : ExtendedMoreauData H f s) (y u : H) (hu : f u ≠ ⊤) :
    (ipaValue f (M.prox y) + (2 * s)⁻¹ * ‖u - M.prox y‖^2 + (2 * s)⁻¹ * ‖y - M.prox y‖^2
      ≤ ipaValue f u + (2 * s)⁻¹ * ‖u - y‖^2) ∧
    ∀ w : H, f w ≠ ⊤ → ∀ t : ℝ, 1 ≤ t →
      t^2 * ipaValue f (M.prox y) + (2 * s)⁻¹ * ‖w - u + t • (u - M.prox y)‖^2 +
        t^2 * (2 * s)⁻¹ * ‖y - M.prox y‖^2 ≤
      (t^2 - t) * ipaValue f u + t * ipaValue f w + (2 * s)⁻¹ * ‖w - u + t • (u - y)‖^2 := by
  have h := proximal_three_point f s M M.parameter_pos y u
  have hp := ipa_prox_ne_top M y u hu
  have hpc := ipaValue_coe hp (M.proper.1 _)
  have huc := ipaValue_coe hu (M.proper.1 _)
  constructor
  · simpa only [← hpc, ← huc, ← EReal.coe_add, EReal.coe_le_coe_iff] using h.1
  · intro w hw t ht
    have hwc := ipaValue_coe hw (M.proper.1 _)
    simpa only [← hpc, ← huc, ← hwc, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      using h.2.2 u w t ht

private theorem bounded_nonnegative_mul_tendsto_zero_ipa_local {a b : ℕ → ℝ}
    (ha0 : ∀ k, 0 ≤ a k) (hbound : ∃ C, 0 ≤ C ∧ ∀ k, a k ≤ C)
    (hb : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => a k * b k) Filter.atTop (nhds 0) := by
  rcases hbound with ⟨C, hC0, hC⟩
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (g := fun k => C * |b k|)
    (Filter.Eventually.of_forall fun k => norm_nonneg _)
  · exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
      exact mul_le_mul_of_nonneg_right (hC k) (abs_nonneg _)
  · have habs : Filter.Tendsto (fun k => |b k|) Filter.atTop (nhds 0) := by
      simpa using (continuous_abs.tendsto 0).comp hb
    simpa [Real.norm_eq_abs] using tendsto_const_nhds.mul habs

private theorem tendsto_zero_of_tendsto_sq_zero_ipa_local {a : ℕ → ℝ}
    (h : Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsqrt : Filter.Tendsto (fun k => Real.sqrt (a k ^ 2)) Filter.atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h)
  simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hsqrt

/-- A nonnegative one-step energy decrement gives a summable decrement. -/
private theorem summable_of_nonnegative_le_successive_difference_ipa_local
    (A b : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, b k ≤ A k - A (k + 1)) : Summable b := by
  apply summable_of_sum_range_le hb
  intro n
  calc
    ∑ k ∈ Finset.range n, b k ≤ ∑ k ∈ Finset.range n, (A k - A (k + 1)) := by
      exact Finset.sum_le_sum fun k _ => hstep k
    _ = A 0 - A n := by rw [Finset.sum_range_sub']
    _ ≤ A 0 := sub_le_self _ (hA n)

/-- Adding the summable potential tail to an energy makes its kinetic
decrement telescope. -/
private theorem summable_from_tail_energy_ipa_local (E a v : ℕ → ℝ)
    (hE : ∀ k, 0 ≤ E k) (ha : ∀ k, 0 ≤ a k) (hv : ∀ k, 0 ≤ v k)
    (hsum : Summable a)
    (hstep : ∀ k, E (k + 1) - a k + v k ≤ E k) : Summable v := by
  let T : ℕ → ℝ := fun k => ∑' j, a (j + k)
  let B : ℕ → ℝ := fun k => E k + T k
  have htailSum (k : ℕ) : Summable (fun j : ℕ => a (j + k)) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff k).mpr hsum
  have hT0 (k : ℕ) : 0 ≤ T k := by
    exact tsum_nonneg (fun j => ha (j + k))
  have htail (k : ℕ) : T k = a k + T (k + 1) := by
    calc
      T k = ∑' j, a (j + k) := rfl
      _ = ∑ j ∈ Finset.range 1, a (j + k) + ∑' j, a ((j + 1) + k) :=
        ((htailSum k).sum_add_tsum_nat_add 1).symm
      _ = a k + T (k + 1) := by
        simp [T, Nat.add_comm, Nat.add_left_comm]
  have hB0 (k : ℕ) : 0 ≤ B k := add_nonneg (hE k) (hT0 k)
  have hBstep (k : ℕ) : v k ≤ B k - B (k + 1) := by
    have hs := hstep k
    dsimp [B]
    rw [htail k]
    nlinarith
  exact summable_of_nonnegative_le_successive_difference_ipa_local B v hB0 hv hBstep

/-- The strict K1 defect transfers summability to the shifted objective gap. -/
private theorem summable_shifted_gap_ipa_local (t δ gap : ℕ → ℝ) (m : ℝ)
    (hm1 : m < 1) (ht : ∀ k, 0 ≤ t k) (hgap : ∀ k, 0 ≤ gap k)
    (hlower : ∀ k, 1 ≤ k → (1 - m) * t (k + 1) ≤ δ k)
    (hsum : Summable (fun k => δ k * gap k)) :
    Summable (fun j => t (j + 2) * gap (j + 1)) := by
  have hc : 0 < 1 - m := by linarith
  have hcomp : Summable (fun j => (δ (j + 1) * gap (j + 1)) / (1 - m)) := by
    have hdiv := hsum.div_const (1 - m)
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      hdiv.comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le ?_ ?_ hcomp
  · intro j
    exact mul_nonneg (ht _) (hgap _)
  · intro j
    have h := hlower (j + 1) (by omega)
    have hg := hgap (j + 1)
    have hmul := mul_le_mul_of_nonneg_right h hg
    apply (le_div_iff₀ hc).mpr
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul

/-- The Lyapunov decrease at the IPA endpoint. -/
private theorem ipa_energy_inequalities_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ t : ℕ → ℝ) (f : H → EReal)
    (xstar : H) (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k))
    (hμpos : ∀ k, 0 < μ k) (hμmono : Monotone μ) (hgen : IPA x y α μ f M)
    (hfin : ∀ k, 2 ≤ k → f (x k) ≠ ⊤) (hwfin : f xstar ≠ ⊤)
    (hαt : ∀ k, 1 ≤ k → α k = (t k - 1) / t (k + 1))
    (ht_ge_one : ∀ k, 1 ≤ t k)
    (_hK1_all : ∀ k, t (k + 1)^2 - t k^2 ≤ t (k + 1))
    (hdelta : ∀ k, inertialDelta t k = t k ^ 2 - t (k + 1) ^ 2 + t (k + 1))
    (hmin : ∀ v, ipaValue f xstar ≤ ipaValue f v) :
    let Φ := ipaValue f
    ∀ k, 2 ≤ k →
      (t (k + 1) ^ 2 * (Φ (x (k + 1)) - sInf (Set.range Φ)) +
        (2 * μ (k + 1))⁻¹ *
          ‖xstar - x k + t (k + 1) • (x k - x (k + 1))‖ ^ 2) +
        inertialDelta t k * (Φ (x k) - sInf (Set.range Φ)) +
        t (k + 1) ^ 2 / (2 * μ k) * ‖x (k + 1) - y k‖ ^ 2 ≤
        t k ^ 2 * (Φ (x k) - sInf (Set.range Φ)) +
        (2 * μ k)⁻¹ * ‖xstar - x (k - 1) + t k • (x (k - 1) - x k)‖ ^ 2 := by
  intro Φ k hk
  have hk' : 1 ≤ k := by omega
  have hinf : sInf (Set.range Φ) = Φ xstar := by
    apply le_antisymm
    · exact csInf_le ⟨Φ xstar, by rintro _ ⟨v, rfl⟩; exact hmin v⟩ ⟨xstar, rfl⟩
    · exact le_csInf ⟨Φ xstar, ⟨xstar, rfl⟩⟩
        (by rintro _ ⟨v, rfl⟩; exact hmin v)
  have hp := (ipa_three_point_real (M k hk') (y k) (x k) (hfin k hk)).2
    xstar hwfin (t (k + 1)) (ht_ge_one (k + 1))
  rw [← hgen.x_eq k hk'] at hp
  have hmu : (2 * μ (k + 1))⁻¹ ≤ (2 * μ k)⁻¹ := by
    rw [show (2 * μ (k + 1))⁻¹ = 1 / (2 * μ (k + 1)) by ring,
      show (2 * μ k)⁻¹ = 1 / (2 * μ k) by ring]
    exact one_div_le_one_div_of_le (mul_pos (by norm_num) (hμpos k))
      (mul_le_mul_of_nonneg_left (hμmono (Nat.le_succ k)) (by norm_num))
  have hαmul : α k * t (k + 1) = t k - 1 := by
    rw [hαt k hk']
    field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (ht_ge_one (k + 1)))]
  have hvec : xstar - x k + t (k + 1) • (x k - y k) =
      xstar - x (k - 1) + t k • (x (k - 1) - x k) := by
    rw [hgen.y_eq k hk']
    have hcomm : t (k + 1) * α k = t k - 1 := by linarith [hαmul]
    simp only [smul_sub, smul_add, smul_smul]
    rw [hcomm]
    module
  have hcoeff : t (k + 1) ^ 2 - t (k + 1) = t k ^ 2 - inertialDelta t k := by
    rw [hdelta k]
    ring
  rw [hinf]
  rw [hvec, hcoeff] at hp
  have hquad : (2 * μ (k + 1))⁻¹ *
      ‖xstar - x k + t (k + 1) • (x k - x (k + 1))‖ ^ 2 ≤
      (2 * μ k)⁻¹ *
      ‖xstar - x k + t (k + 1) • (x k - x (k + 1))‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hmu (sq_nonneg _)
  have hres : ‖x (k + 1) - y k‖ ^ 2 = ‖y k - x (k + 1)‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [hres]
  have hdiv (a : ℝ) : t (k + 1) ^ 2 / (2 * μ k) * a =
      t (k + 1) ^ 2 * (2 * μ k)⁻¹ * a := by
    ring
  rw [hdiv]
  have hcoeff_min := congrArg (fun r : ℝ => r * Φ xstar) hcoeff
  dsimp at hcoeff_min
  nlinarith only [hp, hquad, hcoeff_min]

/-- The endpoint form of the third Lyapunov inequality.  Unlike the basic
energy estimate, it retains the previous velocity with coefficient `t k`. -/
private theorem ipa_tail_energy_descent_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ t : ℕ → ℝ) (f : H → EReal)
    (xstar : H) (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k))
    (hμpos : ∀ k, 0 < μ k) (hμmono : Monotone μ) (hgen : IPA x y α μ f M)
    (hfin : ∀ k, 2 ≤ k → f (x k) ≠ ⊤)
    (hαt : ∀ k, 1 ≤ k → α k = (t k - 1) / t (k + 1))
    (ht_ge_one : ∀ k, 1 ≤ t k)
    (hK1_all : ∀ k, t (k + 1)^2 - t k^2 ≤ t (k + 1))
    (hmin : ∀ v, ipaValue f xstar ≤ ipaValue f v) :
    let Φ := ipaValue f
    ∀ k, 2 ≤ k →
      (t (k + 1)^2 * (Φ (x (k + 1)) - sInf (Set.range Φ)) +
        t (k + 1)^2 / (2 * μ (k + 1)) * ‖x k - x (k + 1)‖^2) -
        t (k + 1) * (Φ (x k) - sInf (Set.range Φ)) +
        t k / (2 * μ k) * ‖x k - x (k - 1)‖^2 ≤
      t k^2 * (Φ (x k) - sInf (Set.range Φ)) +
        t k^2 / (2 * μ k) * ‖x k - x (k - 1)‖^2 := by
  intro Φ k hk
  have hk' : 1 ≤ k := by omega
  have hinf : sInf (Set.range Φ) = Φ xstar := by
    apply le_antisymm
    · exact csInf_le ⟨Φ xstar, by rintro _ ⟨v, rfl⟩; exact hmin v⟩ ⟨xstar, rfl⟩
    · exact le_csInf ⟨Φ xstar, ⟨xstar, rfl⟩⟩
        (by rintro _ ⟨v, rfl⟩; exact hmin v)
  have hstep : Φ (x (k + 1)) + (2 * μ (k + 1))⁻¹ * ‖x k - x (k + 1)‖^2 ≤
      Φ (x k) + (2 * μ k)⁻¹ * ‖x k - y k‖^2 := by
    have hp := (ipa_three_point_real (M k hk') (y k) (x k) (hfin k hk)).1
    rw [← hgen.x_eq k hk'] at hp
    have hdrop : Φ (x (k + 1)) + (2 * μ k)⁻¹ * ‖x k - x (k + 1)‖^2 ≤
        Φ (x k) + (2 * μ k)⁻¹ * ‖x k - y k‖^2 := by
      have hnon : 0 ≤ (2 * μ k)⁻¹ * ‖y k - x (k + 1)‖^2 :=
        mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k)))) (sq_nonneg _)
      nlinarith
    have hmu : (2 * μ (k + 1))⁻¹ ≤ (2 * μ k)⁻¹ := by
      rw [show (2 * μ (k + 1))⁻¹ = 1 / (2 * μ (k + 1)) by ring,
        show (2 * μ k)⁻¹ = 1 / (2 * μ k) by ring]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (hμpos k))
        (mul_le_mul_of_nonneg_left (hμmono (Nat.le_succ k)) (by norm_num))
    have hterm := mul_le_mul_of_nonneg_right hmu (sq_nonneg ‖x k - x (k + 1)‖)
    nlinarith
  have hnorm : ‖x k - y k‖^2 = α k^2 * ‖x k - x (k - 1)‖^2 := by
    rw [hgen.y_eq k hk']
    have hv : x k - (x k + α k • (x k - x (k - 1))) =
        -α k • (x k - x (k - 1)) := by module
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hαmul : α k * t (k + 1) = t k - 1 := by
    rw [hαt k hk']
    field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one (ht_ge_one (k + 1)))]
  have hgap : 0 ≤ Φ (x k) - sInf (Set.range Φ) := by
    rw [hinf]
    exact sub_nonneg.mpr (hmin _)
  have hcoef : (t k - 1)^2 ≤ t k^2 - t k := by nlinarith [ht_ge_one k]
  have hαsq : α k^2 * t (k + 1)^2 = (t k - 1)^2 := by
    nlinarith [hαmul]
  rw [← hαsq] at hcoef
  have hscaled := mul_le_mul_of_nonneg_left hstep (sq_nonneg (t (k + 1)))
  rw [hnorm] at hscaled
  have hKgap : t (k + 1)^2 * (Φ (x k) - sInf (Set.range Φ)) ≤
      (t k^2 + t (k + 1)) * (Φ (x k) - sInf (Set.range Φ)) :=
    mul_le_mul_of_nonneg_right (by nlinarith [hK1_all k]) hgap
  have hqvel : 0 ≤ (2 * μ k)⁻¹ * ‖x k - x (k - 1)‖^2 :=
    mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k)))) (sq_nonneg _)
  have hvelcoef : (α k^2 * t (k + 1)^2) *
      ((2 * μ k)⁻¹ * ‖x k - x (k - 1)‖^2) ≤
      (t k^2 - t k) * ((2 * μ k)⁻¹ * ‖x k - x (k - 1)‖^2) :=
    mul_le_mul_of_nonneg_right hcoef hqvel
  ring_nf at hscaled hvelcoef hKgap ⊢
  nlinarith

/-- The IPA endpoint descent estimate for the objective-plus-kinetic energy. -/
private theorem ipa_w_descent_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ : ℕ → ℝ) (f : H → EReal)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k))
    (hμpos : ∀ k, 0 < μ k) (hμmono : Monotone μ) (hgen : IPA x y α μ f M)
    (hfin : ∀ k, 2 ≤ k → f (x k) ≠ ⊤) :
    let Φ := ipaValue f
    ∀ k, 2 ≤ k →
    (Φ (x (k + 1)) - sInf (Set.range Φ) +
      (2 * μ (k + 1))⁻¹ * ‖x k - x (k + 1)‖ ^ 2) -
      (Φ (x k) - sInf (Set.range Φ) +
        (2 * μ k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2) ≤
      -(1 - α k ^ 2) / (2 * μ k) * ‖x k - x (k - 1)‖ ^ 2 := by
  intro Φ k hk
  have hk' : 1 ≤ k := by omega
  have hp := (ipa_three_point_real (M k hk') (y k) (x k) (hfin k hk)).1
  rw [← hgen.x_eq k hk', hgen.y_eq k hk'] at hp
  have hmu : (2 * μ (k + 1))⁻¹ * ‖x k - x (k + 1)‖ ^ 2 ≤
      (2 * μ k)⁻¹ * ‖x k - x (k + 1)‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_right
    · rw [show (2 * μ (k + 1))⁻¹ = 1 / (2 * μ (k + 1)) by ring,
        show (2 * μ k)⁻¹ = 1 / (2 * μ k) by ring]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) (hμpos k))
        (mul_le_mul_of_nonneg_left (hμmono (Nat.le_succ k)) (by norm_num))
    · exact sq_nonneg _
  have hnorm : ‖x k - (x k + α k • (x k - x (k - 1)))‖ ^ 2 =
      α k ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
    have hv : x k - (x k + α k • (x k - x (k - 1))) =
        -α k • (x k - x (k - 1)) := by module
    rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  rw [hnorm] at hp
  have hdiv : -(1 - α k ^ 2) / (2 * μ k) * ‖x k - x (k - 1)‖ ^ 2 =
      (α k ^ 2 - 1) * (2 * μ k)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 := by
    ring
  rw [hdiv]
  have hdrop : 0 ≤ (2 * μ k)⁻¹ *
      ‖x k + α k • (x k - x (k - 1)) - x (k + 1)‖ ^ 2 :=
    mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k)))) (sq_nonneg _)
  have hrev : ‖x (k - 1) - x k‖ ^ 2 = ‖x k - x (k - 1)‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [hrev]
  nlinarith

/-- The IPA extrapolation gives the velocity recurrence used in the endpoint
absorption estimate. -/
private theorem ipa_velocity_recurrence_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ : ℕ → ℝ) (f : H → EReal)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k)) (hgen : IPA x y α μ f M)
    (k : ℕ) (hk : 1 ≤ k) :
    x (k + 1) - x k = (x (k + 1) - y k) + α k • (x k - x (k - 1)) := by
  rw [hgen.y_eq k hk]
  module

private theorem norm_add_sq_le_two_mul_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hinner := real_inner_le_norm u v
  have hsq : 0 ≤ (‖u‖ - ‖v‖) ^ 2 := sq_nonneg _
  rw [norm_add_sq_real]
  nlinarith

/-- A square-form IPA recurrence, retaining the residual explicitly. -/
private theorem ipa_velocity_square_recurrence_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ : ℕ → ℝ) (f : H → EReal)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k)) (hgen : IPA x y α μ f M)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x (k + 1) - x k‖ ^ 2 ≤
      2 * ‖x (k + 1) - y k‖ ^ 2 +
        2 * α k ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
  rw [ipa_velocity_recurrence_local x y α μ f M hgen k hk]
  calc
    ‖(x (k + 1) - y k) + α k • (x k - x (k - 1))‖ ^ 2 ≤
        2 * ‖x (k + 1) - y k‖ ^ 2 +
          2 * ‖α k • (x k - x (k - 1))‖ ^ 2 :=
      norm_add_sq_le_two_mul_local _ _
    _ = 2 * ‖x (k + 1) - y k‖ ^ 2 +
          2 * α k ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      simp [mul_pow, sq_abs]
      ring

/-- A pointwise boundary estimate gives a uniform bound on every finite
prefix.  Keeping this arithmetic telescope separate avoids index-dependent
Hilbert-space algebra in the main proof. -/
private theorem ipa_weighted_velocity_prefix_bound_local (B R V : ℕ → ℝ) (c : ℝ)
    (hB0 : ∀ k, 0 ≤ B k) (_hR0 : ∀ k, 0 ≤ R k) (_hV0 : ∀ k, 0 ≤ V k)
    (hstep : ∀ k, c * V k ≤ B k - B (k + 1) + R k) : ∀ N,
    c * (∑ k ∈ Finset.range N, V k) ≤ B 0 + ∑ k ∈ Finset.range N, R k := by
  intro N
  calc
    c * (∑ k ∈ Finset.range N, V k) = ∑ k ∈ Finset.range N, c * V k := by
      rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range N, (B k - B (k + 1) + R k) := by
      exact Finset.sum_le_sum fun k _ => hstep k
    _ = (B 0 - B N) + ∑ k ∈ Finset.range N, R k := by
      rw [Finset.sum_add_distrib, Finset.sum_range_sub']
    _ ≤ B 0 + ∑ k ∈ Finset.range N, R k := by
      linarith [hB0 N]

/-- A nonnegative antitone sequence with a nonsummably weighted summable
product converges to zero. -/
private theorem antitone_weighted_tendsto_zero_ipa_local (τ ε : ℕ → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hε : ∀ k, 0 ≤ ε k)
    (hmono : Antitone ε) (hdiv : ¬ Summable τ)
    (hsum : Summable (fun k => τ k * ε k)) :
    Filter.Tendsto ε Filter.atTop (nhds 0) := by
  let g : ℕ → ℝ := fun k => τ k * ε k
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (hτ k) (hε k)
  have hsum_g : Summable g := by simpa [g] using hsum
  have hτ_partial : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, τ i)
      Filter.atTop Filter.atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hτ).mp hdiv
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    filter_upwards [] with k
    exact lt_of_lt_of_le hb (hε k)
  · intro a ha
    obtain ⟨K, hK⟩ :=
      (hτ_partial.eventually_gt_atTop ((∑' i, g i) / a)).exists
    have hεK : ε K < a := by
      by_contra hnot
      have haK : a ≤ ε K := le_of_not_gt hnot
      have hprefix : a * (∑ i ∈ Finset.range K, τ i) ≤ ∑' i, g i := by
        calc
          a * (∑ i ∈ Finset.range K, τ i) = ∑ i ∈ Finset.range K, a * τ i := by
            rw [Finset.mul_sum]
          _ ≤ ∑ i ∈ Finset.range K, g i := by
            apply Finset.sum_le_sum
            intro i hi
            have hiK : i ≤ K := Nat.le_of_lt (Finset.mem_range.mp hi)
            calc
              a * τ i ≤ ε K * τ i := mul_le_mul_of_nonneg_right haK (hτ i)
              _ = τ i * ε K := mul_comm _ _
              _ ≤ τ i * ε i := mul_le_mul_of_nonneg_left (hmono hiK) (hτ i)
              _ = g i := rfl
          _ ≤ ∑' i, g i := hsum_g.sum_le_tsum _ (fun i _ => hg_nonneg i)
      have hlarge : (∑' i, g i) / a < ∑ i ∈ Finset.range K, τ i := hK
      have ha0 : 0 < a := ha
      nlinarith [div_lt_iff₀ ha0 |>.mp hlarge]
    filter_upwards [Filter.eventually_atTop.2 ⟨K, fun k hk => hmono hk⟩] with k hk
    exact lt_of_le_of_lt hk hεK

private theorem ipa_rates_core {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : ℕ → H) (α μ t : ℕ → ℝ) (f : H → EReal)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H f (μ k)) (hgen : IPA x y α μ f M)
    (hμpos : ∀ k, 0 < μ k) (hμmono : Monotone μ)
    (hα : ∀ k, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1) (hmin : ∃ z, ∀ v, f z ≤ f v)
    (hαt : ∀ k, 1 ≤ k → α k = (t k - 1) / t (k + 1))
    (hKplus : HasK1Plus t) (ht_ge_one : ∀ k, 1 ≤ t k)
    (hK1_all : ∀ k, t (k + 1)^2 - t k^2 ≤ t (k + 1))
    (ht_div : ¬ Summable t) :
    let Φ := ipaValue f
    Tendsto (fun k => (∑ i ∈ Finset.range (k+1), t i) * (Φ (x k) - sInf (Set.range Φ))) atTop (nhds 0) ∧
    Tendsto (fun k => Real.sqrt ((∑ i ∈ Finset.range (k+1), t i) / μ k) * ‖x k - x (k - 1)‖)
      atTop (nhds 0) ∧
    (BddAbove (Set.range μ) → ∃ z : H, (∀ v, f z ≤ f v) ∧
      ∀ q : H →L[ℝ] ℝ, Tendsto (fun k => q (x k)) atTop (nhds (q z))) := by
  intro Φ
  have hf := (M 1 (by omega)).proper
  obtain ⟨w, hw⟩ := hf.2
  have hwfin : f w ≠ ⊤ := ((ERealFunction.mem_dom_iff f w).mp hw).ne
  have hfin (k : ℕ) (hk : 2 ≤ k) : f (x k) ≠ ⊤ := by
    have hk' : 1 ≤ k - 1 := by omega
    have hx := hgen.x_eq (k - 1) hk'
    rw [show k - 1 + 1 = k by omega] at hx
    rw [hx]
    exact ipa_prox_ne_top (M (k - 1) hk') (y (k - 1)) w hwfin
  let m := (sInf (Set.range f)).toReal
  have hdelta (k : ℕ) : inertialDelta t k = t k^2 - t (k + 1)^2 + t (k + 1) := rfl
  obtain ⟨xstar, hxmin⟩ := hmin
  have hfinmin (z : H) (hz : ∀ v, f z ≤ f v) : f z ≠ ⊤ :=
    ne_top_of_le_ne_top hwfin (hz w)
  have hminreal (z : H) (hz : ∀ v, f z ≤ f v) : Φ z = m := by
    have hs : sInf (Set.range f) = f z :=
      le_antisymm (sInf_le ⟨z, rfl⟩) (le_sInf (by rintro _ ⟨v, rfl⟩; exact hz v))
    dsimp [Φ, ipaValue, m]
    rw [if_neg (hfinmin z hz), hs]
  have hxstar (v : H) : Φ xstar ≤ Φ v := by
    by_cases hv : f v = ⊤
    · rw [hminreal xstar hxmin]
      exact (if_pos hv).symm.le
    · rw [← EReal.coe_le_coe_iff, ipaValue_coe (hfinmin xstar hxmin) (hf.1 _),
        ipaValue_coe hv (hf.1 _)]
      exact hxmin v
  have hinf : sInf (Set.range Φ) = Φ xstar := by
    apply le_antisymm
    · exact csInf_le ⟨Φ xstar, by rintro _ ⟨v, rfl⟩; exact hxstar v⟩ ⟨xstar, rfl⟩
    · exact le_csInf ⟨Φ xstar, ⟨xstar, rfl⟩⟩
        (by rintro _ ⟨v, rfl⟩; exact hxstar v)
  have hgap0 (k : ℕ) : 0 ≤ Φ (x k) - sInf (Set.range Φ) := by
    rw [hinf]
    exact sub_nonneg.mpr (hxstar _)
  have hkin0 (k : ℕ) : 0 ≤ (2 * μ k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2 := by
    exact mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k))))
      (sq_nonneg _)
  have henergy := ipa_energy_inequalities_local x y α μ t f xstar M hμpos hμmono hgen hfin
    (hfinmin xstar hxmin) hαt ht_ge_one hK1_all hdelta hxstar
  have hW := ipa_w_descent_local x y α μ f M hμpos hμmono hgen hfin
  rcases hKplus with ⟨mK, hm0, hm1, hmK⟩
  let gap : ℕ → ℝ := fun k => Φ (x k) - sInf (Set.range Φ)
  let E : ℕ → ℝ := fun k =>
    t k ^ 2 * gap k + (2 * μ k)⁻¹ *
      ‖xstar - x (k - 1) + t k • (x (k - 1) - x k)‖ ^ 2
  let W : ℕ → ℝ := fun k =>
    gap k + (2 * μ k)⁻¹ * ‖x (k - 1) - x k‖ ^ 2
  have hgap : ∀ k, 0 ≤ gap k := fun k => hgap0 k
  have hE0 (k : ℕ) : 0 ≤ E k := by
    dsimp [E]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap k))
      (mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k))))
        (sq_nonneg _))
  have hdelta0 (k : ℕ) : 0 ≤ inertialDelta t k := by
    rw [hdelta k]
    have h := hK1_all k
    linarith
  have hdelta_lower (k : ℕ) (hk : 1 ≤ k) :
      (1 - mK) * t (k + 1) ≤ inertialDelta t k := by
    rw [hdelta k]
    have h := hmK k hk
    nlinarith
  have hdefect0 (k : ℕ) : 0 ≤ inertialDelta t k * gap k :=
    mul_nonneg (hdelta0 k) (hgap k)
  have hres0 (k : ℕ) : 0 ≤ t (k + 1) ^ 2 / (2 * μ k) * ‖x (k + 1) - y k‖ ^ 2 := by
    exact mul_nonneg
      (div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) (hμpos k))))
      (sq_nonneg _)
  have hdefect_step (k : ℕ) (hk : 2 ≤ k) : inertialDelta t k * gap k ≤ E k - E (k + 1) := by
    have h := henergy k hk
    dsimp [E, gap]
    nlinarith [hres0 k]
  have hsum_defect : Summable (fun k => inertialDelta t k * gap k) := by
    apply (summable_nat_add_iff 2).mp
    exact summable_of_nonnegative_le_successive_difference_ipa_local (fun k => E (k + 2))
      (fun k => inertialDelta t (k + 2) * gap (k + 2))
      (fun k => hE0 _) (fun k => hdefect0 _) (fun k => hdefect_step _ (by omega))
  have hsum_gap : Summable (fun k => t (k + 1) * gap k) :=
    (summable_nat_add_iff 1).mp
      (summable_shifted_gap_ipa_local t (inertialDelta t) gap mK hm1
        (fun k => le_trans zero_le_one (ht_ge_one k)) hgap hdelta_lower hsum_defect)
  have hW0 (k : ℕ) : 0 ≤ W k := by
    dsimp [W]
    exact add_nonneg (hgap k)
      (mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k))))
        (sq_nonneg _))
  have hWstep (k : ℕ) (hk : 2 ≤ k) : W (k + 1) ≤ W k := by
    have h := hW k hk
    have ha0 := (hα k (by omega)).1
    have ha1 := (hα k (by omega)).2
    have hcoef : -(1 - α k ^ 2) / (2 * μ k) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · nlinarith
      · exact le_of_lt (mul_pos (by norm_num) (hμpos k))
    have hterm : -(1 - α k ^ 2) / (2 * μ k) * ‖x k - x (k - 1)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoef (sq_nonneg _)
    dsimp [W]
    nlinarith
  let Eaux : ℕ → ℝ := fun k =>
    t k ^ 2 * gap k + t k ^ 2 / (2 * μ k) * ‖x k - x (k - 1)‖ ^ 2
  let a : ℕ → ℝ := fun k => t (k + 1) * gap k
  let v : ℕ → ℝ := fun k =>
    t k / (2 * μ k) * ‖x k - x (k - 1)‖ ^ 2
  have hEaux0 (k : ℕ) : 0 ≤ Eaux k := by
    dsimp [Eaux]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap k))
      (mul_nonneg (div_nonneg (sq_nonneg _)
        (le_of_lt (mul_pos (by norm_num) (hμpos k)))) (sq_nonneg _))
  have ha0 (k : ℕ) : 0 ≤ a k :=
    mul_nonneg (le_trans zero_le_one (ht_ge_one _)) (hgap _)
  have hv0 (k : ℕ) : 0 ≤ v k :=
    mul_nonneg (div_nonneg (le_trans zero_le_one (ht_ge_one _))
      (le_of_lt (mul_pos (by norm_num) (hμpos _)))) (sq_nonneg _)
  have htail_step (k : ℕ) (hk : 2 ≤ k) : Eaux (k + 1) - a k + v k ≤ Eaux k := by
    simpa [Eaux, a, v, gap, norm_sub_rev] using
      ipa_tail_energy_descent_local x y α μ t f xstar M hμpos hμmono hgen hfin
        hαt ht_ge_one hK1_all hxstar k hk
  have hsum_vel : Summable v := by
    apply (summable_nat_add_iff 2).mp
    exact summable_from_tail_energy_ipa_local (fun k => Eaux (k + 2))
      (fun k => a (k + 2)) (fun k => v (k + 2)) (fun k => hEaux0 _) (fun k => ha0 _)
      (fun k => hv0 _) ((summable_nat_add_iff 2).mpr (by simpa [a] using hsum_gap))
      (fun k => htail_step _ (by omega))
  have ht_succ_le_two (k : ℕ) : t (k + 1) ≤ 2 * t k := by
    have h := hK1_all k
    have htk := ht_ge_one k
    have htks := ht_ge_one (k + 1)
    nlinarith
  have hsum_vel_shift : Summable (fun j => t (j + 2) *
      (2 * μ (j + 1))⁻¹ * ‖x j - x (j + 1)‖ ^ 2) := by
    have hs : Summable (fun j => 2 * (t (j + 1) /
        (2 * μ (j + 1)) * ‖x (j + 1) - x j‖ ^ 2)) := by
      simpa [v, Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        mul_assoc] using (hsum_vel.comp_injective Nat.succ_injective).mul_left 2
    refine Summable.of_nonneg_of_le ?_ ?_ hs
    · intro j
      exact mul_nonneg (mul_nonneg (le_trans zero_le_one (ht_ge_one _))
        (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos _))))) (sq_nonneg _)
    · intro j
      have ht := ht_succ_le_two (j + 1)
      have hq : 0 ≤ (2 * μ (j + 1))⁻¹ * ‖x (j + 1) - x j‖ ^ 2 :=
        mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos _)))) (sq_nonneg _)
      rw [norm_sub_rev (x j) (x (j + 1))]
      calc
        t (j + 2) * (2 * μ (j + 1))⁻¹ * ‖x (j + 1) - x j‖ ^ 2 =
            t (j + 2) * ((2 * μ (j + 1))⁻¹ * ‖x (j + 1) - x j‖ ^ 2) := by ring
        _ ≤ (2 * t (j + 1)) * ((2 * μ (j + 1))⁻¹ * ‖x (j + 1) - x j‖ ^ 2) :=
          mul_le_mul_of_nonneg_right ht hq
        _ = 2 * (t (j + 1) / (2 * μ (j + 1)) * ‖x (j + 1) - x j‖ ^ 2) := by ring
  have hsum_W : Summable (fun j => t (j + 3) * W (j + 2)) := by
    have h₁ := (summable_nat_add_iff 2).mpr hsum_gap
    have h₂ := (summable_nat_add_iff 1).mpr hsum_vel_shift
    simpa [W, mul_add, mul_assoc, Nat.add_assoc] using h₁.add h₂
  have hshift_div : ¬ Summable (fun j => t (j + 3)) :=
    fun hs => ht_div ((summable_nat_add_iff 3).mp hs)
  have hWanti : Antitone (fun j => W (j + 2)) :=
    antitone_nat_of_succ_le fun k => by simpa [Nat.add_right_comm] using hWstep (k + 2) (by omega)
  have hshift_rate : Tendsto (fun k =>
      (∑ i ∈ Finset.Icc 1 k, t (i + 3)) * W (k + 2)) atTop (nhds 0) :=
    weighted_summability_rate (fun j => t (j + 3)) (fun j => W (j + 2))
      (fun j => le_trans zero_le_one (ht_ge_one _)) (fun j => hW0 _) hWanti hshift_div hsum_W
  have hWzero : Tendsto W atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat 2).mp
    exact antitone_weighted_tendsto_zero_ipa_local (fun j => t (j + 3))
      (fun j => W (j + 2)) (fun j => le_trans zero_le_one (ht_ge_one _))
      (fun j => hW0 _) hWanti hshift_div hsum_W
  let S (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), t i
  have hS0 (k : ℕ) : 0 ≤ S k := by
    exact Finset.sum_nonneg fun i _ => zero_le_one.trans (ht_ge_one i)
  have hsum_shift (n : ℕ) :
      S (n + 3) = S 3 + ∑ i ∈ Finset.Icc 1 n, t (i + 3) := by
    have heq : ∑ i ∈ Finset.Icc 1 n, t (i + 3) =
        ∑ i ∈ Finset.range n, t (i + 4) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, Nat.add_assoc]
      exact Finset.sum_congr rfl (fun i _ => congrArg t (by omega))
    rw [heq]
    change (∑ i ∈ Finset.range (n + 4), t i) =
      (∑ i ∈ Finset.range 4, t i) + ∑ i ∈ Finset.range n, t (i + 4)
    rw [Nat.add_comm n 4, Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl (fun i _ => congrArg t (Nat.add_comm _ _)))
  have hprefix_tail : Tendsto (fun n => S (n + 3) * W (n + 2)) atTop (nhds 0) := by
    have hfixed : Tendsto (fun n => S 3 * W (n + 2)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (hWzero.comp (tendsto_add_atTop_nat 2))
    refine (show Tendsto (fun n => S 3 * W (n + 2) +
      (∑ i ∈ Finset.Icc 1 n, t (i + 3)) * W (n + 2)) atTop (nhds 0) from
        by simpa using hfixed.add hshift_rate).congr' (Eventually.of_forall fun n => ?_)
    change _ = S (n + 3) * W (n + 2)
    rw [← add_mul, hsum_shift n]
  have hSW : Tendsto (fun k => S k * W k) atTop (nhds 0) := by
    apply (tendsto_add_atTop_iff_nat 2).mp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprefix_tail
    · intro n; exact mul_nonneg (hS0 _) (hW0 _)
    · intro n
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => zero_le_one.trans (ht_ge_one i))) (hW0 _)
  have hgap_le_W (k : ℕ) : gap k ≤ W k := by
    dsimp [W]
    exact le_add_of_nonneg_right (hkin0 k)
  have hkin_le_W (k : ℕ) :
      (2 * μ k)⁻¹ * ‖x k - x (k - 1)‖ ^ 2 ≤ W k := by
    dsimp [W]
    rw [norm_sub_rev]
    exact le_add_of_nonneg_left (hgap k)
  have hgap_rate : Filter.Tendsto (fun k => S k * gap k) Filter.atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSW
    · intro k; exact mul_nonneg (hS0 k) (hgap k)
    · intro k; exact mul_le_mul_of_nonneg_left (hgap_le_W k) (hS0 k)
  have hupper : Filter.Tendsto (fun k => 2 * S k * W k) Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using tendsto_const_nhds.mul hSW
  have hvelocity_rate : Filter.Tendsto (fun k =>
      Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) Filter.atTop (nhds 0) := by
    apply tendsto_zero_of_tendsto_sq_zero_ipa_local
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · intro k; exact sq_nonneg _
    · intro k
      have hμ_ne : μ k ≠ 0 := ne_of_gt (hμpos k)
      have hdiv0 : 0 ≤ S k / μ k := div_nonneg (hS0 k) (le_of_lt (hμpos k))
      calc
        (Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) ^ 2 =
            (S k / μ k) * ‖x k - x (k - 1)‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hdiv0]
        _ = 2 * S k * ((2 * μ k)⁻¹ * ‖x k - x (k - 1)‖ ^ 2) := by field_simp
        _ ≤ 2 * S k * W k :=
          mul_le_mul_of_nonneg_left (hkin_le_W k) (mul_nonneg (by norm_num) (hS0 k))
  refine ⟨?_, ?_, ?_⟩
  · simpa [S, gap] using hgap_rate
  · simpa [S] using hvelocity_rate
  · intro hmu_bdd
    rcases hmu_bdd with ⟨C, hC⟩
    have hC0 : 0 ≤ C := le_trans (le_of_lt (hμpos 0)) (hC ⟨0, rfl⟩)
    have htbound : ∀ k, t k ^ 2 ≤ t 0 ^ 2 + S k := by
      intro k
      induction k with
      | zero =>
        simp [S]
        nlinarith [ht_ge_one 0]
      | succ k ih =>
        rw [show S (k + 1) = S k + t (k + 1) by
          dsimp [S]
          rw [Finset.sum_range_succ]]
        nlinarith [hK1_all k]
    have hscaled : Filter.Tendsto (fun k => t k * ‖x k - x (k - 1)‖)
        Filter.atTop (nhds 0) := by
      apply tendsto_zero_of_tendsto_sq_zero_ipa_local
      have hvsq : Filter.Tendsto (fun k =>
          (Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) ^ 2)
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using hvelocity_rate.pow 2
      have hright : Filter.Tendsto (fun k =>
          (C * (t 0 ^ 2 + 1)) *
            (Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) ^ 2)
          Filter.atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul hvsq
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
      · intro k; exact sq_nonneg _
      · intro k
        have hSone : 1 ≤ S k := by
          dsimp [S]
          have ht0 : 0 ≤ t 0 := le_trans zero_le_one (ht_ge_one 0)
          have hmem : 0 ∈ Finset.range (k + 1) := by simp
          exact le_trans (ht_ge_one 0) (Finset.single_le_sum (fun i _ =>
            le_trans zero_le_one (ht_ge_one i)) hmem)
        have hsqroot : (Real.sqrt (S k / μ k)) ^ 2 = S k / μ k :=
          Real.sq_sqrt (div_nonneg (hS0 k) (le_of_lt (hμpos k)))
        have hμle : μ k ≤ C := hC (Set.mem_range_self k)
        have ht2 := htbound k
        change (t k * ‖x k - x (k - 1)‖) ^ 2 ≤
          C * (t 0 ^ 2 + 1) * (Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) ^ 2
        calc
          (t k * ‖x k - x (k - 1)‖) ^ 2 =
              t k ^ 2 * ‖x k - x (k - 1)‖ ^ 2 := by rw [mul_pow]
          _ ≤ (t 0 ^ 2 + S k) * ‖x k - x (k - 1)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)
          _ ≤ C * (t 0 ^ 2 + 1) * ((S k / μ k) * ‖x k - x (k - 1)‖ ^ 2) := by
            have hCS : μ k ≤ C * S k := by
              nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hSone)]
            have hsqCS : 0 ≤ t 0 ^ 2 * (C * S k - μ k) :=
              mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hCS)
            have hSμ : 0 ≤ S k * (C - μ k) :=
              mul_nonneg (hS0 k) (sub_nonneg.mpr hμle)
            have hcoef : t 0 ^ 2 + S k ≤ C * (t 0 ^ 2 + 1) * (S k / μ k) := by
              rw [show C * (t 0 ^ 2 + 1) * (S k / μ k) =
                (C * (t 0 ^ 2 + 1) * S k) / μ k by ring]
              apply (le_div_iff₀ (hμpos k)).mpr
              nlinarith
            convert mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x k - x (k - 1)‖) using 1; ring
          _ = C * (t 0 ^ 2 + 1) *
              (Real.sqrt (S k / μ k) * ‖x k - x (k - 1)‖) ^ 2 := by
            rw [mul_pow, hsqroot]
    let Smin : Set H := {u | ∀ v, f u ≤ f v}
    have hdist : ∀ w ∈ Smin, ∃ r : ℝ,
        Filter.Tendsto (fun k => ‖x k - w‖) Filter.atTop (nhds r) := by
      intro w hw
      let Ew : ℕ → ℝ := fun k =>
        t k ^ 2 * gap k + (2 * μ k)⁻¹ *
          ‖w - x (k - 1) + t k • (x (k - 1) - x k)‖ ^ 2
      have hEw0 (k : ℕ) : 0 ≤ Ew k := by
        dsimp [Ew]
        exact add_nonneg (mul_nonneg (sq_nonneg _) (hgap k))
          (mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) (hμpos k))))
            (sq_nonneg _))
      have hEwanti : Antitone (fun k => Ew (k + 2)) := by
        apply antitone_nat_of_succ_le
        intro j
        let k := j + 2
        have hw' (v : H) : Φ w ≤ Φ v := by rw [hminreal w hw, ← hminreal xstar hxmin]; exact hxstar v
        have he := ipa_energy_inequalities_local x y α μ t f w M hμpos hμmono hgen hfin
          (hfinmin w hw) hαt ht_ge_one hK1_all hdelta hw' k (by omega)
        change Ew (k + 1) ≤ Ew k
        dsimp [Ew, gap]
        nlinarith [hdelta0 k, hgap k, hres0 k]
      have hEwbelow : BddBelow (Set.range (fun k => Ew (k + 2))) :=
        ⟨0, fun _ ⟨k, hk⟩ => hk ▸ hEw0 _⟩
      let e : ℝ := sInf (Set.range (fun k => Ew (k + 2)))
      have hEw : Filter.Tendsto Ew Filter.atTop (nhds e) :=
        (tendsto_add_atTop_iff_nat 2).mp (tendsto_atTop_ciInf hEwanti hEwbelow)
      have hpotential : Filter.Tendsto (fun k => t k ^ 2 * gap k)
          Filter.atTop (nhds 0) := by
        have hright : Filter.Tendsto (fun k =>
            t 0 ^ 2 * W k + S k * W k) Filter.atTop (nhds 0) := by
          simpa using (tendsto_const_nhds.mul hWzero).add hSW
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright
        · intro k; exact mul_nonneg (sq_nonneg _) (hgap k)
        · intro k
          calc
            t k ^ 2 * gap k ≤ (t 0 ^ 2 + S k) * gap k :=
              mul_le_mul_of_nonneg_right (htbound k) (hgap k)
            _ ≤ (t 0 ^ 2 + S k) * W k :=
              mul_le_mul_of_nonneg_left (hgap_le_W k)
                (add_nonneg (sq_nonneg _) (hS0 k))
            _ = t 0 ^ 2 * W k + S k * W k := by ring
      let a : ℕ → H := fun k => w - x (k - 1) + t k • (x (k - 1) - x k)
      let b : ℕ → H := fun k => w - x (k - 1)
      have hweight : Filter.Tendsto (fun k => (2 * μ k)⁻¹ * ‖a k‖ ^ 2)
          Filter.atTop (nhds e) := by
        convert hEw.sub hpotential using 1 <;> simp [Ew, a]
      have hμconv : Filter.Tendsto μ Filter.atTop (nhds (sSup (Set.range μ))) :=
        tendsto_atTop_ciSup hμmono ⟨C, fun _ hk => hC hk⟩
      have hsq : Filter.Tendsto (fun k => ‖a k‖ ^ 2) Filter.atTop
          (nhds ((2 * sSup (Set.range μ)) * e)) := by
        have hfac : Filter.Tendsto (fun k : ℕ => 2 * μ k) Filter.atTop
            (nhds (2 * sSup (Set.range μ))) :=
          (show Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 2)
            from tendsto_const_nhds).mul hμconv
        have h := hfac.mul hweight
        refine h.congr' (Filter.Eventually.of_forall fun k => ?_)
        field_simp [ne_of_gt (hμpos k)]
      have ha : Filter.Tendsto (fun k => ‖a k‖) Filter.atTop
          (nhds (Real.sqrt ((2 * sSup (Set.range μ)) * e))) := by
        refine ((Real.continuous_sqrt.tendsto _).comp hsq).congr'
          (Filter.Eventually.of_forall fun k => ?_)
        change Real.sqrt (‖a k‖ ^ 2) = ‖a k‖
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hab : Filter.Tendsto (fun k => ‖a k - b k‖) Filter.atTop (nhds 0) := by
        refine hscaled.congr' (Filter.Eventually.of_forall fun k => ?_)
        dsimp [a, b]
        rw [show w - x (k - 1) + t k • (x (k - 1) - x k) - (w - x (k - 1)) =
          t k • (x (k - 1) - x k) by module, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (le_trans zero_le_one (ht_ge_one k)), norm_sub_rev]
      have hb : Filter.Tendsto (fun k => ‖b k‖) Filter.atTop
          (nhds (Real.sqrt ((2 * sSup (Set.range μ)) * e))) := by
        have habs : Filter.Tendsto (fun k => |‖a k‖ - ‖b k‖|) Filter.atTop (nhds 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hab
          · intro k; exact abs_nonneg _
          · intro k; exact abs_norm_sub_norm_le _ _
        have hd : Filter.Tendsto (fun k => ‖a k‖ - ‖b k‖) Filter.atTop (nhds 0) := by
          apply tendsto_zero_iff_norm_tendsto_zero.mpr
          simpa [Real.norm_eq_abs] using habs
        simpa using ha.sub hd
      refine ⟨Real.sqrt ((2 * sSup (Set.range μ)) * e), ?_⟩
      simpa [b, norm_sub_rev, Nat.add_sub_cancel] using hb.comp (Filter.tendsto_add_atTop_nat 1)
    have hcluster : ∀ z : H,
        IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x k))
          (toWeakSpace ℝ H z) → z ∈ Smin := by
      rintro z ⟨φ, hφmono, hφweak⟩
      have hzle (ε : ℝ) (hε : 0 < ε) : f z ≤ (↑(m + ε) : EReal) := by
        let Cε : Set H := {u | f u ≤ (↑(m + ε) : EReal)}
        have hgapφ : Tendsto (fun n => gap (φ n)) atTop (nhds 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (hWzero.comp hφmono.tendsto_atTop)
          · intro n; exact hgap (φ n)
          · intro n; exact hgap_le_W (φ n)
        have hmem : ∀ᶠ n in atTop, x (φ n) ∈ Cε := by
          filter_upwards [hgapφ.eventually (eventually_lt_nhds hε),
            hφmono.tendsto_atTop.eventually (eventually_ge_atTop (2 : ℕ))] with n hn h₂
          change f (x (φ n)) ≤ (↑(m + ε) : EReal)
          rw [← ipaValue_coe (hfin (φ n) h₂) (hf.1 _), EReal.coe_le_coe_iff]
          dsimp only [gap] at hn
          rw [hinf, hminreal xstar hxmin] at hn
          simpa [add_comm ε m] using (sub_lt_iff_lt_add.mp hn).le
        have hCclosed : IsClosed Cε := (M 1 (by omega)).lower_semicontinuous.isClosed_preimage _
        have hCconvex : Convex ℝ Cε := by
          intro p hp q hq a b ha hb hab
          change f (a • p + b • q) ≤ (↑(m + ε) : EReal)
          have h := (M 1 (by omega)).convex p q a b ha hb hab
          refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr ha))
            (mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr hb))).trans_eq ?_)
          rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← add_mul, hab, one_mul]
        obtain ⟨N, hN⟩ := eventually_atTop.1 hmem
        exact mem_of_tendsto_weakly_of_isClosed_convex hCclosed hCconvex
          (fun n => hN (n + N) (Nat.le_add_left N n)) (hφweak.comp (tendsto_add_atTop_nat N))
      have hzfin : f z ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hzle 1 zero_lt_one)
      have hzreal : Φ z ≤ m := by
        apply le_of_forall_pos_le_add
        intro ε hε
        rw [← EReal.coe_le_coe_iff, ipaValue_coe hzfin (hf.1 _)]
        exact hzle ε hε
      intro v
      have hzmin : f z ≤ f xstar := by
        rw [← ipaValue_coe hzfin (hf.1 _), ← ipaValue_coe (hfinmin xstar hxmin) (hf.1 _),
          EReal.coe_le_coe_iff]
        change Φ z ≤ Φ xstar
        rw [hminreal xstar hxmin]
        exact hzreal
      exact hzmin.trans (hxmin v)
    obtain ⟨z, hzS, hxweak⟩ := opial_sequence_converges Smin x ⟨xstar, hxmin⟩ hdist hcluster
    refine ⟨z, hzS, ?_⟩
    intro q
    have hinner := (weakConvergence_iff_forall_tendsto_inner_right x z).mp hxweak
      ((InnerProductSpace.toDual ℝ H).symm q)
    simpa only [← InnerProductSpace.toDual_symm_apply, real_inner_comm] using hinner

/-- The IPA rates and weak convergence at the zero-envelope endpoint. -/
theorem ipa_rates_and_weak_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x y : ℕ → H) (α μ : ℕ → ℝ) (Φ : H → EReal)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k)) (hgen : IPA x y α μ Φ M)
    (hmin : ∃ w, ∀ v, Φ w ≤ Φ v) (hα : ∀ k, 1 ≤ k → 0 ≤ α k ∧ α k ≤ 1)
    (hK0 : HasK0 α) (hK : HasK1Plus (inertialT α))
    (hμmono : MonotoneOn μ (Set.Ici 1)) :
    let S (n : ℕ) := ∑ i ∈ Finset.range (n + 1), inertialT α (i + 1)
    Tendsto (fun n => S n * ((Φ (x (n + 1))).toReal - (sInf (Set.range Φ)).toReal))
      atTop (nhds 0) ∧
    Tendsto (fun n => Real.sqrt (S n / μ (n + 1)) * ‖x (n + 1) - x n‖)
      atTop (nhds 0) ∧
    (BddAbove (Set.range (fun n : ℕ => μ (n + 1))) →
      ∃ z : H, (∀ v, Φ z ≤ Φ v) ∧
        ∀ q : H →L[ℝ] ℝ, Tendsto (fun k => q (x k)) atTop (nhds (q z))) := by
  intro S
  let t (k : ℕ) := inertialT α (max 1 k)
  let ν (k : ℕ) := μ (max 1 k)
  have ht (k : ℕ) (hk : 1 ≤ k) : t k = inertialT α k := by simp [t, max_eq_right hk]
  have hν (k : ℕ) (hk : 1 ≤ k) : ν k = μ k := by simp [ν, max_eq_right hk]
  let N (k : ℕ) (hk : 1 ≤ k) : ExtendedMoreauData H Φ (ν k) := (hν k hk).symm ▸ M k hk
  have hgen' : IPA x y α ν Φ N := by
    refine ⟨hgen.y_eq, fun k hk => (hgen.x_eq k hk).trans ?_⟩
    have hcast {s u : ℝ} (e : s = u) (D : ExtendedMoreauData H Φ s) :
        (e ▸ D : ExtendedMoreauData H Φ u).prox = D.prox := by
      subst u
      rfl
    change _ = ((hν k hk).symm ▸ M k hk : ExtendedMoreauData H Φ (ν k)).prox (y k)
    rw [hcast]
  have hνpos (k : ℕ) : 0 < ν k := (M (max 1 k) (le_max_left _ _)).parameter_pos
  have hνmono : Monotone ν := fun i j hij =>
    hμmono (Set.mem_Ici.2 (le_max_left _ _)) (Set.mem_Ici.2 (le_max_left _ _))
      (max_le_max le_rfl hij)
  have ht1 (k : ℕ) : 1 ≤ t k := by
    change 1 ≤ 1 + _
    apply le_add_of_nonneg_right
    apply tsum_nonneg
    intro l
    split
    · exact Finset.prod_nonneg fun j hj =>
        (hα j ((le_max_left 1 k).trans (Finset.mem_Icc.mp hj).1)).1
    · rfl
  have hK' : HasK1Plus t := by
    obtain ⟨c, hc0, hc1, hc⟩ := hK
    refine ⟨c, hc0, hc1, fun k hk => ?_⟩
    rw [ht k hk, ht (k + 1) (by omega)]
    exact hc k hk
  have hK1 (k : ℕ) : t (k + 1)^2 - t k^2 ≤ t (k + 1) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨c, _, hc1, hc⟩ := hK'
      exact (hc k hk).trans (mul_le_of_le_one_left ((ht1 _).trans' zero_le_one) hc1.le)
    · have : k = 0 := by omega
      subst k
      simpa [t] using (zero_le_one.trans (ht1 1))
  have ht_div : ¬ Summable t := by
    intro h
    obtain ⟨k, hk⟩ := eventually_atTop.1 (h.tendsto_atTop_zero.eventually (eventually_lt_nhds zero_lt_one))
    exact (not_lt_of_ge (ht1 k)) (hk k le_rfl)
  have hαt (k : ℕ) (hk : 1 ≤ k) : α k = (t k - 1) / t (k + 1) := by
    let a (j : ℕ) := if 1 ≤ j then α j else 0
    have ha (j : ℕ) : 0 ≤ a j := by
      by_cases hj : 1 ≤ j <;> simp [a, hj, hα]
    have he (j : ℕ) (hj : 1 ≤ j) (l : ℕ) :
        (if j ≤ l then ∏ i ∈ Finset.Icc j l, a i else 0) =
        (if j ≤ l then ∏ i ∈ Finset.Icc j l, α i else 0) := by
      split_ifs
      · exact Finset.prod_congr rfl (fun i hi => if_pos (hj.trans (Finset.mem_Icc.mp hi).1))
      · rfl
    have haK : HasK0 a := fun j hj => by simpa only [he j hj] using hK0 j hj
    have hta (j : ℕ) (hj : 1 ≤ j) : inertialT a j = t j := by
      rw [ht j hj]
      simp only [inertialT, he j hj]
    simpa only [show a k = α k from if_pos hk, hta k hk, hta (k + 1) (by omega)] using
      (inertialT_recurrence a ha haK k hk).2
  obtain ⟨hval, hvel, hweak⟩ :=
    ipa_rates_core x y α ν t Φ N hgen' hνpos hνmono hα hmin hαt hK' ht1 hK1 ht_div
  let S' (k : ℕ) := ∑ i ∈ Finset.range (k + 1), t i
  have hSp (n : ℕ) : 0 ≤ S n :=
    Finset.sum_nonneg fun i _ => zero_le_one.trans (by simpa [ht (i + 1) (by omega)] using ht1 (i + 1))
  have hS (n : ℕ) : S' (n + 1) = S n + t 0 := by
    dsimp [S']
    rw [Finset.sum_range_succ']
    congr 1
  obtain ⟨w, hw⟩ := hmin
  have hf := (M 1 (by omega)).proper
  obtain ⟨v, hv⟩ := hf.2
  have hwfin : Φ w ≠ ⊤ :=
    ((hw v).trans_lt ((ERealFunction.mem_dom_iff Φ v).mp hv)).ne
  have hinf : sInf (Set.range Φ) = Φ w :=
    le_antisymm (sInf_le ⟨w, rfl⟩) (le_sInf (by rintro _ ⟨z, rfl⟩; exact hw z))
  have hmin' (z : H) : (Φ w).toReal ≤ ipaValue Φ z := by
    by_cases hz : Φ z = ⊤
    · simp [ipaValue, hz, hinf]
    · rw [ipaValue, if_neg hz]
      exact EReal.toReal_le_toReal (hw z) (hf.1 _) hz
  have hinf' : sInf (Set.range (ipaValue Φ)) = (sInf (Set.range Φ)).toReal := by
    rw [hinf, ← show ipaValue Φ w = (Φ w).toReal by simp [ipaValue, hwfin]]
    exact le_antisymm
      (csInf_le ⟨(Φ w).toReal, by rintro _ ⟨z, rfl⟩; exact hmin' z⟩ ⟨w, rfl⟩)
      (le_csInf ⟨ipaValue Φ w, ⟨w, rfl⟩⟩
        (by rintro _ ⟨z, rfl⟩; simpa [ipaValue, hwfin] using hmin' z))
  have htail (n : ℕ) (hn : 1 ≤ n) : Φ (x (n + 1)) ≠ ⊤ := by
    rw [hgen.x_eq n hn]
    exact ipa_prox_ne_top (M n hn) (y n) w hwfin
  refine ⟨?_, ?_, ?_⟩
  · have hb := hval.comp (tendsto_add_atTop_nat 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      exact mul_nonneg (hSp n) (sub_nonneg.mpr
        (hinf.symm ▸ EReal.toReal_le_toReal (hw (x (n + 1))) (hf.1 _) (htail n hn)))
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      change _ ≤ S' (n + 1) * (ipaValue Φ (x (n + 1)) - sInf (Set.range (ipaValue Φ)))
      rw [hinf', ipaValue, if_neg (htail n hn), hS]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (zero_le_one.trans (ht1 0)))
        (sub_nonneg.mpr (hinf.symm ▸ EReal.toReal_le_toReal (hw _) (hf.1 _) (htail n hn)))
  · have hb := hvel.comp (tendsto_add_atTop_nat 1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    · intro n
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    · intro n
      change _ ≤ Real.sqrt (S' (n + 1) / ν (n + 1)) * ‖x (n + 1) - x ((n + 1) - 1)‖
      rw [Nat.add_sub_cancel, hν _ (by omega), hS]
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (zero_le_one.trans (ht1 0))) (M (n + 1) (by omega)).parameter_pos.le))
        (norm_nonneg _)
  · rintro ⟨C, hC⟩
    apply hweak
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    have he : max 1 k - 1 + 1 = max 1 k := Nat.sub_add_cancel (le_max_left _ _)
    simpa [ν, he] using hC (Set.mem_range_self (f := fun n : ℕ => μ (n + 1)) (max 1 k - 1))
