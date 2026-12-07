import Mathlib
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.algo_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.lem_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_lem_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_lem_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_1
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_2
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_3
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_def_4
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_5
import TheoremLib.Burke_Variable_Metric_Proximal_Point_2000.items.ext_thm_1

namespace BurkeVariableMetric

open scoped InnerProductSpace

private theorem broyden_inverse_formula
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A H Ap Hp : E →L[ℝ] E) (s y : E) (hs : s ≠ 0)
    (hAH : ∀ x, A (H x) = x) (hHA : ∀ x, H (A x) = x)
    (hAp : ∀ x, Ap x = A x + (⟪s, x⟫_ℝ / ‖s‖ ^ 2) • (y - A s))
    (hden : ⟪s, H y⟫_ℝ ≠ 0)
    (hHp : ∀ x, Hp x = H x + (⟪s, H x⟫_ℝ / ⟪s, H y⟫_ℝ) • (s - H y)) :
    (∀ x, Ap (Hp x) = x) ∧ (∀ x, Hp (Ap x) = x) := by
  have hs2 : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hs)
  constructor
  · intro x
    let c := ⟪s, H x⟫_ℝ / ⟪s, H y⟫_ℝ
    have hcx : c * ⟪s, H y⟫_ℝ = ⟪s, H x⟫_ℝ :=
      div_mul_cancel₀ _ hden
    have hcoef : ⟪s, Hp x⟫_ℝ / ‖s‖ ^ 2 = c := by
      apply (div_eq_iff hs2).2
      rw [hHp x]
      change ⟪s, H x + c • (s - H y)⟫_ℝ = _
      rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [hcx]
    rw [hAp, hcoef, hHp x]
    change A (H x + c • (s - H y)) + c • (y - A s) = x
    rw [map_add, map_smul, map_sub, hAH, hAH]
    simp only [smul_sub]
    abel
  · intro x
    let c := ⟪s, x⟫_ℝ / ‖s‖ ^ 2
    have hcx : c * ‖s‖ ^ 2 = ⟪s, x⟫_ℝ := div_mul_cancel₀ _ hs2
    have hHAp : H (Ap x) = x + c • (H y - s) := by
      rw [hAp]
      change H (A x + c • (y - A s)) = _
      rw [map_add, map_smul, map_sub, hHA, hHA]
    have hcoef : ⟪s, H (Ap x)⟫_ℝ / ⟪s, H y⟫_ℝ = c := by
      apply (div_eq_iff hden).2
      rw [hHAp, inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [hcx]
    rw [hHp, hcoef, hHAp]
    simp only [smul_sub]
    abel

private theorem broyden_denominator_ne_of_direct_injective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A H Ap : E →L[ℝ] E) (s y : E) (hs : s ≠ 0)
    (hAH : ∀ x, A (H x) = x)
    (hAp : ∀ x, Ap x = A x + (⟪s, x⟫_ℝ / ‖s‖ ^ 2) • (y - A s))
    (hinj : Function.Injective Ap) : ⟪s, H y⟫_ℝ ≠ 0 := by
  intro hzero
  have hs2 : ‖s‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hs)
  have hApHy : Ap (H y) = y := by
    rw [hAp, hzero, zero_div, zero_smul, add_zero, hAH]
  have hAps : Ap s = y := by
    rw [hAp, real_inner_self_eq_norm_sq, div_self hs2, one_smul]
    abel
  have heq := hinj (hAps.trans hApHy.symm)
  have hi := congrArg (fun x => ⟪s, x⟫_ℝ) heq
  change ⟪s, s⟫_ℝ = ⟪s, H y⟫_ℝ at hi
  rw [real_inner_self_eq_norm_sq, hzero] at hi
  exact hs2 hi


open Filter

/-- A restart with a controlled direct-metric error keeps the inverse Broyden update active. -/
private theorem broyden_stable_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (H : ℕ → E →L[ℝ] E) (s y : ℕ → E) (A₀ G : E →L[ℝ] E)
    (hstart : (∀ x, A₀ (H 0 x) = x) ∧ (∀ x, H 0 (A₀ x) = x))
    (hs : ∀ n, s n ≠ 0)
    (hupdate : ∀ n x, if ⟪s n, H n (y n)⟫_ℝ = 0 then H (n + 1) x = H n x else
      H (n + 1) x = H n x + (⟪s n, H n x⟫_ℝ / ⟪s n, H n (y n)⟫_ℝ) • (s n - H n (y n)))
    (hsum : Summable fun n => ‖y n - G (s n)‖ / ‖s n‖)
    (hbudget : ‖ContinuousLinearMap.id ℝ E - G‖ + ‖A₀ - G‖ +
      ∑' n, ‖y n - G (s n)‖ / ‖s n‖ < 1) :
    ∃ A : ℕ → E →L[ℝ] E,
      (∀ n x, A (n + 1) x = A n x + (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • (y n - A n (s n))) ∧
      (∀ n, ⟪s n, H n (y n)⟫_ℝ ≠ 0) ∧
      (∀ n, (∀ x, A n (H n x) = x) ∧ (∀ x, H n (A n x) = x)) ∧
      Bornology.IsBounded (Set.range A) ∧ Bornology.IsBounded (Set.range H) := by
  let A : ℕ → E →L[ℝ] E := fun n =>
    Nat.rec A₀ (fun n M => M + (‖s n‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (y n - M (s n)) (s n)) n
  let ρ := ‖ContinuousLinearMap.id ℝ E - G‖ + ‖A₀ - G‖ + ∑' n, ‖y n - G (s n)‖ / ‖s n‖
  have hρ : ρ < 1 := hbudget
  have hρ₀ : 0 ≤ ρ := by
    dsimp [ρ]
    exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (tsum_nonneg fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hrec (n : ℕ) (x : E) :
      A (n + 1) x = A n x + (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • (y n - A n (s n)) := by
    change (A n + (‖s n‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (y n - A n (s n)) (s n)) x = _
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      InnerProductSpace.rankOne_apply, smul_smul]
    simp only [div_eq_mul_inv, mul_comm]
  have herror (n : ℕ) : ‖A n - G‖ ≤ ‖A₀ - G‖ + ∑' j, ‖y j - G (s j)‖ / ‖s j‖ := by
    cases n with
    | zero =>
        change ‖A₀ - G‖ ≤ _
        exact le_add_of_nonneg_right (tsum_nonneg fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _))
    | succ n =>
        have hpart := (direct_broyden_error_bound A G s y (fun n x _ => hrec n x) n
          (fun j _ => norm_ne_zero_iff.mpr (hs j))).2
        exact hpart.trans (add_le_add le_rfl (hsum.sum_le_tsum _ fun j _ => div_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hsmall (n : ℕ) : ‖ContinuousLinearMap.id ℝ E - A n‖ ≤ ρ := by
    calc
      ‖ContinuousLinearMap.id ℝ E - A n‖ =
          ‖(ContinuousLinearMap.id ℝ E - G) - (A n - G)‖ := by congr 1; abel
      _ ≤ ‖ContinuousLinearMap.id ℝ E - G‖ + ‖A n - G‖ := norm_sub_le _ _
      _ ≤ ρ := by dsimp [ρ]; linarith [herror n]
  have hgives (n : ℕ) : Function.Injective (A n) ∧
      ∃ B : E →L[ℝ] E, (∀ x, A n (B x) = x) ∧ ‖B‖ ≤ (1 - ρ)⁻¹ := by
    let δ := ContinuousLinearMap.id ℝ E - A n
    have hδ : ‖δ‖ < 1 := (hsmall n).trans_lt hρ
    obtain ⟨hb, B, hleft, _, _, hnorm⟩ := banach_perturbation_lemma δ hδ
    have heq : ContinuousLinearMap.id ℝ E - δ = A n := by simp [δ]
    rw [heq] at hb hleft
    refine ⟨hb.1, B, ?_, hnorm.trans ?_⟩
    · intro x
      exact DFunLike.congr_fun hleft x
    exact inv_le_inv₀ (sub_pos.mpr hδ) (sub_pos.mpr hρ) |>.2 (by linarith [hsmall n])
  have hpair (n : ℕ) : (∀ x, A n (H n x) = x) ∧ (∀ x, H n (A n x) = x) := by
    induction n with
    | zero => exact hstart
    | succ n ih =>
        have hden := broyden_denominator_ne_of_direct_injective (A n) (H n) (A (n + 1))
          (s n) (y n) (hs n) ih.1 (hrec n) (hgives (n + 1)).1
        exact broyden_inverse_formula (A n) (H n) (A (n + 1)) (H (n + 1))
          (s n) (y n) (hs n) ih.1 ih.2 (hrec n) hden (fun x => by
            simpa [hden] using hupdate n x)
  refine ⟨A, hrec, ?_, hpair, ?_, ?_⟩
  · intro n
    exact broyden_denominator_ne_of_direct_injective (A n) (H n) (A (n + 1)) (s n) (y n)
      (hs n) (hpair n).1 (hrec n) (hgives (n + 1)).1
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖A₀ - G‖ + (∑' j, ‖y j - G (s j)‖ / ‖s j‖) + ‖G‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖A n‖ = ‖(A n - G) + G‖ := by rw [sub_add_cancel]
      _ ≤ ‖A n - G‖ + ‖G‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (herror n) le_rfl
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨(1 - ρ)⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨hinj, B, hb, hnorm⟩ := hgives n
    have heq : H n = B := by
      ext x
      exact hinj ((hpair n).1 x |>.trans (hb x).symm)
    rwa [heq]


open Filter SetValuedOperator
open scoped Topology InnerProductSpace

private theorem broyden_all_inverses
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (strategy : NonsymmetricBroydenUpdating E alg) :
    ∃ A : ℕ → E →L[ℝ] E, ∀ n, (∀ x, A n (alg.H n x) = x) ∧ (∀ x, alg.H n (A n x) = x) := by
  have hone (n : ℕ) : ∃ A : E →L[ℝ] E,
      (∀ x, A (alg.H n x) = x) ∧ (∀ x, alg.H n (A x) = x) := by
    induction n with
    | zero => exact ⟨ContinuousLinearMap.id ℝ E, strategy.initial_identity, strategy.initial_identity⟩
    | succ n ih =>
      obtain ⟨A, hA, hA'⟩ := ih
      let s := alg.z (n + 1) - alg.z n
      let y := strategy.y n
      by_cases hd : ⟪s, alg.H n y⟫_ℝ = 0
      · have heq (x : E) : alg.H (n + 1) x = alg.H n x := by
          simpa [s, y, hd] using strategy.broyden_update n x
        exact ⟨A, fun x => by rw [heq, hA], fun x => by rw [heq, hA']⟩
      · have hs : s ≠ 0 := fun h => hd (by simp [h])
        let Ap := A + (‖s‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ (y - A s) s
        have hp (x : E) : Ap x = A x + (⟪s, x⟫_ℝ / ‖s‖ ^ 2) • (y - A s) := by
          dsimp only [Ap]
          rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            InnerProductSpace.rankOne_apply, smul_smul]
          simp only [div_eq_mul_inv, mul_comm]
        have hHp (x : E) : alg.H (n + 1) x = alg.H n x +
            (⟪s, alg.H n x⟫_ℝ / ⟪s, alg.H n y⟫_ℝ) • (s - alg.H n y) := by
          have hd' : ⟪alg.z (n + 1) - alg.z n, alg.H n (strategy.y n)⟫_ℝ ≠ 0 := hd
          simpa only [if_neg hd'] using strategy.broyden_update n x
        exact ⟨Ap, broyden_inverse_formula A (alg.H n) Ap (alg.H (n + 1))
          s y hs hA hA' hp hd hHp⟩
  choose A hA using hone
  exact ⟨A, hA⟩

private theorem broyden_range_bound_of_tail
    {E : Type*} [NormedAddCommGroup E] (A : ℕ → E) (K : ℕ)
    (hA : Bornology.IsBounded (Set.range fun n => A (n + K))) :
    Bornology.IsBounded (Set.range A) := by
  have hp : (A '' (Set.Iio K)).Finite := (Set.finite_Iio K).image _
  refine (hp.isBounded.union hA).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < K
  · exact Or.inl ⟨n, hn, rfl⟩
  · refine Or.inr ⟨n - K, ?_⟩
    change A (n - K + K) = A n
    rw [Nat.sub_add_cancel (le_of_not_gt hn)]

private theorem broyden_tendsto_of_tail
    {E : Type*} [TopologicalSpace E] {f : ℕ → E} {a : E} (K : ℕ)
    (hf : Tendsto (fun n => f (n + K)) atTop (nhds a)) :
    Tendsto f atTop (nhds a) := by
  rw [← Filter.map_add_atTop_eq_nat K]
  exact hf



open scoped InnerProductSpace

private theorem broyden_hilbert_schmidt_step
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (A A' : E →L[ℝ] E) (s e : E) (hs : s ≠ 0)
    (hupdate : ∀ x, A' x = A x + (⟪s, x⟫_ℝ / ‖s‖ ^ 2) • (e - A s)) :
    (∑ i, ‖A' (b i)‖ ^ 2) =
      (∑ i, ‖A (b i)‖ ^ 2) - ‖A s‖ ^ 2 / ‖s‖ ^ 2 + ‖e‖ ^ 2 / ‖s‖ ^ 2 := by
  let D := ‖s‖ ^ 2
  let u := e - A s
  let c (i : ι) : ℝ := ⟪s, b i⟫_ℝ
  have hD : D ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hs)
  have hsrepr : (∑ i, c i • b i) = s := by
    simpa only [c, real_inner_comm s] using b.sum_repr' s
  have hcross : (∑ i, c i * ⟪A (b i), u⟫_ℝ) = ⟪A s, u⟫_ℝ := by
    conv_rhs => rw [← hsrepr]
    rw [map_sum, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, real_inner_smul_left]
  have hsq : (∑ i, c i ^ 2) = D := b.sum_sq_inner_left s
  have hone (i : ι) :
      ‖A' (b i)‖ ^ 2 =
        ‖A (b i)‖ ^ 2 + (2 / D) * (c i * ⟪A (b i), u⟫_ℝ) +
          (‖u‖ ^ 2 / D ^ 2) * c i ^ 2 := by
    rw [hupdate, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖A (b i)‖ ^ 2 + 2 * (c i / D * ⟪A (b i), u⟫_ℝ) +
      (c i / D) ^ 2 * ‖u‖ ^ 2 = _
    ring
  simp_rw [hone, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcross, hsq]
  have hu : ‖e‖ ^ 2 = ‖A s‖ ^ 2 + 2 * ⟪A s, u⟫_ℝ + ‖u‖ ^ 2 := by
    rw [show e = A s + u from by dsimp [u]; abel, norm_add_sq_real]
  change (∑ i, ‖A (b i)‖ ^ 2) + (2 / D) * ⟪A s, u⟫_ℝ +
    (‖u‖ ^ 2 / D ^ 2) * D =
      (∑ i, ‖A (b i)‖ ^ 2) - ‖A s‖ ^ 2 / D + ‖e‖ ^ 2 / D
  rw [hu]
  field_simp [hD]
  ring



open Filter

private theorem broyden_hilbert_schmidt_residual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : ℕ → E →L[ℝ] E) (s e : ℕ → E)
    (hs : ∀ n, s n ≠ 0)
    (hupdate : ∀ n x, A (n + 1) x = A n x + (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • (e n - A n (s n)))
    (he : Summable (fun n => ‖e n‖ / ‖s n‖)) :
    Tendsto (fun n => ‖A n (s n)‖ / ‖s n‖) atTop (nhds 0) := by
  let b := stdOrthonormalBasis ℝ E
  let Q (n : ℕ) := (‖A n (s n)‖ / ‖s n‖) ^ 2
  let ε (n : ℕ) := ‖e n‖ / ‖s n‖
  let F (n : ℕ) := ∑ i, ‖A n (b i)‖ ^ 2
  have hε : ∀ n, 0 ≤ ε n := fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hF : ∀ n, 0 ≤ F n := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hεsq : Summable (fun n => ε n ^ 2) := by
    have ht : Tendsto ε atTop (nhds 0) := he.tendsto_atTop_zero
    have hlt : ∀ᶠ n in atTop, ε n < 1 := ht.eventually (eventually_lt_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hlt
    apply (summable_nat_add_iff N).mp
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((summable_nat_add_iff N).mpr he)
    simpa only [pow_two] using
      mul_le_of_le_one_right (hε (n + N)) (hN (n + N) (by omega)).le
  have hrec (n : ℕ) : F (n + 1) = F n - Q n + ε n ^ 2 := by
    simpa only [F, Q, ε, div_pow] using
      broyden_hilbert_schmidt_step b (A n) (A (n + 1)) (s n) (e n) (hs n) (hupdate n)
  have hsum (n : ℕ) : (∑ j ∈ Finset.range n, Q j) =
      F 0 - F n + ∑ j ∈ Finset.range n, ε j ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hrec]
      ring
  have hQ : Summable Q := by
    apply summable_of_sum_range_le (fun _ => sq_nonneg _) (c := F 0 + ∑' j, ε j ^ 2)
    intro n
    rw [hsum]
    have htail := hεsq.sum_le_tsum (Finset.range n) fun j _ => sq_nonneg (ε j)
    linarith [hF n]
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hQ.tendsto_atTop_zero
  simpa [Function.comp_def, Q, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    using hroot



/-- The direct secant residual implies the Dennis–Moré residual on a constant-parameter tail. -/
private theorem broyden_dennis_more_tail
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℕ → E →L[ℝ] E) (G L : E →L[ℝ] E) (s : ℕ → E)
    (hLG : L.comp G = ContinuousLinearMap.id ℝ E)
    (hres : Tendsto (fun n => ‖(A n - G) (s n)‖ / ‖s n‖) atTop (nhds 0)) :
    Tendsto (fun n => ‖s n‖⁻¹ •
      (ContinuousLinearMap.id ℝ E - L.comp (A n)) (s n)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ 
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hres (a := ‖L‖))
  intro n
  have hG (x : E) : L (G x) = x := DFunLike.congr_fun hLG x
  have heq : (ContinuousLinearMap.id ℝ E - L.comp (A n)) (s n) =
      -L ((A n - G) (s n)) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub, hG]
    abel
  rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  calc
    _ ≤ ‖s n‖⁻¹ * (‖L‖ * ‖(A n - G) (s n)‖) :=
      mul_le_mul_of_nonneg_left (L.le_opNorm _) (inv_nonneg.mpr (norm_nonneg _))
    _ = _ := by rw [div_eq_mul_inv]; ring


private theorem dennis_more_displacement_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (alg : VariableMetricProximalPoint E)
    {zbar : E} (hzero : alg.T.inverse 0 = {zbar}) (k : ℕ) :
    ‖alg.D k (alg.z k)‖ ≤ ‖alg.z k - zbar‖ := by
  let d := alg.D k (alg.z k)
  let e := alg.z k - zbar
  have hpos : 0 < alg.lam k := zero_lt_one.trans_le (alg.lambda_ge_one k)
  have hz : (0 : E) ∈ alg.T zbar := by
    rw [← mem_inverse_iff, hzero]
    simp
  have hmon := alg.maximal_monotone.1 _ (alg.proximal_displacement k (alg.z k)) _ hz
  change 0 ≤ ⟪-(alg.lam k)⁻¹ • d - 0, alg.z k + d - zbar⟫_ℝ at hmon
  have hshift : alg.z k + d - zbar = e + d := by dsimp [e]; abel
  rw [hshift, sub_zero, real_inner_comm (e + d) (-(alg.lam k)⁻¹ • d), inner_smul_right,
    inner_add_left, real_inner_self_eq_norm_sq] at hmon
  have hinner : ⟪e, d⟫_ℝ + ‖d‖ ^ 2 ≤ 0 := by
    by_contra! h
    have hneg := mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hpos)) h
    linarith
  have habs := abs_real_inner_le_norm e d
  have hsquare : ‖d‖ ^ 2 ≤ ‖e‖ * ‖d‖ := by linarith [neg_abs_le ⟪e, d⟫_ℝ]
  change ‖d‖ ≤ ‖e‖
  by_contra! h
  have hd : 0 < ‖d‖ := (norm_nonneg e).trans_lt h
  nlinarith [mul_lt_mul_of_pos_right h hd]


private theorem broyden_displacement_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (zbar : E)
    (hzero : alg.T.inverse 0 = {zbar})
    (hlinear : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K, ∀ n ≥ K,
      ‖alg.z (n + 1) - zbar‖ ≤ q * ‖alg.z n - zbar‖) :
    Tendsto (fun n => ‖alg.D n (alg.z n)‖) atTop (nhds 0) := by
  obtain ⟨q, hq, hq1, K, hK⟩ := hlinear
  have hdist (n : ℕ) : ‖alg.z (n + K) - zbar‖ ≤ ‖alg.z K - zbar‖ * q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show n.succ + K = n + K + 1 by omega, pow_succ]
      calc
        _ ≤ q * ‖alg.z (n + K) - zbar‖ := hK _ (by omega)
        _ ≤ q * (‖alg.z K - zbar‖ * q ^ n) := mul_le_mul_of_nonneg_left ih hq.le
        _ = _ := by ring
  apply broyden_tendsto_of_tail K
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => (dennis_more_displacement_bound alg hzero _).trans (hdist n))
  have ht := (summable_geometric_of_lt_one hq.le hq1).tendsto_atTop_zero
  simpa only [mul_zero] using tendsto_const_nhds.mul ht (a := ‖alg.z K - zbar‖)

/-- The nonsymmetric update is superlinear on a safely initialized tail. -/
theorem nonsymmetric_vmppa_superlinear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (alg : VariableMetricProximalPoint E) (strategy : NonsymmetricBroydenUpdating E alg)
    (zbar : E) (J : E →L[ℝ] E)
    (hlocal : LocalConvergenceHypotheses E alg.T alg zbar J)
    (hδ : ∀ k, 0 ≤ alg.approximation_error k)
    (hinverse : ∃ r > 0, ∀ u, ‖u‖ ≤ r → (alg.T.inverse u).Nonempty)
    (K : ℕ) (lam : ℝ) (A₀ G : E →L[ℝ] E)
    (hlambda : 3 * ‖J‖ < lam ∧ ∀ k ≥ K, alg.lam k = lam)
    (hGleft : (ContinuousLinearMap.id ℝ E + lam⁻¹ • J).comp G = ContinuousLinearMap.id ℝ E)
    (hstart : (∀ x, A₀ (alg.H K x) = x) ∧ (∀ x, alg.H K (A₀ x) = x))
    (hnonzero : ∀ k ≥ K, alg.z (k + 1) - alg.z k ≠ 0)
    (hbudget : ‖ContinuousLinearMap.id ℝ E - G‖ + ‖A₀ - G‖ +
      ∑' n, ‖strategy.y (n + K) - G (alg.z (n + K + 1) - alg.z (n + K))‖ /
        ‖alg.z (n + K + 1) - alg.z (n + K)‖ < 1) :
    (∀ k ≥ K, ⟪alg.z (k + 1) - alg.z k, alg.H k (strategy.y k)⟫_ℝ ≠ 0) ∧
      Bornology.IsBounded (Set.range fun k => ‖alg.H k‖) ∧
      (∃ Hinv : ℕ → E →L[ℝ] E, (∀ k, (alg.H k).comp (Hinv k) = ContinuousLinearMap.id ℝ E ∧
        (Hinv k).comp (alg.H k) = ContinuousLinearMap.id ℝ E) ∧
        Bornology.IsBounded (Set.range fun k => ‖Hinv k‖)) ∧
      Tendsto (fun k => ‖alg.z (k + 1) - zbar‖ / ‖alg.z k - zbar‖) atTop (nhds 0) := by
  let s (n : ℕ) := alg.z (n + K + 1) - alg.z (n + K)
  let y (n : ℕ) := strategy.y (n + K)
  let H (n : ℕ) := alg.H (n + K)
  let L := ContinuousLinearMap.id ℝ E + lam⁻¹ • J
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨lam', G', ⟨k', _, hk'⟩, hL'G', hG'L', L₅, L₆, L₇,
    h₅, h₆, h₇, hrbound, hsum'⟩ := summable_secant_residual alg zbar J hδ hlocal
  have hlam' : lam' = lam := (hk' (max K k') (le_max_right _ _)).symm.trans
    (hlambda.2 (max K k') (le_max_left _ _))
  subst lam'
  have hGG' : G = G' := by
    ext x
    have hl (u : E) : G' (L u) = u := DFunLike.congr_fun hG'L' u
    have hG (u : E) : L (G u) = u := DFunLike.congr_fun hGleft u
    calc
      G x = G' (L (G x)) := (hl (G x)).symm
      _ = G' x := by rw [hG]
  have hsum : Summable (fun n => ‖y n - G (s n)‖ / ‖s n‖) := by
    have hshift := (summable_nat_add_iff K).mpr hsum'
    simpa only [y, s, strategy.secant_difference, hGG'] using hshift
  have hs (n : ℕ) : s n ≠ 0 := hnonzero (n + K) (by omega)
  have hupdate (n : ℕ) (x : E) : if ⟪s n, H n (y n)⟫_ℝ = 0 then H (n + 1) x = H n x else
      H (n + 1) x = H n x + (⟪s n, H n x⟫_ℝ / ⟪s n, H n (y n)⟫_ℝ) • (s n - H n (y n)) := by
    simpa only [s, y, H, show n + 1 + K = n + K + 1 by omega] using
      strategy.broyden_update (n + K) x
  obtain ⟨A, hrec, hden, hAH, hA, hH⟩ :=
    broyden_stable_tail H s y A₀ G (by simpa only [H, zero_add] using hstart) hs hupdate hsum hbudget
  obtain ⟨Aall, hAall⟩ := broyden_all_inverses alg strategy
  have htail (n : ℕ) : Aall (n + K) = A n := by
    ext x
    let w := A n x
    have hw : alg.H (n + K) w = x := (hAH n).2 x
    rw [← hw, (hAall (n + K)).1 w]
    exact ((hAH n).1 w).symm
  have hboundA : Bornology.IsBounded (Set.range Aall) := by
    apply broyden_range_bound_of_tail Aall K
    simpa only [htail] using hA
  have hboundH : Bornology.IsBounded (Set.range alg.H) :=
    broyden_range_bound_of_tail alg.H K hH
  have hnormBound {T : ℕ → E →L[ℝ] E} (hT : Bornology.IsBounded (Set.range T)) :
      Bornology.IsBounded (Set.range fun n => ‖T n‖) := by
    obtain ⟨C, hC⟩ := hT.exists_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (T n))] using hC _ ⟨n, rfl⟩
  have hErec (n : ℕ) (x : E) :
      (A (n + 1) - G) x = (A n - G) x +
        (⟪s n, x⟫_ℝ / ‖s n‖ ^ 2) • ((y n - G (s n)) - (A n - G) (s n)) := by
    rw [ContinuousLinearMap.sub_apply, hrec, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply]
    module
  have hres := broyden_hilbert_schmidt_residual (fun n => A n - G) s
    (fun n => y n - G (s n)) hs hErec hsum
  have hdm := broyden_dennis_more_tail A G L s hGleft hres
  have hfull : Tendsto (fun n =>
      ‖alg.z (n + 1) - alg.z n‖⁻¹ •
        (ContinuousLinearMap.id ℝ E - (ContinuousLinearMap.id ℝ E + (alg.lam n)⁻¹ • J).comp (Aall n))
          (alg.z (n + 1) - alg.z n)) atTop (nhds 0) := by
    apply broyden_tendsto_of_tail K
    convert hdm using 1
    funext n
    rw [htail, hlambda.2 (n + K) (by omega)]
  have hdiff (ε : ℝ) (hε : 0 < ε) : ∃ r > 0, ∀ u, ‖u‖ ≤ r →
      (alg.T.inverse u).Nonempty ∧ ∀ p ∈ alg.T.inverse u, ‖p - zbar - J u‖ ≤ ε * ‖u‖ := by
    obtain ⟨R, hR, hdom⟩ := hinverse
    obtain ⟨J', rfl, hderivative⟩ := hlocal.inverse_derivative
    obtain ⟨τ, hτ, hderiv⟩ := hderivative ε hε
    refine ⟨min R τ, lt_min hR hτ, fun u hu => ⟨hdom u (hu.trans (min_le_left _ _)), ?_⟩⟩
    intro p hp
    by_cases hz : u = 0
    · subst u
      rw [hlocal.inverse_zero, Set.mem_singleton_iff] at hp
      simp [hp]
    exact hderiv u p (norm_pos_iff.mpr hz) (hu.trans (min_le_right _ _)) hp
  have hD := broyden_displacement_tendsto alg zbar hlocal.inverse_zero hlocal.linear_convergence
  have hr := (vmppa_superlinear_iff alg zbar J Aall
    (fun n => (hAall n).1) (fun n => (hAall n).2) hlocal.inverse_zero hdiff hD).2 hfull
  refine ⟨?_, hnormBound hboundH, ⟨Aall, ?_, hnormBound hboundA⟩, hr.2⟩
  · intro k hk
    have hh := hden (k - K)
    simpa only [s, y, H, Nat.sub_add_cancel hk] using hh
  · intro k
    constructor <;> ext x
    · exact (hAall k).2 x
    · exact (hAall k).1 x


end BurkeVariableMetric
