import Mathlib
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_thm_3

/- The elementary recurrence behind Proposition 4.3.  This is kept local: its
   only purpose is to turn the particular Lyapunov-vector estimate into the
   two boundedness assertions of the proposition. -/
private theorem bounded_of_critical_energy_vector_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (xStar : H) (C : ℝ) (hC : 0 ≤ C)
    (hvector : ∀ k : ℕ,
      ‖x (k + 1) - xStar + ((k : ℝ) / 2) • (x (k + 1) - x k)‖ ^ 2 ≤ C) :
    Bornology.IsBounded (Set.range x) ∧
      Bornology.IsBounded (Set.range (fun k : ℕ => (k : ℝ) • (x (k + 1) - x k))) := by
  let B : ℝ := max ‖x 0 - xStar‖ (Real.sqrt C)
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (le_max_left _ _)
  have hsqrt_le : Real.sqrt C ≤ B := le_max_right _ _
  have hvector_norm : ∀ k : ℕ,
      ‖x (k + 1) - xStar + ((k : ℝ) / 2) • (x (k + 1) - x k)‖ ≤ Real.sqrt C := by
    intro k
    have hnorm := norm_nonneg
      (x (k + 1) - xStar + ((k : ℝ) / 2) • (x (k + 1) - x k))
    have hsqrt := Real.sqrt_nonneg C
    have hsquare := Real.sq_sqrt hC
    nlinarith [hvector k]
  have hdist : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ B := by
    intro k
    induction k with
    | zero =>
        simpa [B] using le_trans (hvector_norm 0) hsqrt_le
    | succ k ih =>
        have ha : 0 ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
        have h1a : 0 ≤ 1 + ((k + 1 : ℕ) : ℝ) / 2 := by positivity
        have hid :
            (1 + ((k + 1 : ℕ) : ℝ) / 2) • (x (k + 2) - xStar) =
              (x (k + 2) - xStar + (((k + 1 : ℕ) : ℝ) / 2) •
                (x (k + 2) - x (k + 1))) +
                (((k + 1 : ℕ) : ℝ) / 2) • (x (k + 1) - xStar) := by
          module
        have htriangle := norm_add_le
          (x (k + 2) - xStar + (((k + 1 : ℕ) : ℝ) / 2) •
            (x (k + 2) - x (k + 1)))
          ((((k + 1 : ℕ) : ℝ) / 2) • (x (k + 1) - xStar))
        rw [← hid] at htriangle
        rw [norm_smul, Real.norm_of_nonneg h1a, norm_smul,
          Real.norm_of_nonneg ha] at htriangle
        have hv := hvector_norm (k + 1)
        have hB := hB_nonneg
        have hs := hsqrt_le
        nlinarith
  constructor
  · let R : ℝ := max ‖x 0‖ (B + ‖xStar‖)
    refine (isBounded_iff_forall_norm_le).2 ⟨R, ?_⟩
    rintro y ⟨k, rfl⟩
    cases k with
    | zero => exact le_max_left _ _
    | succ k =>
        calc
          ‖x (k + 1)‖ = ‖(x (k + 1) - xStar) + xStar‖ := by
            have h : (x (k + 1) - xStar) + xStar = x (k + 1) := by abel
            rw [h]
          _ ≤ ‖x (k + 1) - xStar‖ + ‖xStar‖ := norm_add_le _ _
          _ ≤ B + ‖xStar‖ := add_le_add (hdist k) (le_refl _)
          _ ≤ R := le_max_right _ _
  · refine (isBounded_iff_forall_norm_le).2 ⟨4 * B, ?_⟩
    rintro y ⟨k, rfl⟩
    have hid : (k : ℝ) • (x (k + 1) - x k) =
        (2 : ℝ) • (x (k + 1) - xStar + ((k : ℝ) / 2) •
          (x (k + 1) - x k) - (x (k + 1) - xStar)) := by
      module
    change ‖(k : ℝ) • (x (k + 1) - x k)‖ ≤ 4 * B
    rw [hid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri := norm_sub_le
      (x (k + 1) - xStar + ((k : ℝ) / 2) • (x (k + 1) - x k))
      (x (k + 1) - xStar)
    have hv := hvector_norm k
    have hd := hdist k
    nlinarith

/-- Proposition 4.3: bounded critical IFB iterates and scaled increments. -/
theorem critical_ifb_bounded_iterates (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (P : StructuredMinimizationProblem H)
    (hyp : IFBHypothesis H P 3 s) (it : IFB H P 3 s) :
    Bornology.IsBounded (Set.range it.x) ∧
      Bornology.IsBounded (Set.range (fun k : ℕ => (k : ℝ) • (it.x k - it.x (k - 1)))) := by
  rcases hyp.minimizers_nonempty with ⟨xStar, hxStar⟩
  have hupdate := fun k => isMinOn_univ_iff.mp (ERealFunction.mem_argmin_iff.mp (it.update k))
  rcases critical_discrete_energy_monotonicity H P s hyp it.x it.y it.extrapolation
    hupdate xStar hxStar with ⟨hfinite, hmono, _⟩
  let gap (k : ℕ) := (P.objective (it.x k) - hyp.objective_inf).toReal
  let E := criticalIFBTailEnergy s it.x xStar gap
  have hgap (k : ℕ) (hk : 2 ≤ k) : 0 ≤ gap k := by
    apply EReal.toReal_nonneg
    exact (EReal.sub_nonneg (Or.inl (hfinite k hk))
      (Or.inl (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 _⟩))).mpr
      (hyp.objective_inf_le _)
  have hpot (k : ℕ) (hk : 2 ≤ k) : 0 ≤ s * ((k : ℝ) - 1) ^ 2 * gap k :=
    mul_nonneg (mul_nonneg hyp.step_pos.le (sq_nonneg _)) (hgap k hk)
  have hE (k : ℕ) (hk : 2 ≤ k) : E k ≤ E 2 :=
    Nat.le_induction le_rfl (fun n hn ih => (hmono n hn).trans ih) k hk
  let C := E 2 / 2
  have hC : 0 ≤ C := by
    exact div_nonneg (add_nonneg (hpot 2 le_rfl) (by positivity)) (by norm_num)
  let tail (k : ℕ) := it.x (k + 2)
  have hvector : ∀ k : ℕ,
      ‖tail (k + 1) - xStar + ((k : ℝ) / 2) • (tail (k + 1) - tail k)‖ ^ 2 ≤ C := by
    intro k
    have h := hE (k + 3) (by omega)
    change _ + 2 * ‖it.x (k + 3) - xStar + ((((k + 3 : ℕ) : ℝ) - 3) / 2) •
      (it.x (k + 3) - it.x (k + 2))‖ ^ 2 ≤ E 2 at h
    have hcoef : (((k + 3 : ℕ) : ℝ) - 3) / 2 = (k : ℝ) / 2 := by
      push_cast
      ring
    rw [hcoef] at h
    change ‖it.x (k + 3) - xStar + ((k : ℝ) / 2) •
      (it.x (k + 3) - it.x (k + 2))‖ ^ 2 ≤ C
    dsimp only [C]
    linarith only [h, hpot (k + 3) (by omega)]
  obtain ⟨hiter, hinc⟩ := bounded_of_critical_energy_vector_bound tail xStar C hC hvector
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hiter
  obtain ⟨D, hD⟩ := isBounded_iff_forall_norm_le.mp hinc
  have htail (k : ℕ) : ‖tail k‖ ≤ B := hB _ (Set.mem_range_self k)
  constructor
  · refine isBounded_iff_forall_norm_le.mpr ⟨max ‖it.x 0‖ (max ‖it.x 1‖ B), ?_⟩
    rintro _ ⟨(_ | _ | k), rfl⟩
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (htail k).trans ((le_max_right _ _).trans (le_max_right _ _))
  · let inc (k : ℕ) := (k : ℝ) • (it.x k - it.x (k - 1))
    change Bornology.IsBounded (Set.range inc)
    refine isBounded_iff_forall_norm_le.mpr
      ⟨max ‖inc 0‖ (max ‖inc 1‖ (max ‖inc 2‖ (D + 6 * B))), ?_⟩
    rintro _ ⟨(_ | _ | _ | k), rfl⟩
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · have hsplit : inc (k + 3) = (k : ℝ) • (tail (k + 1) - tail k) +
          (3 : ℝ) • (tail (k + 1) - tail k) := by
        change ((k + 3 : ℕ) : ℝ) • (tail (k + 1) - tail k) = _
        push_cast
        rw [add_smul]
      have hscaled := hD _ (Set.mem_range_self k)
      have hdiff : ‖tail (k + 1) - tail k‖ ≤ B + B :=
        (norm_sub_le _ _).trans (add_le_add (htail _) (htail _))
      have hbound : ‖inc (k + 3)‖ ≤ D + 6 * B := by
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul (3 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        linarith only [hscaled, hdiff]
      exact hbound.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
