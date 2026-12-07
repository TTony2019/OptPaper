import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_1
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

private theorem inertialT_split (α : ℕ → ℝ) (hK : HasK0 α) (k : ℕ) (hk : 1 ≤ k) :
    inertialT α k = 1 + α k * inertialT α (k + 1) := by
  let term (i l : ℕ) := if i ≤ l then ∏ j ∈ Finset.Icc i l, α j else 0
  have hterm (l : ℕ) : (if l = k then 0 else term k l) = α k * term (k + 1) l := by
    by_cases hl : k + 1 ≤ l
    · have hIcc : Finset.Icc k l = insert k (Finset.Icc (k + 1) l) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k ∉ Finset.Icc (k + 1) l := by simp
      simp [term, hl, show k ≤ l by omega, show l ≠ k by omega, hIcc,
        Finset.prod_insert hnot]
    · by_cases heq : l = k
      · simp [term, heq]
      · simp [term, hl, heq, show ¬ k ≤ l by omega]
  change 1 + (∑' l, term k l) = 1 + α k * (1 + ∑' l, term (k + 1) l)
  rw [(hK k hk).tsum_eq_add_tsum_ite k]
  change 1 + (term k k + ∑' l, if l = k then 0 else term k l) = _
  simp only [hterm, tsum_mul_left]
  have hhead : term k k = α k := by simp [term]
  rw [hhead]
  ring

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Φ : H → EReal} {α ρ μ : ℕ → ℝ}

/-- The perturbed relaxed inertial proximal algorithm with the input of (1.46). -/
structure PerturbedRIPA (x y g : ℕ → H) (α ρ μ : ℕ → ℝ) (Φ : H → EReal)
    (_A : StandingAssumptions H Φ α ρ μ)
    (M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k)) : Prop where
  y_eq : ∀ k, 1 ≤ k → y k = x k + α k • (x k - x (k - 1))
  x_eq : ∀ k (hk : 1 ≤ k), x (k + 1) =
    (1 - ρ k) • (y k + ripaS ρ μ k • g k) + ρ k • (M k hk).prox (y k + ripaS ρ μ k • g k)
  perturbation_summable :
    Summable (fun k => Real.sqrt (ripaS ρ μ (k + 1)) * inertialT α (k + 1) * ‖g k‖)

theorem PerturbedRIPA.alpha_eq (A : StandingAssumptions H Φ α ρ μ)
    (k : ℕ) (hk : 1 ≤ k) : α k = (inertialT α k - 1) / inertialT α (k + 1) := by
  have hpos : 0 < inertialT α (k + 1) := by
    unfold inertialT
    have hsum : 0 ≤ ∑' l : ℕ, if k + 1 ≤ l then ∏ j ∈ Finset.Icc (k + 1) l, α j else 0 := by
      apply tsum_nonneg
      intro l
      split_ifs
      · exact Finset.prod_nonneg fun j hj => (A.alpha_mem j (by
          have := (Finset.mem_Icc.mp hj).1
          omega)).1
      · exact le_rfl
    linarith
  apply (eq_div_iff hpos.ne').2
  linarith [inertialT_split α A.k0 k hk]

theorem PerturbedRIPA.proximal_form {x y g : ℕ → H} {A : StandingAssumptions H Φ α ρ μ}
    {M : ∀ k, 1 ≤ k → ExtendedMoreauData H Φ (μ k)}
    (h : PerturbedRIPA x y g α ρ μ Φ A M) (k : ℕ) (hk : 1 ≤ k)
    (L : ExtendedMoreauData H Φ (ripaLambda ρ μ k))
    (MS : ExtendedMoreauData H L.envelope (ripaS ρ μ k)) :
    x (k + 1) = MS.prox (y k + ripaS ρ μ k • g k) :=
  (ripa_step_equivalences (M k hk) (ρ k) L MS _ _).1.mp (h.x_eq k hk)

end Hilbert
