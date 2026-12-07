import Mathlib
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.def_4
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.lem_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.algo_1
import TheoremLib.Moudafi_Inertial_Proximal_Method_for_Mixed_Quasi_Variational_Inequalities_2003.items.lem_2

open scoped InnerProductSpace
open Set

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

set_option maxHeartbeats 800000

/-- Theorem 3.1: Convergence of the inertial proximal method. -/
theorem theorem_3_1 (T : H → H) (φ : H → H → EReal) (ρ : ℝ) (αseq : ℕ → ℝ) (ubar : H)
    (hT_mono : ∀ x y : H, 0 ≤ ⟪T x - T y, x - y⟫_ℝ) (hφ : IsSkewSymmetric φ)
    (h_phi_finite : ∀ x y : H, φ x y ≠ ⊤ ∧ φ x y ≠ ⊥)
    (hφ_cont : Continuous (Function.uncurry φ))
    (h_rho_one : ρ = 1)
    (hubar_sol : IsSolutionMixedQuasiVarIneq T φ hφ_cont ubar)
    (alg : Algo31 T φ ρ αseq)
    (h_dim : FiniteDimensional ℝ H)
    (h_alpha_nonneg : ∀ n : ℕ, 0 ≤ αseq n)
    (h_alpha_bound : ∃ (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ n : ℕ, αseq n ≤ α)
    (hT_cont : Continuous T)
    (hubar_unique : ∀ u', IsSolutionMixedQuasiVarIneq T φ hφ_cont u' → u' = ubar)
    (h_sum_conv : Summable fun (n : ℕ) => αseq n * ‖alg.u n - alg.u (n-1)‖ ^ 2) :
    Filter.Tendsto alg.u Filter.atTop (nhds ubar) := by
  rcases h_alpha_bound with ⟨α, ⟨hα_pos, hα_lt_one⟩, hα_bound⟩
  set u := alg.u with hu_def
  subst h_rho_one
  have h_norm_ineq (n : ℕ) (hn : 1 ≤ n) : ‖u (n+1) - ubar‖ ^ 2 ≤ ‖u n - ubar‖ ^ 2
      - ‖u (n+1) - u n - (αseq n) • (u n - u (n-1))‖ ^ 2
      + (αseq n) * (‖u n - ubar‖ ^ 2 - ‖ubar - u (n-1)‖ ^ 2 + 2 * ‖u n - u (n-1)‖ ^ 2) := by
    have hαn_le_one : αseq n ≤ 1 := by have h := hα_bound n; linarith
    exact lemma_3_1 T φ 1 αseq ubar hT_mono hφ hφ_cont hubar_sol alg n hn rfl hαn_le_one h_phi_finite
  -- ============== PART 1: convergence of a_n = ‖u_n - ubar‖² ==============
  set a := fun n : ℕ => ‖u n - ubar‖ ^ 2 with ha_def
  set δ := fun n : ℕ => ‖u n - u (n-1)‖ ^ 2 with hδ_def
  set ε := fun n : ℕ => ‖u (n+1) - u n - (αseq n) • (u n - u (n-1))‖ ^ 2 with hε_def
  have ha_nonneg : ∀ n, 0 ≤ a n := by intro n; dsimp [a]; positivity
  have hδ_nonneg : ∀ n, 0 ≤ δ n := by intro n; dsimp [δ]; positivity
  have hε_nonneg : ∀ n, 0 ≤ ε n := by intro n; dsimp [ε]; positivity
  have h_sum_sq : Summable fun n : ℕ => (αseq n) * δ n := by simpa [hδ_def] using h_sum_conv
  -- Inequality from Lemma 3.1
  have hineq (n : ℕ) (hn : 1 ≤ n) : a (n+1) + ε n ≤ a n + (αseq n) * (a n - a (n-1)) + 2 * (αseq n) * δ n := by
    have h := h_norm_ineq n hn
    have hsymm : ‖ubar - u (n-1)‖ ^ 2 = a (n-1) := by dsimp [a]; rw [norm_sub_rev ubar (u (n-1))]
    dsimp [a, ε, δ] at h ⊢; rw [hsymm] at h; nlinarith
  set d := fun n : ℕ => a (n+1) - a n with hd_def
  -- hd_bound via explicit algebra (avoids nlinarith on products)
  have h_d_nm1 (n : ℕ) (hn : 1 ≤ n) : d (n-1) = a n - a (n-1) := by
    dsimp [d]
    rw [Nat.sub_add_cancel hn]
  have hd_bound (n : ℕ) (hn : 1 ≤ n) : d n ≤ (αseq n) * d (n-1) + 2 * (αseq n) * δ n := by
    have h := hineq n hn
    change a (n+1) - a n ≤ (αseq n) * d (n-1) + 2 * (αseq n) * δ n
    rw [h_d_nm1 n hn]
    nlinarith [hε_nonneg n]
  set x := fun n : ℕ => max (d n) 0 with hx_def
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n => le_max_right _ _
  have hx_bound (n : ℕ) (hn : 2 ≤ n) : x n ≤ α * x (n-1) + 2 * (αseq n) * δ n := by
    dsimp [x]; have hd := hd_bound n (by omega); have hαn : αseq n ≤ α := hα_bound n
    by_cases hdpos : 0 ≤ d n
    · have hx_n : max (d n) 0 = d n := max_eq_left hdpos; rw [hx_n]
      by_cases hdprev_nonneg : 0 ≤ d (n-1)
      · have hx_n1 : max (d (n-1)) 0 = d (n-1) := max_eq_left hdprev_nonneg; rw [hx_n1]; nlinarith
      · have hx_n1 : max (d (n-1)) 0 = 0 := max_eq_right (by linarith); rw [hx_n1]
        have hnp : (αseq n) * d (n-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h_alpha_nonneg n) (by linarith)
        nlinarith
    · have hx_n : max (d n) 0 = 0 := max_eq_right (by linarith); rw [hx_n]
      have hx_n1_nonneg : 0 ≤ x (n-1) := hx_nonneg (n-1)
      have h_α_nonneg : 0 ≤ α := by linarith
      have hpos' : 0 ≤ 2 * (αseq n) * δ n := by
        have h1 : 0 ≤ αseq n := h_alpha_nonneg n; have h2 : 0 ≤ δ n := hδ_nonneg n; nlinarith
      nlinarith
  -- Contractive-sum lemma (no sum_le_tsum needed — uses sum_range_add_sum_Ico)
  have h_partial_le_tsum (f : ℕ → ℝ) (hf_nonneg : ∀ n, 0 ≤ f n) (hf_sum : Summable f) (N : ℕ) :
      (∑ k ∈ Finset.range N, f k) ≤ (∑' k, f k) := by
    have h_hasSum : HasSum f (∑' k, f k) := hf_sum.hasSum
    have h_tendsto := h_hasSum.tendsto_sum_nat
    by_contra! h_gt
    have hε : 0 < (∑ k ∈ Finset.range N, f k) - (∑' k, f k) := by linarith
    have h_event := Metric.tendsto_nhds.mp h_tendsto ((∑ k ∈ Finset.range N, f k) - (∑' k, f k)) hε
    rcases Filter.mem_atTop_sets.mp h_event with ⟨M, hM⟩
    let L := max N M
    have hL_ge_N : N ≤ L := by omega
    have hL_ge_M : M ≤ L := by omega
    have h_close : dist ((∑ k ∈ Finset.range L, f k)) (∑' k, f k) < (∑ k ∈ Finset.range N, f k) - (∑' k, f k) := hM L hL_ge_M
    rw [Real.dist_eq] at h_close
    have h_abs_lt : |(∑ k ∈ Finset.range L, f k) - (∑' k, f k)| < (∑ k ∈ Finset.range N, f k) - (∑' k, f k) := h_close
    have habs := abs_lt.mp h_abs_lt
    have h_SL_lt : (∑ k ∈ Finset.range L, f k) < (∑ k ∈ Finset.range N, f k) := by linarith
    have h_SL_ge : (∑ k ∈ Finset.range N, f k) ≤ (∑ k ∈ Finset.range L, f k) := by
      have h_eq := Finset.sum_range_add_sum_Ico f hL_ge_N
      have h_nonneg : 0 ≤ (∑ k ∈ Finset.Ico N L, f k) := Finset.sum_nonneg (fun k _ => hf_nonneg k)
      linarith
    linarith
  have h_single_le_tsum (f : ℕ → ℝ) (hf_nonneg : ∀ n, 0 ≤ f n) (hf_sum : Summable f) (k : ℕ) :
      f k ≤ (∑' n, f n) := by
    calc
      f k ≤ (∑ i ∈ Finset.range (k+1), f i) := by
        rw [Finset.sum_range_succ]
        have h_nonneg : 0 ≤ (∑ i ∈ Finset.range k, f i) := Finset.sum_nonneg (fun i _ => hf_nonneg i)
        nlinarith
      _ ≤ (∑' n, f n) := h_partial_le_tsum f hf_nonneg hf_sum (k+1)
  have h_contract_sum (c : ℝ) (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1) (y : ℕ → ℝ)
      (hy_nonneg : ∀ n, 0 ≤ y n) (hy_sum : Summable y) (z : ℕ → ℝ) (hz_nonneg : ∀ n, 0 ≤ z n)
      (hz_bound : ∀ n, 2 ≤ n → z n ≤ c * z (n-1) + y n) : Summable z := by
    set Y := ∑' n, y n with hY_def
    set S := fun n : ℕ => ∑ k ∈ Finset.range n, z k with hS_def
    have hS_succ (n : ℕ) : S (n+1) = S n + z n := by dsimp [S]; rw [Finset.sum_range_succ]
    have hS_zero : S 0 = 0 := by simp [S]
    have hsum_y_range_le_Y (n : ℕ) : (∑ k ∈ Finset.range n, y k) ≤ Y := by
      simpa [hY_def] using h_partial_le_tsum y hy_nonneg hy_sum n
    have hSN_bound (N : ℕ) : S (N+1) - c * S N ≤ z 0 + z 1 + (∑ k ∈ Finset.range (N+1), y k) := by
      induction' N with N ih
      · simp [hS_zero, hS_succ]
        nlinarith [hz_nonneg 0, hz_nonneg 1, hy_nonneg 0, hy_nonneg 1]
      · by_cases hN0 : N = 0
        · subst hN0; simp [hS_zero, hS_succ, Finset.sum_range_succ]
          nlinarith [hz_nonneg 0, hz_nonneg 1, hy_nonneg 0, hy_nonneg 1]
        · have hN1 : 1 ≤ N := by omega
          have hbound_Np1 : z (N+1) ≤ c * z N + y (N+1) := hz_bound (N+1) (by omega)
          rw [hS_succ (N+1), hS_succ N, Finset.sum_range_succ]
          rw [hS_succ N] at ih
          have h_ineq : z (N+1) - c * z N ≤ y (N+1) := by linarith
          have h_sum := add_le_add ih h_ineq
          ring_nf at h_sum ⊢
          exact h_sum
    have hS_bounded (M : ℕ) : S M ≤ (z 0 + z 1 + Y) / (1 - c) := by
      by_cases hM0 : M = 0
      · subst hM0; simp [hS_zero]
        have hpos : 0 < 1 - c := by linarith
        have hz_nonneg_total : 0 ≤ z 0 + z 1 + Y := by
          have hY_nonneg : 0 ≤ Y := tsum_nonneg hy_nonneg
          have hz0 : 0 ≤ z 0 := hz_nonneg 0
          have hz1 : 0 ≤ z 1 := hz_nonneg 1
          nlinarith
        exact div_nonneg hz_nonneg_total (by linarith)
      have hM1 : 1 ≤ M := by omega
      have hS_nondec : S (M-1) ≤ S M := by
        have h_eq : S M = S (M-1) + z (M-1) := by
          calc
            S M = S ((M-1)+1) := by rw [Nat.sub_add_cancel hM1]
            _ = S (M-1) + z (M-1) := by rw [hS_succ (M-1)]
        rw [h_eq]; exact le_add_of_nonneg_right (hz_nonneg (M-1))
      have hbound_raw := hSN_bound (M-1)
      have hM_simp : ((M:ℕ)-1)+1 = M := by omega
      rw [hM_simp] at hbound_raw
      have hsum_le : (∑ k ∈ Finset.range M, y k) ≤ Y := hsum_y_range_le_Y M
      have hineq' : S M - c * S (M-1) ≤ z 0 + z 1 + Y := by
        have h_mid : z 0 + z 1 + (∑ k ∈ Finset.range M, y k) ≤ z 0 + z 1 + Y := by nlinarith
        exact le_trans hbound_raw h_mid
      have h_aux : (1 - c) * S M ≤ S M - c * S (M-1) := by
        have hcSM : c * S (M-1) ≤ c * S M := mul_le_mul_of_nonneg_left hS_nondec hc_nonneg
        linarith
      have hpos : 0 < 1 - c := by linarith
      have h_total : (1 - c) * S M ≤ z 0 + z 1 + Y := by linarith
      have h_mul : (1 - c) * S M ≤ (1 - c) * ((z 0 + z 1 + Y) / (1 - c)) := by
        field_simp [ne_of_gt hpos]
        exact h_total
      exact le_of_mul_le_mul_left h_mul hpos
    exact summable_of_sum_range_le hz_nonneg (fun N => hS_bounded N)
  have hx_sum : Summable x := by
    have hy_sum : Summable fun n : ℕ => 2 * (αseq n) * δ n := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h_sum_sq.mul_left 2
    have hy_nonneg : ∀ n, 0 ≤ 2 * (αseq n) * δ n := by
      intro n; have h1 : 0 ≤ αseq n := h_alpha_nonneg n; have h2 : 0 ≤ δ n := hδ_nonneg n; nlinarith
    have hx_bound' (n : ℕ) (hn : 2 ≤ n) : x n ≤ α * x (n-1) + (fun m => 2 * (αseq m) * δ m) n := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hx_bound n hn
    exact h_contract_sum α (by linarith) hα_lt_one (fun n => 2 * (αseq n) * δ n) hy_nonneg hy_sum x hx_nonneg hx_bound'
  -- a_n converges: d = x - dneg, both summable → ∑ d converges
  set dneg := fun n : ℕ => max (-d n) 0 with hdneg_def
  have hdneg_nonneg : ∀ n, 0 ≤ dneg n := fun n => le_max_right _ _
  have hd_eq : ∀ n, d n = x n - dneg n := by
    intro n; dsimp [x, dneg]; by_cases h : 0 ≤ d n
    · have hneg : -d n ≤ 0 := by linarith
      rw [max_eq_left h, max_eq_right hneg]
      ring
    · have hpos : 0 ≤ -d n := by linarith
      rw [max_eq_right (by linarith), max_eq_left hpos]
      ring
  have ha_sum_formula (n : ℕ) : a n = a 0 + (∑ k ∈ Finset.range n, d k) := by
    induction' n with n ih
    · simp [a]
    · rw [Finset.sum_range_succ, ← add_assoc, ← ih]; dsimp [d, a]; ring
  have hdneg_partial_bound (n : ℕ) : (∑ k ∈ Finset.range n, dneg k) ≤ a 0 + (∑' k, x k) := by
    have ha_eq := ha_sum_formula n
    have ha_n_nonneg : 0 ≤ a n := ha_nonneg n
    have hsum_decomp : (∑ k ∈ Finset.range n, d k) = (∑ k ∈ Finset.range n, x k) - (∑ k ∈ Finset.range n, dneg k) := by
      calc
        (∑ k ∈ Finset.range n, d k) = (∑ k ∈ Finset.range n, (x k - dneg k)) :=
          Finset.sum_congr rfl (fun k _ => by rw [hd_eq k])
        _ = (∑ k ∈ Finset.range n, x k) - (∑ k ∈ Finset.range n, dneg k) := by rw [Finset.sum_sub_distrib]
    have hx_partial_le_total : (∑ k ∈ Finset.range n, x k) ≤ (∑' k, x k) := h_partial_le_tsum x hx_nonneg hx_sum n
    have h_eq : (∑ k ∈ Finset.range n, dneg k) = (∑ k ∈ Finset.range n, x k) + a 0 - a n := by linarith
    rw [h_eq]; nlinarith
  have hdneg_sum : Summable dneg :=
    summable_of_sum_range_le hdneg_nonneg (fun n => by simpa using hdneg_partial_bound n)
  have hd_sum : Summable d := by
    have : d = fun n => x n - dneg n := funext hd_eq; rw [this]; exact hx_sum.sub hdneg_sum
  have ha_conv : ∃ L : ℝ, Filter.Tendsto a Filter.atTop (nhds L) := by
    set L := a 0 + (∑' n, d n) with hL_def; refine ⟨L, ?_⟩
    have h_hasSum : HasSum d (∑' n, d n) := hd_sum.hasSum
    have h_tendsto_sum : Filter.Tendsto (fun n => (∑ k ∈ Finset.range n, d k)) Filter.atTop (nhds (∑' n, d n)) := h_hasSum.tendsto_sum_nat
    have ha_eq : a = fun n => a 0 + (∑ k ∈ Finset.range n, d k) := by ext n; exact ha_sum_formula n
    rw [ha_eq]; simpa [add_comm] using Filter.Tendsto.add_const (a 0) h_tendsto_sum
  rcases ha_conv with ⟨L, hL⟩
  have hL_nonneg : 0 ≤ L := by
    by_contra! h_neg; have hε : 0 < -L := by linarith
    have h_event := Metric.tendsto_nhds.mp hL (-L) hε
    rcases Filter.mem_atTop_sets.mp h_event with ⟨N, hN⟩
    have hN_spec : dist (a N) L < -L := hN N (le_refl N)
    rw [Real.dist_eq] at hN_spec; have haN_nonneg : 0 ≤ a N := ha_nonneg N
    have habs := abs_lt.mp hN_spec; linarith
  -- ============== PART 2: ε summable, w_n → 0 ==============
  have h_eps_bound (n : ℕ) (hn : 1 ≤ n) : ε n ≤ dneg n + α * x (n-1) + 2 * (αseq n) * δ n := by
    have h := hineq n hn
    set X := (αseq n)*(a n - a (n-1)) + 2*(αseq n)*δ n with hX_def
    have h_rearr : ε n ≤ -(a (n+1) - a n) + X := by
      have : a (n+1) + ε n ≤ a n + X := by simpa [hX_def, add_assoc] using h
      linarith
    have h_neg_d : -(a (n+1) - a n) ≤ dneg n := by dsimp [dneg, d]; exact le_max_left _ _
    have h_alpha_d : (αseq n) * (a n - a (n-1)) ≤ α * x (n-1) := by
      have h_d_le_x : a n - a (n-1) ≤ x (n-1) := by
        have h_eq : a n - a (n-1) = d (n-1) := by
          rw [h_d_nm1 n hn]
        rw [h_eq]; dsimp [x]; exact le_max_left _ _
      have h1 : (αseq n)*(a n - a (n-1)) ≤ (αseq n)*x (n-1) := mul_le_mul_of_nonneg_left h_d_le_x (h_alpha_nonneg n)
      have h2 : (αseq n)*x (n-1) ≤ α*x (n-1) := mul_le_mul_of_nonneg_right (hα_bound n) (hx_nonneg (n-1))
      exact le_trans h1 h2
    have h_δ_nonneg : 0 ≤ 2*(αseq n)*δ n := by
      have h1 : 0 ≤ αseq n := h_alpha_nonneg n; have h2 : 0 ≤ δ n := hδ_nonneg n; nlinarith
    nlinarith
  have h_αδ_nonneg : ∀ n, 0 ≤ (αseq n) * δ n := by
    intro n; have h1 : 0 ≤ αseq n := h_alpha_nonneg n; have h2 : 0 ≤ δ n := hδ_nonneg n; nlinarith
  have h_sum_αδ : Summable fun n : ℕ => (αseq n) * δ n := by simpa [δ] using h_sum_conv
  set C := ε 0 + (∑' n, dneg n) + α * (∑' n, x n) + 2 * (∑' n, (αseq n) * δ n) with hC_def
  -- ε summable: partial sums bounded by C
  have h_sum_eps : Summable ε := by
    apply summable_of_sum_range_le hε_nonneg; intro N
    -- Bound: ∑_{n=0}^{N-1} ε_n ≤ ε₀ + ∑_{n=1}^{N-1} (dneg_n + α*x(n-1) + 2*(αseq n)*δ_n)
    -- ≤ ε₀ + ∑'dneg + α∑'x + 2∑'(αδ) = C
    by_cases hN0 : N = 0
    · subst hN0; simp
      have h_nonneg : 0 ≤ ε 0 + (∑' n, dneg n) + α * (∑' n, x n) + 2 * (∑' n, (αseq n) * δ n) := by
        have hε0 : 0 ≤ ε 0 := hε_nonneg 0
        have h1 : 0 ≤ ∑' n, dneg n := tsum_nonneg hdneg_nonneg
        have h2 : 0 ≤ ∑' n, x n := tsum_nonneg hx_nonneg
        have h3 : 0 ≤ ∑' n, (αseq n) * δ n := tsum_nonneg h_αδ_nonneg
        have hα_nonneg_total : 0 ≤ α := by linarith
        nlinarith
      exact h_nonneg
    · have hN1 : 1 ≤ N := by omega
      -- Split range N into ε_0 + sum over Ico 1 N
      have h_range_split : (∑ n ∈ Finset.range N, ε n) = ε 0 + (∑ n ∈ Finset.Ico 1 N, ε n) := by
        have hset : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext n
          simp [Finset.mem_range, Finset.mem_Ico]
          omega
        rw [hset, Finset.sum_insert (by simp [Finset.mem_Ico])]
      rw [h_range_split]
      -- Bound each ε_n for n ≥ 1
      have h_sum_bound : (∑ n ∈ Finset.Ico 1 N, ε n) ≤
          (∑ n ∈ Finset.Ico 1 N, (dneg n + α * x (n-1) + 2 * (αseq n) * δ n)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        rw [Finset.mem_Ico] at hn
        exact h_eps_bound n hn.1
      -- Now each component sum is ≤ its tsum
      have h_dneg : (∑ n ∈ Finset.Ico 1 N, dneg n) ≤ (∑ n ∈ Finset.range N, dneg n) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro n hn; simp [Finset.mem_range, Finset.mem_Ico] at hn ⊢; omega)
          (fun n _ _ => hdneg_nonneg n)
      have h_x_sum_le : (∑ n ∈ Finset.Ico 1 N, x (n-1)) ≤ (∑ n ∈ Finset.range N, x n) := by
        -- Ico 1 N under n ↦ n-1 maps into range N
        calc
          (∑ n ∈ Finset.Ico 1 N, x (n-1)) = (∑ k ∈ (Finset.Ico 1 N).image (fun n : ℕ => n-1), x k) := by
            rw [Finset.sum_image]
            intro a ha b hb h
            simp at ha hb
            have hsucc : (a - 1) + 1 = (b - 1) + 1 := congrArg (fun t => t + 1) h
            rwa [Nat.sub_add_cancel ha.1, Nat.sub_add_cancel hb.1] at hsucc
          _ ≤ (∑ k ∈ Finset.range N, x k) := by
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (by
                intro k hk
                rw [Finset.mem_image] at hk
                rcases hk with ⟨n, hn, rfl⟩
                simp [Finset.mem_range, Finset.mem_Ico] at hn ⊢
                omega)
              (fun k _ _ => hx_nonneg k)
      have h_αδ : (∑ n ∈ Finset.Ico 1 N, ((αseq n) * δ n)) ≤ (∑ n ∈ Finset.range N, ((αseq n) * δ n)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (by intro n hn; simp [Finset.mem_range, Finset.mem_Ico] at hn ⊢; omega)
          (fun n _ _ => h_αδ_nonneg n)
      -- Bound each sum by its tsum
      have h_dneg_tsum : (∑ n ∈ Finset.range N, dneg n) ≤ (∑' n, dneg n) := h_partial_le_tsum dneg hdneg_nonneg hdneg_sum N
      have h_x_tsum : (∑ n ∈ Finset.range N, x n) ≤ (∑' n, x n) := h_partial_le_tsum x hx_nonneg hx_sum N
      have h_αδ_tsum : (∑ n ∈ Finset.range N, ((αseq n) * δ n)) ≤ (∑' n, (αseq n) * δ n) :=
        h_partial_le_tsum (fun n => (αseq n) * δ n) h_αδ_nonneg h_sum_αδ N
      -- Combine: sum over Ico ≤ sum over range ≤ tsum
      have h_total : (∑ n ∈ Finset.Ico 1 N, (dneg n + α * x (n-1) + 2 * (αseq n) * δ n)) ≤
          (∑' n, dneg n) + α * (∑' n, x n) + 2 * (∑' n, (αseq n) * δ n) := by
        have h1 : (∑ n ∈ Finset.Ico 1 N, dneg n) ≤ (∑' n, dneg n) := le_trans h_dneg h_dneg_tsum
        have h2 : (∑ n ∈ Finset.Ico 1 N, x (n-1)) ≤ (∑' n, x n) := le_trans h_x_sum_le h_x_tsum
        have h3 : (∑ n ∈ Finset.Ico 1 N, ((αseq n) * δ n)) ≤ (∑' n, (αseq n) * δ n) := le_trans h_αδ h_αδ_tsum
        have hα_nonneg : 0 ≤ α := by linarith
        have h2' : α * (∑ n ∈ Finset.Ico 1 N, x (n-1)) ≤ α * (∑' n, x n) :=
          mul_le_mul_of_nonneg_left h2 hα_nonneg
        have h3' : 2 * (∑ n ∈ Finset.Ico 1 N, ((αseq n) * δ n)) ≤
            2 * (∑' n, (αseq n) * δ n) := by nlinarith
        calc
          (∑ n ∈ Finset.Ico 1 N, (dneg n + α * x (n-1) + 2 * (αseq n) * δ n))
              = (∑ n ∈ Finset.Ico 1 N, dneg n)
                + α * (∑ n ∈ Finset.Ico 1 N, x (n-1))
                + 2 * (∑ n ∈ Finset.Ico 1 N, ((αseq n) * δ n)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            congr 1
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            ring
          _ ≤ (∑' n, dneg n) + α * (∑' n, x n) + 2 * (∑' n, (αseq n) * δ n) := by
            nlinarith
      -- Final bound
      nlinarith
  have h_eps_tendsto_zero : Filter.Tendsto ε Filter.atTop (nhds 0) := h_sum_eps.tendsto_atTop_zero
  -- ============== w_n = ‖u_{n+1} - u_n‖ → 0 ==============
  set w := fun n : ℕ => ‖u (n+1) - u n‖ with hw_def
  have hw_nonneg : ∀ n, 0 ≤ w n := by intro n; positivity
  have h_rec (n : ℕ) (hn : 1 ≤ n) : w n ≤ Real.sqrt (ε n) + α * w (n-1) := by
    dsimp [w, ε]
    calc
      ‖u (n+1) - u n‖ = ‖(u (n+1) - u n - (αseq n) • (u n - u (n-1))) + (αseq n) • (u n - u (n-1))‖ := by abel_nf
      _ ≤ ‖u (n+1) - u n - (αseq n) • (u n - u (n-1))‖ + ‖(αseq n) • (u n - u (n-1))‖ := norm_add_le _ _
      _ = Real.sqrt (‖u (n+1) - u n - (αseq n) • (u n - u (n-1))‖ ^ 2) + |αseq n| * ‖u n - u (n-1)‖ := by
        simp [Real.sqrt_sq (norm_nonneg _), norm_smul, abs_of_nonneg (h_alpha_nonneg n)]
      _ ≤ Real.sqrt (ε n) + α * w (n-1) := by
        have hα_le' : |αseq n| ≤ α := by rw [abs_of_nonneg (h_alpha_nonneg n)]; exact hα_bound n
        dsimp [ε, w]
        rw [Nat.sub_add_cancel hn]
        have hnorm_nonneg : 0 ≤ ‖u n - u (n - 1)‖ := norm_nonneg _
        have hmul := mul_le_mul_of_nonneg_right hα_le' hnorm_nonneg
        nlinarith
  have h_sqrt_eps_tendsto_zero : Filter.Tendsto (fun n : ℕ => Real.sqrt (ε n)) Filter.atTop (nhds 0) := by
    simpa [Function.comp] using Real.continuous_sqrt.continuousAt.tendsto.comp h_eps_tendsto_zero
  have h_w_bounded : ∃ B, ∀ n, w n ≤ B := by
    have ha_bound : ∃ M, ∀ n, ‖u n - ubar‖ ≤ M := by
      have h_conv_sqrt : Filter.Tendsto (fun n => ‖u n - ubar‖) Filter.atTop (nhds (Real.sqrt L)) := by
        have : (fun n => ‖u n - ubar‖) = Real.sqrt ∘ a := by
          ext n
          dsimp [a]
          rw [Real.sqrt_sq (norm_nonneg _)]
        rw [this]
        simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hL
      rcases h_conv_sqrt.bddAbove_range with ⟨M, hM⟩; refine ⟨M, fun n => hM (Set.mem_range_self n)⟩
    rcases ha_bound with ⟨M, hM⟩; refine ⟨2 * M, fun n => ?_⟩
    calc
      w n = ‖u (n+1) - u n‖ := rfl
      _ ≤ ‖u (n+1) - ubar‖ + ‖ubar - u n‖ := by
        simpa [dist_eq_norm] using dist_triangle (u (n+1)) ubar (u n)
      _ = ‖u (n+1) - ubar‖ + ‖u n - ubar‖ := by rw [norm_sub_rev ubar (u n)]
      _ ≤ M + M := by nlinarith [hM (n+1), hM n]
      _ = 2 * M := by ring
  rcases h_w_bounded with ⟨B, hB⟩
  have h_w_tendsto_zero : Filter.Tendsto w Filter.atTop (nhds 0) := by
    refine Metric.tendsto_nhds.mpr (fun δ hδ => ?_)
    have h_one_minus_pos : 0 < 1 - α := by linarith
    have h_δ_factor_pos : 0 < δ * (1 - α) / 2 := by positivity
    have hN_event := Metric.tendsto_nhds.mp h_sqrt_eps_tendsto_zero (δ * (1 - α) / 2) h_δ_factor_pos
    rcases Filter.mem_atTop_sets.mp hN_event with ⟨N, hN⟩
    have h_αpow_tendsto : Filter.Tendsto (fun k : ℕ => α ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have h_δ2_pos : 0 < δ / 2 := by positivity
    have hK_event := Metric.tendsto_nhds.mp (h_αpow_tendsto.mul_const B) (δ / 2) h_δ2_pos
    rcases Filter.mem_atTop_sets.mp hK_event with ⟨K, hK'⟩
    have hB_nonneg : 0 ≤ B := le_trans (hw_nonneg 0) (hB 0)
    have hαK : α ^ K * B < δ / 2 := by
      have hdist : dist (α ^ K * B) (0 * B) < δ / 2 := hK' K (le_refl K)
      rw [Real.dist_eq] at hdist
      simpa using (abs_lt.mp hdist).2
    have h_eventually : ∀ n, N + K ≤ n → w n < δ := by
      intro n hn_full; set j := n - N with hj_def; have hn_eq : n = N + j := by omega
      have h_lemma : ∀ m : ℕ, w (N + m) ≤ δ / 2 + α ^ m * B := by
        intro m; induction' m with i ih
        · have hB_wN : w N ≤ B
          · simpa using hB N
          simp
          nlinarith
        · have hNi1 : 1 ≤ N + (i+1) := by omega
          have hrec := h_rec (N + (i+1)) hNi1
          have hsqrt_le : Real.sqrt (ε (N + (i+1))) < δ * (1 - α) / 2 := by
            have hdist : dist (Real.sqrt (ε (N + (i+1)))) 0 < δ * (1 - α) / 2 :=
              hN (N + (i+1)) (by omega)
            rw [Real.dist_eq] at hdist
            simpa using (abs_lt.mp hdist).2
          have sub_eq : (N + (i+1) : ℕ) - 1 = N + i := by omega
          rw [sub_eq] at hrec
          have hα_nonneg : 0 ≤ α := by linarith
          have hmul := mul_le_mul_of_nonneg_left ih hα_nonneg
          rw [pow_succ]
          nlinarith
      have h_bound_j : w (N + j) ≤ δ / 2 + α ^ j * B := h_lemma j
      have hα_j : α ^ j * B < δ / 2 := by
        have hj_ge_K : K ≤ j := by omega
        have h_alpha_le_one : α ≤ 1 := by linarith
        have h_pow_le : α ^ j ≤ α ^ K := pow_le_pow_of_le_one (by linarith) h_alpha_le_one hj_ge_K
        nlinarith
      rw [hn_eq]; nlinarith
    exact Filter.eventually_atTop.mpr ⟨N + K, fun n hn => by
      have hwlt := h_eventually n hn
      have hwnon : 0 ≤ w n := hw_nonneg n
      simpa [Real.dist_eq, abs_of_nonneg hwnon] using hwlt⟩
  -- ============== PART 3 & 4: cluster point → ubar ==============
  -- u_n bounded: from a_n convergent
  have h_u_bounded : Bornology.IsBounded (Set.range u) := by
    have ha_bound : ∃ M, ∀ n, ‖u n - ubar‖ ≤ M := by
      have h_conv_sqrt : Filter.Tendsto (fun n => ‖u n - ubar‖) Filter.atTop (nhds (Real.sqrt L)) := by
        have : (fun n => ‖u n - ubar‖) = Real.sqrt ∘ a := by
          ext n
          dsimp [a]
          rw [Real.sqrt_sq (norm_nonneg _)]
        rw [this]
        simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hL
      rcases h_conv_sqrt.bddAbove_range with ⟨M, hM⟩; refine ⟨M, fun n => hM (Set.mem_range_self n)⟩
    rcases ha_bound with ⟨M, hM⟩
    refine Metric.isBounded_iff.mpr ⟨M + M, fun x hx y hy => ?_⟩
    rcases hx with ⟨n, rfl⟩
    rcases hy with ⟨m, rfl⟩
    calc
      dist (u n) (u m) ≤ dist (u n) ubar + dist ubar (u m) := dist_triangle _ _ _
      _ = ‖u n - ubar‖ + ‖u m - ubar‖ := by
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev ubar (u m)]
      _ ≤ M + M := by nlinarith [hM n, hM m]
  letI : ProperSpace H := FiniteDimensional.proper ℝ H
  have h_compact_closure : IsCompact (closure (Set.range u)) := h_u_bounded.isCompact_closure
  have h_seq_compact : IsSeqCompact (closure (Set.range u)) := IsCompact.isSeqCompact h_compact_closure
  have h_u_in_closure : ∀ n, u n ∈ closure (Set.range u) := fun n => subset_closure (Set.mem_range_self n)
  rcases h_seq_compact h_u_in_closure with ⟨u_lim, h_mem, ψ, hψ_mono, hψ_tendsto⟩
  have h_u_subseq_tendsto : Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds u_lim) := by simpa using hψ_tendsto
  -- w_n → 0 gives u(φk+1) → u_lim and u(φk-1) → u_lim
  have h_arg_tendsto : Filter.Tendsto (fun k : ℕ => u (ψ k + 1)) Filter.atTop (nhds u_lim) := by
    have h_w_comp : Filter.Tendsto (fun k : ℕ => w (ψ k)) Filter.atTop (nhds 0) := h_w_tendsto_zero.comp hψ_mono.tendsto_atTop
    have h_diff_zero : Filter.Tendsto (fun k : ℕ => u (ψ k + 1) - u (ψ k)) Filter.atTop (nhds 0) := by
      apply squeeze_zero_norm (a := fun k : ℕ => w (ψ k))
      · intro k
        simp [w]
      · exact h_w_comp
    simpa using Filter.Tendsto.add h_u_subseq_tendsto h_diff_zero
  have h_um1_tendsto : Filter.Tendsto (fun k : ℕ => u (ψ k - 1)) Filter.atTop (nhds u_lim) := by
    have h_w_comp_m1 : Filter.Tendsto (fun k : ℕ => w (ψ k - 1)) Filter.atTop (nhds 0) := by
      have h_sub_atTop : Filter.Tendsto (fun k : ℕ => ψ k - 1) Filter.atTop Filter.atTop :=
        Monotone.tendsto_atTop_atTop
          (fun a b h => by
            have hle : ψ a ≤ ψ b := hψ_mono.monotone h
            omega)
          (fun b => ⟨b+1, by
            have hle : b + 1 ≤ ψ (b + 1) := StrictMono.le_apply hψ_mono
            omega⟩)
      exact h_w_tendsto_zero.comp h_sub_atTop
    have h_diff_zero : Filter.Tendsto (fun k : ℕ => u (ψ k) - u (ψ k - 1)) Filter.atTop (nhds 0) := by
      apply squeeze_zero_norm (a := fun k : ℕ => w (ψ k - 1))
      · intro k
        by_cases hk : 1 ≤ ψ k
        · change ‖u (ψ k) - u (ψ k - 1)‖ ≤ ‖u ((ψ k - 1) + 1) - u (ψ k - 1)‖
          rw [Nat.sub_add_cancel hk]
        · have hψ0 : ψ k = 0 := by omega
          simp [w, hψ0]
      · exact h_w_comp_m1
    simpa using Filter.Tendsto.sub h_u_subseq_tendsto h_diff_zero
  have h_inertial_tendsto : Filter.Tendsto (fun k : ℕ => (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1)))) Filter.atTop (nhds 0) := by
    have h_norm_bound : ∀ k, ‖(αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1)))‖ ≤ α * w (ψ k - 1) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h_alpha_nonneg (ψ k))]
      dsimp [w]
      by_cases hk : 1 ≤ ψ k
      · rw [show (ψ k - 1) + 1 = ψ k by omega]
        nlinarith [hα_bound (ψ k), norm_nonneg (u (ψ k) - u (ψ k - 1))]
      · have hψ0 : ψ k = 0 := by omega
        have h_rhs_nonneg : 0 ≤ α * ‖u 1 - u 0‖ :=
          mul_nonneg hα_pos.le (norm_nonneg _)
        simpa [w, hψ0] using h_rhs_nonneg
    have h_w_m1_tendsto : Filter.Tendsto (fun k : ℕ => w (ψ k - 1)) Filter.atTop (nhds 0) := by
      have h_sub_atTop : Filter.Tendsto (fun k : ℕ => ψ k - 1) Filter.atTop Filter.atTop :=
        Monotone.tendsto_atTop_atTop
          (fun a b h => by
            have hle : ψ a ≤ ψ b := hψ_mono.monotone h
            omega)
          (fun b => ⟨b+1, by
            have hle : b + 1 ≤ ψ (b + 1) := StrictMono.le_apply hψ_mono
            omega⟩)
      exact h_w_tendsto_zero.comp h_sub_atTop
    apply squeeze_zero_norm h_norm_bound
    simpa using (h_w_m1_tendsto.const_mul α)
  -- u_lim solves MQVI (using hT_cont + continuity)
  have h_u_lim_solution : IsSolutionMixedQuasiVarIneq T φ hφ_cont u_lim := by
    intro v
    have h_limit : Filter.Tendsto (fun k : ℕ => (⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
        (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))⟫_ℝ : EReal)
        + (1 : EReal) * φ v (u (ψ k + 1)) - (1 : EReal) * φ (u (ψ k + 1)) (u (ψ k + 1)))
        Filter.atTop (nhds ((⟪T u_lim, v - u_lim⟫_ℝ : EReal) + φ v u_lim - φ u_lim u_lim)) := by
      have h_vec_tendsto : Filter.Tendsto (fun k : ℕ => T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
          (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1)))) Filter.atTop (nhds (T u_lim)) := by
        have h_T : Filter.Tendsto (fun k : ℕ => T (u (ψ k + 1))) Filter.atTop (nhds (T u_lim)) :=
          hT_cont.tendsto u_lim |>.comp h_arg_tendsto
        have h_sum : Filter.Tendsto (fun k : ℕ => T (u (ψ k + 1)) + (u (ψ k + 1))) Filter.atTop (nhds (T u_lim + u_lim)) :=
          Filter.Tendsto.add h_T h_arg_tendsto
        have h_sub1 : Filter.Tendsto (fun k : ℕ => T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k))) Filter.atTop (nhds (T u_lim)) := by
          simpa using Filter.Tendsto.sub h_sum h_u_subseq_tendsto
        simpa [sub_sub, add_comm, add_left_comm, add_assoc] using Filter.Tendsto.sub h_sub1 h_inertial_tendsto
      have h_v_tendsto : Filter.Tendsto (fun k : ℕ => v - (u (ψ k + 1))) Filter.atTop (nhds (v - u_lim)) :=
        Filter.Tendsto.sub (tendsto_const_nhds (x := v)) h_arg_tendsto
      have h_inner_real : Filter.Tendsto (fun k : ℕ => ⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
          (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))⟫_ℝ) Filter.atTop (nhds (⟪T u_lim, v - u_lim⟫_ℝ)) :=
        by
          have h_pair_prod : Filter.Tendsto
              (fun k : ℕ => (T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
                (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))))
              Filter.atTop (nhds (T u_lim) ×ˢ nhds (v - u_lim)) :=
            Filter.Tendsto.prodMk h_vec_tendsto h_v_tendsto
          have h_pair : Filter.Tendsto
              (fun k : ℕ => (T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
                (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))))
              Filter.atTop (nhds (T u_lim, v - u_lim)) := by
            simpa [nhds_prod_eq] using h_pair_prod
          simpa using (continuous_inner.tendsto (T u_lim, v - u_lim)).comp h_pair
      have h_inner : Filter.Tendsto (fun k : ℕ => (⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
          (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))⟫_ℝ : EReal)) Filter.atTop
          (nhds (⟪T u_lim, v - u_lim⟫_ℝ : EReal)) := by simpa [EReal.tendsto_coe] using h_inner_real
      have h_phi1 : Filter.Tendsto (fun k : ℕ => φ v (u (ψ k + 1))) Filter.atTop (nhds (φ v u_lim)) :=
        by
          have h_pair_prod : Filter.Tendsto (fun k : ℕ => (v, u (ψ k + 1)))
              Filter.atTop (nhds v ×ˢ nhds u_lim) :=
            Filter.Tendsto.prodMk (tendsto_const_nhds (x := v)) h_arg_tendsto
          have h_pair : Filter.Tendsto (fun k : ℕ => (v, u (ψ k + 1)))
              Filter.atTop (nhds (v, u_lim)) := by
            simpa [nhds_prod_eq] using h_pair_prod
          simpa [Function.uncurry] using (hφ_cont.tendsto (v, u_lim)).comp h_pair
      have h_phi2 : Filter.Tendsto (fun k : ℕ => φ (u (ψ k + 1)) (u (ψ k + 1))) Filter.atTop (nhds (φ u_lim u_lim)) :=
        by
          have h_pair_prod : Filter.Tendsto (fun k : ℕ => (u (ψ k + 1), u (ψ k + 1)))
              Filter.atTop (nhds u_lim ×ˢ nhds u_lim) :=
            Filter.Tendsto.prodMk h_arg_tendsto h_arg_tendsto
          have h_pair : Filter.Tendsto (fun k : ℕ => (u (ψ k + 1), u (ψ k + 1)))
              Filter.atTop (nhds (u_lim, u_lim)) := by
            simpa [nhds_prod_eq] using h_pair_prod
          simpa [Function.uncurry] using (hφ_cont.tendsto (u_lim, u_lim)).comp h_pair
      have h_phi1_real : Filter.Tendsto
          (fun k : ℕ => (φ v (u (ψ k + 1))).toReal) Filter.atTop
          (nhds (φ v u_lim).toReal) := by
        rw [← EReal.tendsto_coe]
        have hsrc :
            (fun k : ℕ => (((φ v (u (ψ k + 1))).toReal : ℝ) : EReal)) =
              fun k : ℕ => φ v (u (ψ k + 1)) := by
          funext k
          exact EReal.coe_toReal (h_phi_finite v (u (ψ k + 1))).1
            (h_phi_finite v (u (ψ k + 1))).2
        have htgt : (((φ v u_lim).toReal : ℝ) : EReal) = φ v u_lim :=
          EReal.coe_toReal (h_phi_finite v u_lim).1 (h_phi_finite v u_lim).2
        rw [hsrc, htgt]
        exact h_phi1
      have h_phi2_real : Filter.Tendsto
          (fun k : ℕ => (φ (u (ψ k + 1)) (u (ψ k + 1))).toReal) Filter.atTop
          (nhds (φ u_lim u_lim).toReal) := by
        rw [← EReal.tendsto_coe]
        have hsrc :
            (fun k : ℕ =>
              (((φ (u (ψ k + 1)) (u (ψ k + 1))).toReal : ℝ) : EReal)) =
              fun k : ℕ => φ (u (ψ k + 1)) (u (ψ k + 1)) := by
          funext k
          exact EReal.coe_toReal (h_phi_finite (u (ψ k + 1)) (u (ψ k + 1))).1
            (h_phi_finite (u (ψ k + 1)) (u (ψ k + 1))).2
        have htgt : (((φ u_lim u_lim).toReal : ℝ) : EReal) = φ u_lim u_lim :=
          EReal.coe_toReal (h_phi_finite u_lim u_lim).1 (h_phi_finite u_lim u_lim).2
        rw [hsrc, htgt]
        exact h_phi2
      have h_limit_real : Filter.Tendsto
          (fun k : ℕ => ⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
            (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))), v - (u (ψ k + 1))⟫_ℝ
            + (φ v (u (ψ k + 1))).toReal -
              (φ (u (ψ k + 1)) (u (ψ k + 1))).toReal)
          Filter.atTop
          (nhds (⟪T u_lim, v - u_lim⟫_ℝ + (φ v u_lim).toReal -
            (φ u_lim u_lim).toReal)) :=
        (h_inner_real.add h_phi1_real).sub h_phi2_real
      have h_limit_coe := EReal.tendsto_coe.mpr h_limit_real
      have hsrc :
          (fun k : ℕ =>
            ((⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
              (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))),
              v - (u (ψ k + 1))⟫_ℝ + (φ v (u (ψ k + 1))).toReal -
              (φ (u (ψ k + 1)) (u (ψ k + 1))).toReal : ℝ) : EReal)) =
            fun k : ℕ => (⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) -
              (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))),
              v - (u (ψ k + 1))⟫_ℝ : EReal)
              + (1 : EReal) * φ v (u (ψ k + 1))
              - (1 : EReal) * φ (u (ψ k + 1)) (u (ψ k + 1)) := by
        funext k
        have hp1 : (((φ v (u (ψ k + 1))).toReal : ℝ) : EReal) =
            φ v (u (ψ k + 1)) :=
          EReal.coe_toReal (h_phi_finite v (u (ψ k + 1))).1
            (h_phi_finite v (u (ψ k + 1))).2
        have hp2 : (((φ (u (ψ k + 1)) (u (ψ k + 1))).toReal : ℝ) : EReal) =
            φ (u (ψ k + 1)) (u (ψ k + 1)) :=
          EReal.coe_toReal (h_phi_finite (u (ψ k + 1)) (u (ψ k + 1))).1
            (h_phi_finite (u (ψ k + 1)) (u (ψ k + 1))).2
        rw [EReal.coe_sub, EReal.coe_add, hp1, hp2, one_mul, one_mul]
      have htgt : ((⟪T u_lim, v - u_lim⟫_ℝ + (φ v u_lim).toReal -
            (φ u_lim u_lim).toReal : ℝ) : EReal) =
          (⟪T u_lim, v - u_lim⟫_ℝ : EReal) + φ v u_lim - φ u_lim u_lim := by
        have hp1 : (((φ v u_lim).toReal : ℝ) : EReal) = φ v u_lim :=
          EReal.coe_toReal (h_phi_finite v u_lim).1 (h_phi_finite v u_lim).2
        have hp2 : (((φ u_lim u_lim).toReal : ℝ) : EReal) = φ u_lim u_lim :=
          EReal.coe_toReal (h_phi_finite u_lim u_lim).1 (h_phi_finite u_lim u_lim).2
        rw [EReal.coe_sub, EReal.coe_add, hp1, hp2]
      rw [hsrc, htgt] at h_limit_coe
      exact h_limit_coe
    have h_nonneg_all (k : ℕ) : (0 : EReal) ≤ (⟪T (u (ψ k + 1)) + (u (ψ k + 1)) - (u (ψ k)) - (αseq (ψ k)) • ((u (ψ k)) - (u (ψ k - 1))),
        v - (u (ψ k + 1))⟫_ℝ : EReal) + (1 : EReal) * φ v (u (ψ k + 1)) - (1 : EReal) * φ (u (ψ k + 1)) (u (ψ k + 1)) := by
      simpa using alg.step (ψ k) v
    have h_nonneg_limit : (0 : EReal) ≤ (⟪T u_lim, v - u_lim⟫_ℝ : EReal) + φ v u_lim - φ u_lim u_lim :=
      ge_of_tendsto h_limit (Filter.Eventually.of_forall h_nonneg_all)
    simpa
  have h_u_lim_eq_ubar : u_lim = ubar := hubar_unique u_lim h_u_lim_solution
  -- L = 0: since a_{φ(k)} → ‖u_lim - ubar‖² = 0 and a_n → L
  have h_L_eq_zero : L = 0 := by
    have h_a_subseq : Filter.Tendsto (a ∘ ψ) Filter.atTop (nhds (‖u_lim - ubar‖ ^ 2)) := by
      change Filter.Tendsto (fun k : ℕ => ‖u (ψ k) - ubar‖ ^ 2) Filter.atTop
        (nhds (‖u_lim - ubar‖ ^ 2))
      have h_cont : Continuous fun x : H => ‖x - ubar‖ ^ 2 :=
        ((continuous_id.sub continuous_const).norm).pow 2
      have h_comp := (h_cont.tendsto u_lim).comp h_u_subseq_tendsto
      simpa [Function.comp] using h_comp
    have h_a_subseq_L : Filter.Tendsto (a ∘ ψ) Filter.atTop (nhds L) := hL.comp hψ_mono.tendsto_atTop
    have h_sq_zero : ‖u_lim - ubar‖ ^ 2 = 0 := by rw [h_u_lim_eq_ubar, sub_self]; simp
    have h_a_subseq_zero : Filter.Tendsto (a ∘ ψ) Filter.atTop (nhds 0) := by simpa [h_sq_zero] using h_a_subseq
    exact tendsto_nhds_unique h_a_subseq_L h_a_subseq_zero
  -- ‖u_n - ubar‖ → 0 → u_n → ubar
  have h_norm_tendsto_zero : Filter.Tendsto (fun n : ℕ => ‖u n - ubar‖) Filter.atTop (nhds 0) := by
    have : (fun n : ℕ => ‖u n - ubar‖) = Real.sqrt ∘ a := by
      ext n
      dsimp [Function.comp, a]
      rw [Real.sqrt_sq_eq_abs]
      exact (abs_of_nonneg (norm_nonneg _)).symm
    rw [this]; rw [h_L_eq_zero] at hL
    have h_sqrt_cont : ContinuousAt Real.sqrt 0 := by simpa using Real.continuous_sqrt.continuousAt
    simpa using h_sqrt_cont.tendsto.comp hL
  rw [Metric.tendsto_nhds]; intro ε' hε'
  have h_event := Metric.tendsto_nhds.mp h_norm_tendsto_zero ε' hε'
  rcases Filter.mem_atTop_sets.mp h_event with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hdist : dist ‖u n - ubar‖ 0 < ε' := hN n hn
  have : dist (u n) ubar = ‖u n - ubar‖ := dist_eq_norm _ _
  rw [this]
  rw [Real.dist_eq] at hdist
  rw [sub_zero] at hdist
  rwa [abs_of_nonneg (norm_nonneg _)] at hdist
