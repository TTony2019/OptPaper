import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.algo_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1

namespace Guler1991

private theorem proximal_time_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {ρ : ℕ → ℝ} (P : ProximalPointTrajectory f ρ) {n : ℕ} (hn : 0 < n) :
    0 < proximalTime ρ n := by
  unfold proximalTime
  apply Finset.sum_pos
  · intro k hk
    exact P.positive k
  · exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)

private theorem proximal_time_succ (ρ : ℕ → ℝ) (i : ℕ) :
    proximalTime ρ (i + 1) = proximalTime ρ i + ρ (i + 1) := by
  simp only [proximalTime, Finset.sum_range_succ]

theorem fundamental_proximal_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ) (σ : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hσ : ∀ n, σ n = proximalTime ρ n) (n : ℕ) (u : H)
    (hn : 0 < n) (y : ℕ → H) (hy : y n = proximalResidual P ⟨n, hn⟩) :
    f (P.x n) - f u ≤ (‖u - P.x 0‖ ^ 2 / (2 * σ n) - ‖u - P.x n‖ ^ 2 / (2 * σ n) - σ n * ‖y n‖ ^ 2 / 2 : ℝ) := by
  have hres (k : ℕ+) : proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k) := by
    have hk : (k : ℕ) - 1 + 1 = k :=
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.ne_zero)
    have hstep := P.step ((k : ℕ) - 1)
    rw [hk] at hstep
    exact (proximalPoint_subdifferential_resolvent hproper hconvex hstep).1
  have hσpos : 0 < σ n := by
    rw [hσ]
    exact proximal_time_pos P hn
  have hσzero : σ 0 = 0 := by
    rw [hσ]
    simp [proximalTime]
  have hσsucc : ∀ i, σ (i + 1) = σ i + ρ (i + 1) := by
    intro i
    rw [hσ i, hσ (i + 1), proximal_time_succ]
  have hσnonneg : ∀ i, 0 ≤ σ i := by
    intro i
    rw [hσ i]
    exact Finset.sum_nonneg fun j hj => (P.positive j).le
  by_cases hutop : f u = ⊤
  · simp [hutop]
  have hubot : f u ≠ ⊥ := hproper.1 u
  have hFtop : ∀ k : ℕ+, f (P.x k) ≠ ⊤ := by
    obtain ⟨w, hw⟩ := hproper.2
    have hwtop : f w < ⊤ := (ERealFunction.mem_dom_iff f w).mp hw
    intro k htop
    have hk := hres k w
    change f w ≥ f (P.x k) + (inner ℝ (proximalResidual P k) (w - P.x k) : ℝ) at hk
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hk
    exact (not_le_of_gt hwtop) hk
  let r : ℕ+ → H := fun k => proximalResidual P k
  have hranti : Antitone (fun k : ℕ+ => ‖r k‖) := by
    simpa [r] using proximal_subgradient_norm_antitone hproper hclosed hconvex P r (fun k => rfl) hres
  have hstep : ∀ (i : ℕ) (v : H), f v ≠ ⊤ →
      2 * ρ (i + 1) * ((f v).toReal - (f (P.x (i + 1))).toReal) ≥
        ρ (i + 1) ^ 2 * ‖r ⟨i + 1, Nat.succ_pos i⟩‖ ^ 2 +
          ‖v - P.x (i + 1)‖ ^ 2 - ‖v - P.x i‖ ^ 2 := by
    intro i v hvtop
    let k : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
    have hk := hres k v
    change f v ≥ f (P.x k) + (inner ℝ (proximalResidual P k) (v - P.x k) : ℝ) at hk
    have hkreal := EReal.toReal_le_toReal hk
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 (P.x k), EReal.coe_ne_bot _⟩) hvtop
    have hsupport : inner ℝ (r k) (v - P.x k) ≤ (f v).toReal - (f (P.x k)).toReal := by
      rw [EReal.toReal_add (hFtop k) (hproper.1 (P.x k)) (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hkreal
      norm_num at hkreal
      linarith
    have hρ : 0 < ρ (i + 1) := P.positive i
    have hid : 2 * inner ℝ (P.x i - P.x (i + 1)) (v - P.x (i + 1)) =
        ‖P.x i - P.x (i + 1)‖ ^ 2 + ‖v - P.x (i + 1)‖ ^ 2 - ‖v - P.x i‖ ^ 2 := by
      have hsq := norm_sub_sq_real (v - P.x (i + 1)) (P.x i - P.x (i + 1))
      rw [real_inner_comm] at hsq
      have hvec : v - P.x (i + 1) - (P.x i - P.x (i + 1)) = v - P.x i := by abel
      rw [hvec] at hsq
      linarith
    have hscaled : 2 * ρ (i + 1) * inner ℝ (r k) (v - P.x k) ≤
        2 * ρ (i + 1) * ((f v).toReal - (f (P.x k)).toReal) := by
      gcongr
    have hr : ρ (i + 1) • r k = P.x i - P.x (i + 1) := by
      dsimp [r, k, proximalResidual]
      simp [smul_smul, hρ.ne']
    rw [← hr, norm_smul, Real.norm_eq_abs, abs_of_pos hρ] at hid
    have hscaleid : 2 * ρ (i + 1) * inner ℝ (r k) (v - P.x k) =
        2 * inner ℝ (ρ (i + 1) • r k) (v - P.x k) := by
      rw [real_inner_smul_left]
      ring
    rw [hscaleid] at hscaled
    dsimp [k] at hscaled hid
    ring_nf at hscaled hid ⊢
    nlinarith
  have hdesc : ∀ i : ℕ, i ≠ 0 → (f (P.x (i + 1))).toReal ≤ (f (P.x i)).toReal -
      ρ (i + 1) * ‖r ⟨i + 1, Nat.succ_pos i⟩‖ ^ 2 := by
    intro i hi
    have htopi : f (P.x i) ≠ ⊤ := hFtop ⟨i, Nat.pos_of_ne_zero hi⟩
    have hs := hstep i (P.x i) htopi
    have hρ : 0 < ρ (i + 1) := P.positive i
    have hzero : ‖P.x i - P.x i‖ ^ 2 = 0 := by simp
    rw [hzero] at hs
    have hr : ρ (i + 1) • r ⟨i + 1, Nat.succ_pos i⟩ = P.x i - P.x (i + 1) := by
      dsimp [r, proximalResidual]
      simp [smul_smul, hρ.ne']
    have hdist : ‖P.x i - P.x (i + 1)‖ ^ 2 =
        ρ (i + 1) ^ 2 * ‖r ⟨i + 1, Nat.succ_pos i⟩‖ ^ 2 := by
      rw [← hr, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      ring
    rw [hdist] at hs
    nlinarith
  have hmain : ∀ m : ℕ, m ≤ n →
      2 * σ m * ((f u).toReal - (f (P.x m)).toReal) ≥
        ‖u - P.x m‖ ^ 2 - ‖u - P.x 0‖ ^ 2 + σ m ^ 2 * ‖r ⟨n, hn⟩‖ ^ 2 := by
    intro m hm
    induction m with
    | zero => simp [hσzero]
    | succ m ihm =>
      have hmle : m ≤ n := Nat.le_trans (Nat.le_succ m) hm
      have hi := ihm hmle
      have hs := hstep m u hutop
      have hfinal : ‖r ⟨n, hn⟩‖ ^ 2 ≤ ‖r ⟨m + 1, Nat.succ_pos m⟩‖ ^ 2 := by
        have hle : (⟨m + 1, Nat.succ_pos m⟩ : ℕ+) ≤ ⟨n, hn⟩ := by
          exact hm
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hranti hle)
      have hρ : 0 < ρ (m + 1) := P.positive m
      have hcoef : 0 ≤ ρ (m + 1) ^ 2 + 2 * σ m * ρ (m + 1) := by
        exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (hσnonneg m)) hρ.le)
      have hresid : (ρ (m + 1) ^ 2 + 2 * σ m * ρ (m + 1)) * ‖r ⟨n, hn⟩‖ ^ 2 ≤
          (ρ (m + 1) ^ 2 + 2 * σ m * ρ (m + 1)) * ‖r ⟨m + 1, Nat.succ_pos m⟩‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hfinal hcoef
      rw [hσsucc m]
      by_cases hmzero : m = 0
      · subst m
        simp [hσzero] at hi ⊢
        nlinarith [sq_nonneg (‖r ⟨n, hn⟩‖), sq_nonneg (‖r ⟨1, Nat.succ_pos 0⟩‖), hσnonneg 0]
      · have hd := hdesc m hmzero
        nlinarith [sq_nonneg (‖r ⟨n, hn⟩‖), sq_nonneg (‖r ⟨m + 1, Nat.succ_pos m⟩‖), hσnonneg m]
  have hreal := hmain n (le_rfl)
  have hfinalr : r ⟨n, hn⟩ = y n := by simpa [r] using hy.symm
  rw [hfinalr] at hreal
  have hdivide : (f (P.x n)).toReal - (f u).toReal ≤
      ‖u - P.x 0‖ ^ 2 / (2 * σ n) - ‖u - P.x n‖ ^ 2 / (2 * σ n) -
        σ n * ‖y n‖ ^ 2 / 2 := by
    field_simp [ne_of_gt hσpos]
    nlinarith
  have hntop : f (P.x n) ≠ ⊤ := by simpa using hFtop ⟨n, hn⟩
  rw [← EReal.coe_toReal hntop (hproper.1 (P.x n)),
    ← EReal.coe_toReal hutop hubot, ← EReal.coe_sub]
  exact EReal.coe_le_coe hdivide
end Guler1991
