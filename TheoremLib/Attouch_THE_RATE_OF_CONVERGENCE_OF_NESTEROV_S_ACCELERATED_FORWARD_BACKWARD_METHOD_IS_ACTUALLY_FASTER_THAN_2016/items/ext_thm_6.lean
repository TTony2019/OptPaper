import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.ext_thm_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.algo_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2

namespace AttouchRate

private theorem summable_perturbation_of_weighted_error {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s alpha C : ℝ) (g z : ℕ → H) (xstar : H)
    (hC : 0 ≤ C) (hz : ∀ n, ‖z (n + 1) - xstar‖ ≤ C)
    (hg : Summable (fun n : ℕ => (n : ℝ) * ‖g n‖)) :
    Summable (fun n : ℕ => 2 * s * ((n : ℝ) + alpha - 1) *
      inner ℝ (g n) (z (n + 1) - xstar)) := by
  let K : ℝ := C * |2 * s| * (1 + |alpha - 1|)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hmajor : Summable (fun n : ℕ => K * ((n : ℝ) * ‖g n‖)) := hg.mul_left K
  apply hmajor.of_norm_bounded_eventually_nat
  filter_upwards [Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hscalar : |(n : ℝ) + alpha - 1| ≤ (1 + |alpha - 1|) * (n : ℝ) := by
    rw [show (n : ℝ) + alpha - 1 = (n : ℝ) + (alpha - 1) by ring]
    calc
      |(n : ℝ) + (alpha - 1)| ≤ |(n : ℝ)| + |alpha - 1| := abs_add_le _ _
      _ = (n : ℝ) + |alpha - 1| := by rw [abs_of_nonneg hn0]
      _ ≤ (1 + |alpha - 1|) * (n : ℝ) := by nlinarith [abs_nonneg (alpha - 1)]
  have hcoeff : |2 * s * ((n : ℝ) + alpha - 1)| ≤
      |2 * s| * ((1 + |alpha - 1|) * (n : ℝ)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hscalar (abs_nonneg _)
  calc
    ‖2 * s * ((n : ℝ) + alpha - 1) * inner ℝ (g n) (z (n + 1) - xstar)‖ =
        |2 * s * ((n : ℝ) + alpha - 1)| * |inner ℝ (g n) (z (n + 1) - xstar)| := by
          rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |2 * s * ((n : ℝ) + alpha - 1)| * (‖g n‖ * ‖z (n + 1) - xstar‖) := by
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using
              norm_inner_le_norm (𝕜 := ℝ) (g n) (z (n + 1) - xstar))
            (abs_nonneg _)
    _ ≤ |2 * s * ((n : ℝ) + alpha - 1)| * (‖g n‖ * C) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hz n) (norm_nonneg _)) (abs_nonneg _)
    _ ≤ (|2 * s| * ((1 + |alpha - 1|) * (n : ℝ))) * (‖g n‖ * C) := by
          exact mul_le_mul_of_nonneg_right hcoeff
            (mul_nonneg (norm_nonneg _) hC)
    _ = K * ((n : ℝ) * ‖g n‖) := by
          dsimp [K]
          ring

private theorem tsum_tail_succ {e : ℕ → ℝ} (he : Summable e) (n : ℕ) :
    (∑' j : ℕ, if n ≤ j then e j else 0) = e n +
      ∑' j : ℕ, if n + 1 ≤ j then e j else 0 := by
  let f : ℕ → ℝ := fun j => if n ≤ j then e j else 0
  have hf : Summable f := by
    convert he.indicator {j : ℕ | n ≤ j} using 1
    funext j
    simp [f, Set.indicator_apply]
  calc
    (∑' j : ℕ, (if n ≤ j then e j else 0)) = ∑' j, f j := rfl
    _ = f n + ∑' j : ℕ, (if j = n then 0 else f j) := hf.tsum_eq_add_tsum_ite n
    _ = e n + ∑' j : ℕ, (if n + 1 ≤ j then e j else 0) := by
      congr 1
      · simp [f]
      · apply tsum_congr
        intro j
        by_cases hj : j = n
        · subst j
          simp
        · have hiff : n ≤ j ↔ n + 1 ≤ j := by omega
          simp [f, hj, hiff]

private theorem smooth_comparison {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hyp : HypothesisH H) (y u : H) :
    hyp.phi y + inner ℝ (hyp.gradPhi y) (u - y) ≤ hyp.phi u ∧
    hyp.phi u ≤ hyp.phi y + inner ℝ (hyp.gradPhi y) (u - y) +
      hyp.L / 2 * ‖u - y‖ ^ 2 := by
  let d := u - y
  let line : ℝ →ᵃ[ℝ] H := AffineMap.lineMap y u
  have hline (t : ℝ) : line t = y + t • d := by
    rw [show line = AffineMap.lineMap y u from rfl, AffineMap.lineMap_apply_module]
    dsimp [d]
    module
  have hzero : line 0 = y := by simp [hline]
  have hone : line 1 = u := by simp [hline, d]
  have hderiv (t : ℝ) :
      HasDerivAt (hyp.phi ∘ line) (inner ℝ (hyp.gradPhi (line t)) d) t := by
    have hd : HasDerivAt (fun r : ℝ => y + r • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add y
    have hl : HasDerivAt (fun r : ℝ => line r) d t := by simpa only [hline] using hd
    simpa only [innerSL_apply_apply] using
      (hyp.gradPhi_is_gradient (line t)).comp_hasDerivAt t hl
  constructor
  · have hc : ConvexOn ℝ Set.univ (hyp.phi ∘ line) := by
      simpa using hyp.phi_convex.comp_affineMap line
    have h := hc.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      zero_lt_one (hderiv 0)
    simp only [slope, sub_zero, inv_one, one_smul, Function.comp_apply, hzero, hone] at h
    dsimp [d] at h
    linarith
  · let c := inner ℝ (hyp.gradPhi y) d
    let q := hyp.L / 2 * ‖d‖ ^ 2
    let F : ℝ → ℝ := fun t => c * t + q * t ^ 2 - hyp.phi (line t)
    have hF (t : ℝ) : HasDerivAt F
        (c + 2 * q * t - inner ℝ (hyp.gradPhi (line t)) d) t := by
      convert (((hasDerivAt_id t).const_mul c).add
        (((hasDerivAt_id t).pow 2).const_mul q)).sub (hderiv t) using 1 <;> simp only [id_eq] <;> ring
    have hm : MonotoneOn F (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t _ => (hF t).continuousAt.continuousWithinAt)
        (fun t _ => (hF t).hasDerivWithinAt) ?_
      intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hnorm : ‖line t - y‖ = t * ‖d‖ := by
        rw [hline, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      have hLip := hyp.grad_lipschitz (line t) y
      rw [hnorm] at hLip
      have hi := (le_abs_self (inner ℝ (hyp.gradPhi (line t) - hyp.gradPhi y) d)).trans
        (by simpa only [Real.norm_eq_abs] using
          norm_inner_le_norm (𝕜 := ℝ) (hyp.gradPhi (line t) - hyp.gradPhi y) d)
      have hh := hi.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg d))
      rw [inner_sub_left] at hh
      dsimp [c, q]
      nlinarith only [hh]
    have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_le_one
    simp [F, hzero, hone] at h
    dsimp [c, q, d] at h
    linarith

private theorem inexact_psi_finite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {hyp : HypothesisH H} {alpha : ℝ}
    (alg : InexactAcceleratedForwardBackward hyp alpha) (hstart : hyp.psi (alg.x 1) ≠ ⊤)
    (n : ℕ) (hn : 1 ≤ n) : hyp.psi (alg.x n) ≠ ⊤ := by
  rcases Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega) with ⟨k, rfl⟩
  by_cases hk : k = 0
  · simpa [hk] using hstart
  · obtain ⟨v, hv, _⟩ := alg.inexact_inclusion k ‖alg.g k‖ (by omega) le_rfl
    have h := (ERealFunction.mem_subdifferential_iff _ _ _).mp hv (alg.x 1)
    change (↑(inner ℝ (alg.x 1 - alg.x (k + 1)) v) : EReal) +
      hyp.psi (alg.x (k + 1)) ≤ hyp.psi (alg.x 1) at h
    intro ht
    rw [ht, EReal.coe_add_top] at h
    exact hstart (top_le_iff.mp h)

private theorem inexact_finite_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {hyp : HypothesisH H} {alpha : ℝ}
    (alg : InexactAcceleratedForwardBackward hyp alpha) (xstar : H)
    (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (hstart : hyp.psi (alg.x 1) ≠ ⊤) (n : ℕ) (hn : 1 ≤ n) :
    let theta : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
    let tilted : H → ℝ := fun u => (theta u).toReal - inner ℝ (alg.g n) u
    let G : H := hyp.s⁻¹ • (alg.y n - alg.x (n + 1))
    (theta xstar ≠ ⊤ ∧ theta xstar ≠ ⊥) ∧
    (theta (alg.x n) ≠ ⊤ ∧ theta (alg.x n) ≠ ⊥) ∧
    (theta (alg.x (n + 1)) ≠ ⊤ ∧ theta (alg.x (n + 1)) ≠ ⊥) ∧
    (∀ u : H, u = alg.x n ∨ u = xstar →
      tilted (alg.x (n + 1)) ≤ tilted u + inner ℝ G (alg.y n - u) - hyp.s / 2 * ‖G‖ ^ 2) := by
  dsimp only
  let theta : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
  let y := alg.y n
  let p := alg.x (n + 1)
  let g := alg.g n
  let G : H := hyp.s⁻¹ • (y - p)
  have hf (u : H) (hu : hyp.psi u ≠ ⊤) : theta u ≠ ⊤ ∧ theta u ≠ ⊥ :=
    ⟨(EReal.add_lt_top hu (EReal.coe_ne_top _)).ne,
      EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩⟩
  have hxfin := hf (alg.x n) (inexact_psi_finite alg hstart n hn)
  have hpfin := inexact_psi_finite alg hstart (n + 1) (by omega)
  have hsfin : hyp.psi xstar ≠ ⊤ := by
    have hle : theta xstar ≤ theta (alg.x 1) := hxstar (alg.x 1)
    intro ht
    apply (hf _ hstart).1
    unfold theta at hle
    rw [ht, EReal.top_add_coe] at hle
    exact top_le_iff.mp hle
  have hval (u : H) (hu : hyp.psi u ≠ ⊤) :
      (theta u).toReal = (hyp.psi u).toReal + hyp.phi u := by
    unfold theta
    rw [EReal.toReal_add hu (hyp.psi_proper.1 u) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
  refine ⟨hf _ hsfin, hxfin, hf _ hpfin, ?_⟩
  intro u hu
  have hufin : hyp.psi u ≠ ⊤ := by
    rcases hu with rfl | rfl
    · exact inexact_psi_finite alg hstart n hn
    · exact hsfin
  let w : H := y - hyp.s • (hyp.gradPhi y - g)
  let v : H := hyp.s⁻¹ • (w - p)
  have hv : v ∈ ERealFunction.subdifferential hyp.psi p := by
    dsimp only [v, w, p, y, g]
    rw [alg.update n hn]
    exact ProximalMapping.optimality _ _
  have hvg : v + hyp.gradPhi y - g = G := by
    dsimp only [v, w, G]
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ hyp.s_pos.ne', one_smul]
    abel
  have hG : hyp.s • G = y - p := by
    dsimp only [G]
    rw [smul_smul, mul_inv_cancel₀ hyp.s_pos.ne', one_smul]
  have hsub := (ERealFunction.mem_subdifferential_iff _ _ _).mp hv u
  change (↑(inner ℝ (u - p) v) : EReal) + hyp.psi p ≤ hyp.psi u at hsub
  have hsubreal : (hyp.psi p).toReal + inner ℝ v (u - p) ≤ (hyp.psi u).toReal := by
    have h := EReal.toReal_le_toReal hsub
      (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hyp.psi_proper.1 p⟩) hufin
    rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _) hpfin
      (hyp.psi_proper.1 p), EReal.toReal_coe, real_inner_comm v (u - p)] at h
    linarith
  have hupper := (smooth_comparison hyp y p).2
  have hlower := (smooth_comparison hyp y u).1
  have hnorm : ‖p - y‖ ^ 2 = hyp.s ^ 2 * ‖G‖ ^ 2 := by
    rw [← norm_sub_rev, ← hG, norm_smul, Real.norm_of_nonneg hyp.s_pos.le, mul_pow]
  have hL : hyp.L * hyp.s ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hyp.L_pos).mp (by simpa [one_div] using hyp.s_le_inv_L)
  have hquad : hyp.L / 2 * ‖p - y‖ ^ 2 ≤ hyp.s / 2 * ‖G‖ ^ 2 := by
    rw [hnorm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL)
      (mul_nonneg hyp.s_pos.le (sq_nonneg ‖G‖))]
  have hi : inner ℝ (hyp.gradPhi y) (p - y) - inner ℝ (hyp.gradPhi y) (u - y)
      - inner ℝ v (u - p) - inner ℝ g p + inner ℝ g u =
      inner ℝ G (y - u) - hyp.s * ‖G‖ ^ 2 := by
    calc
      _ = inner ℝ (v + hyp.gradPhi y - g) (p - u) := by
        simp only [inner_sub_left, inner_add_left, inner_sub_right]
        ring
      _ = _ := by
        rw [hvg, show p - u = (y - u) - hyp.s • G by rw [hG]; abel,
          inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  change (theta p).toReal - inner ℝ g p ≤
    (theta u).toReal - inner ℝ g u + inner ℝ G (y - u) - hyp.s / 2 * ‖G‖ ^ 2
  rw [hval p hpfin, hval u hufin]
  linarith

private theorem inexact_energy_drift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {hyp : HypothesisH H} {alpha : ℝ}
    (alg : InexactAcceleratedForwardBackward hyp alpha) (xstar : H)
    (halpha : 3 < alpha) (n : ℕ) (hn : 1 ≤ n) :
    let theta : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
    let tilted : H → ℝ := fun u => (theta u).toReal - inner ℝ (alg.g n) u
    let A := alpha - 1
    let B : ℕ → ℝ := fun k => (k : ℝ) + A
    let z := zSequence alg.x alg.y alpha (by linarith)
    let G : H := hyp.s⁻¹ • (alg.y n - alg.x (n + 1))
    let delta : ℕ → ℝ := fun k => (theta (alg.x k)).toReal - (theta xstar).toReal
    let E : ℕ → ℝ := fun k => (2 * hyp.s / A) * (B k - 1) ^ 2 * delta k + A * ‖z k - xstar‖ ^ 2
    let e := 2 * hyp.s * B n * inner ℝ (alg.g n) (z (n + 1) - xstar)
    0 ≤ delta n →
    (∀ u : H, u = alg.x n ∨ u = xstar →
      tilted (alg.x (n + 1)) ≤ tilted u + inner ℝ G (alg.y n - u) - hyp.s / 2 * ‖G‖ ^ 2) →
    z (n + 1) = z n - (hyp.s * B n / A) • G ∧
    alg.x (n + 1) - (((n : ℝ) / B n) • alg.x n + (A / B n) • xstar) =
      (A / B n) • (z (n + 1) - xstar) ∧
    E (n + 1) + (2 * hyp.s / A) * (alpha - 3) * (n : ℝ) * delta n ≤ E n + e := by
  intro theta tilted A B z G delta E e hdelta hdescent
  let b := B n
  let x := alg.x n
  let y := alg.y n
  let p := alg.x (n + 1)
  let g := alg.g n
  let r := z n - xstar
  let rnext := z (n + 1) - xstar
  have hA : 0 < A := by dsimp [A]; linarith
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hbdef : b = (n : ℝ) + A := rfl
  have hb : 0 < b := by linarith
  have hs := hyp.s_pos
  have hznext : z (n + 1) = p + ((n : ℝ) / A) • (p - x) := by
    have hz := zSequence_eq_iterate alg.x alg.y alpha (by linarith) (n + 1)
      (by omega) (alg.extrapolation (n + 1) (by omega))
    simpa [z, A, p, x, Nat.cast_add, Nat.add_sub_cancel] using hz
  have hzscaled : A • z n = b • y - (n : ℝ) • x := by
    change A • (((↑n + alpha - 1) / A) • y - ((n : ℝ) / A) • x) = _
    have hcoef (c : ℝ) : A * (c / A) = c := by field_simp
    rw [smul_sub, smul_smul, smul_smul, hcoef, hcoef,
      show (n : ℝ) + alpha - 1 = b by dsimp [b, B, A]; ring]
  have hpscaled : A • z (n + 1) = b • p - (n : ℝ) • x := by
    rw [hznext, smul_add, smul_smul, show A * ((n : ℝ) / A) = n by field_simp,
      hbdef]
    module
  have hstep : hyp.s • G = y - p := by
    change hyp.s • (hyp.s⁻¹ • (y - p)) = _
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hzstep : z (n + 1) = z n - (hyp.s * b / A) • G := by
    have hscaled :
        A • z (n + 1) = A • (z n - (hyp.s * b / A) • G) := by
      rw [smul_sub, smul_smul, hzscaled, hpscaled,
        show A * (hyp.s * b / A) = b * hyp.s by field_simp,
        ← smul_smul, hstep]
      module
    have h := congrArg (fun v : H => A⁻¹ • v) hscaled
    simpa only [smul_smul, inv_mul_cancel₀ hA.ne', one_smul] using h
  have hcompare :
      p - (((n : ℝ) / b) • x + (A / b) • xstar) = (A / b) • rnext := by
    have hscaled : b • (p - (((n : ℝ) / b) • x + (A / b) • xstar)) =
        b • ((A / b) • rnext) := by
      have hcoef (c : ℝ) : b * (c / b) = c := by field_simp
      simp only [smul_sub, smul_add, smul_smul, hcoef]
      dsimp only [rnext]
      rw [smul_sub, hpscaled]
      abel
    have h := congrArg (fun v : H => b⁻¹ • v) hscaled
    simpa only [inv_smul_smul₀ hb.ne'] using h
  refine ⟨hzstep, hcompare, ?_⟩
  have hyvec : (n : ℝ) • (y - x) + A • (y - xstar) = A • r := by
    dsimp only [r]
    rw [smul_sub A (z n) xstar, hzscaled, hbdef]
    module
  have hpvec : (n : ℝ) • (p - x) + A • (p - xstar) = A • rnext := by
    dsimp only [rnext]
    rw [smul_sub A (z (n + 1)) xstar, hpscaled, hbdef]
    module
  have hyinner := congrArg (inner ℝ G) hyvec
  simp only [inner_add_right, real_inner_smul_right] at hyinner
  have hpinner := congrArg (inner ℝ g) hpvec
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right] at hpinner
  have hx := mul_le_mul_of_nonneg_left (hdescent x (Or.inl rfl)) hn0
  have hstar := mul_le_mul_of_nonneg_left (hdescent xstar (Or.inr rfl)) hA.le
  change (n : ℝ) * ((theta p).toReal - inner ℝ g p) ≤
    (n : ℝ) * ((theta x).toReal - inner ℝ g x + inner ℝ G (y - x) -
      hyp.s / 2 * ‖G‖ ^ 2) at hx
  change A * ((theta p).toReal - inner ℝ g p) ≤
    A * ((theta xstar).toReal - inner ℝ g xstar + inner ℝ G (y - xstar) -
      hyp.s / 2 * ‖G‖ ^ 2) at hstar
  have hweighted : b * delta (n + 1) ≤ (n : ℝ) * delta n +
      A * inner ℝ G r - b * (hyp.s / 2 * ‖G‖ ^ 2) + A * inner ℝ g rnext := by
    change b * ((theta p).toReal - (theta xstar).toReal) ≤
      (n : ℝ) * ((theta x).toReal - (theta xstar).toReal) +
        A * inner ℝ G r - b * (hyp.s / 2 * ‖G‖ ^ 2) + A * inner ℝ g rnext
    rw [hbdef]
    linarith only [hx, hstar, hyinner, hpinner]
  have hscale : 0 ≤ 2 * hyp.s / A * b := by positivity
  have hweighted' := mul_le_mul_of_nonneg_left hweighted hscale
  have hnorm : ‖rnext‖ ^ 2 = ‖r‖ ^ 2 -
      2 * (hyp.s * b / A) * inner ℝ G r + (hyp.s * b / A) ^ 2 * ‖G‖ ^ 2 := by
    have hvec : rnext = r - (hyp.s * b / A) • G := by
      dsimp only [rnext, r]
      rw [hzstep]
      abel
    rw [hvec, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ hyp.s * b / A),
      mul_pow, real_inner_comm G r]
    ring
  have hcancel : (2 * hyp.s / A) * b ^ 2 * delta (n + 1) + A * ‖rnext‖ ^ 2 ≤
      (2 * hyp.s / A) * ((n : ℝ) * b) * delta n + A * ‖r‖ ^ 2 +
        2 * hyp.s * b * inner ℝ g rnext := by
    rw [hnorm]
    apply (sub_nonneg.mp ?_)
    have hm := sub_nonneg.mpr hweighted'
    convert hm using 1 <;> field_simp <;> ring
  have hBsucc : B (n + 1) - 1 = b := by
    simp only [b, B, Nat.cast_add, Nat.cast_one]
    ring
  have hweight : (n : ℝ) * b + (alpha - 3) * (n : ℝ) ≤ (b - 1) ^ 2 := by
    rw [hbdef]
    dsimp only [A]
    nlinarith only [sq_nonneg (alpha - 2)]
  have hweight' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hweight hdelta)
    (show 0 ≤ 2 * hyp.s / A by positivity)
  change (2 * hyp.s / A) * (B (n + 1) - 1) ^ 2 * delta (n + 1) +
    A * ‖rnext‖ ^ 2 + (2 * hyp.s / A) * (alpha - 3) * (n : ℝ) * delta n ≤
      (2 * hyp.s / A) * (b - 1) ^ 2 * delta n + A * ‖r‖ ^ 2 +
        2 * hyp.s * b * inner ℝ g rnext
  rw [hBsucc]
  linarith only [hcancel, hweight']

private theorem perturbed_lyapunov_energy_recursion_of_run {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {hyp : HypothesisH H} {alpha : ℝ}
    (alg : InexactAcceleratedForwardBackward hyp alpha) (xstar : H)
    (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))
    (halpha : 3 < alpha) (hstepsize : hyp.s < hyp.L⁻¹)
    (hstart : hyp.psi (alg.x 1) ≠ ⊤) :
    let theta : H → EReal := fun u => hyp.psi u + (hyp.phi u : EReal)
    let A := alpha - 1
    let B : ℕ → ℝ := fun k => (k : ℝ) + A
    let z := zSequence alg.x alg.y alpha (by linarith)
    let delta : ℕ → ℝ := fun k => (theta (alg.x k)).toReal - (theta xstar).toReal
    let E : ℕ → ℝ := fun k => (2 * hyp.s / A) * (B k - 1) ^ 2 * delta k + A * ‖z k - xstar‖ ^ 2
    let e : ℕ → ℝ := fun j => 2 * hyp.s * B j * inner ℝ (alg.g j) (z (j + 1) - xstar)
    let F : ℕ → ℝ := fun n => E n + ∑' j : ℕ, if n ≤ j then e j else 0
    (theta xstar ≠ ⊤ ∧ theta xstar ≠ ⊥) ∧
    (∀ n : ℕ, 1 ≤ n → theta (alg.x n) ≠ ⊤ ∧ theta (alg.x n) ≠ ⊥) ∧
    (∀ k : ℕ, 1 ≤ k → E k ≤ E 1 + ∑ j ∈ Finset.Ico 1 k, e j) ∧
    (Summable (fun j : ℕ => (j : ℝ) * ‖alg.g j‖) →
      (∃ C : ℝ, ∀ n : ℕ, ‖z n - xstar‖ ≤ C) ∧
      Summable e ∧
      (∀ n : ℕ, 1 ≤ n → F (n + 1) + (2 * hyp.s / A) * (alpha - 3) * (n : ℝ) * delta n ≤ F n)) := by
  intro theta A B z delta E e F
  have hA : 0 < A := by dsimp [A]; linarith
  have hs := hyp.s_pos
  have hB (j : ℕ) : 0 < B j := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hA
  have hdescent (n : ℕ) (hn : 1 ≤ n) := inexact_finite_descent alg xstar hxstar hstart n hn
  have hstar : theta xstar ≠ ⊤ ∧ theta xstar ≠ ⊥ := (hdescent 1 le_rfl).1
  have hfinite (n : ℕ) (hn : 1 ≤ n) : theta (alg.x n) ≠ ⊤ ∧ theta (alg.x n) ≠ ⊥ :=
    (hdescent n hn).2.1
  have hdelta (n : ℕ) (hn : 1 ≤ n) : 0 ≤ delta n :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hxstar (alg.x n)) hstar.2 (hfinite n hn).1)
  let D : ℕ → ℝ := fun n => (2 * hyp.s / A) * (alpha - 3) * (n : ℝ) * delta n
  have hD (n : ℕ) (hn : 1 ≤ n) : 0 ≤ D n := by
    dsimp only [D]
    have := hdelta n hn
    have : 0 < alpha - 3 := sub_pos.mpr halpha
    positivity
  have hstep (n : ℕ) (hn : 1 ≤ n) : E (n + 1) + D n ≤ E n + e n :=
    (inexact_energy_drift alg xstar halpha n hn (hdelta n hn) (hdescent n hn).2.2.2).2.2
  have htel (k : ℕ) (hk : 1 ≤ k) : E k ≤ E 1 + ∑ j ∈ Finset.Ico 1 k, e j := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      linarith only [hstep k hk, hD k hk, ih]
  refine ⟨hstar, hfinite, htel, ?_⟩
  intro herror
  have henergy (k : ℕ) (hk : 1 ≤ k) : A * ‖z k - xstar‖ ^ 2 ≤ E k := by
    dsimp only [E]
    have := hdelta k hk
    have h : 0 ≤ (2 * hyp.s / A) * (B k - 1) ^ 2 * delta k := by positivity
    linarith only [h]
  have hE1 : 0 ≤ E 1 := by
    exact (mul_nonneg hA.le (sq_nonneg _)).trans (henergy 1 le_rfl)
  let a : ℕ → ℝ := fun m => ‖z (m + 1) - xstar‖
  let b : ℕ → ℝ := fun j => (2 * hyp.s / A) * B j * ‖alg.g j‖
  have ha (j : ℕ) : 0 ≤ a j := norm_nonneg _
  have hb (j : ℕ) : 0 ≤ b j := by
    have := hB j
    dsimp only [b]
    positivity
  have hbsum : Summable b := by
    let K := (2 * hyp.s / A) * (1 + A)
    have hmajor := herror.mul_left K
    apply hmajor.of_norm_bounded_eventually_nat
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun j hj => hj⟩] with j hj
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hBj : B j ≤ (1 + A) * (j : ℝ) := by
      change (j : ℝ) + A ≤ _
      nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hj')]
    rw [Real.norm_of_nonneg (hb j)]
    dsimp only [b, K]
    calc
      (2 * hyp.s / A) * B j * ‖alg.g j‖ ≤
          (2 * hyp.s / A) * ((1 + A) * (j : ℝ)) * ‖alg.g j‖ := by gcongr
      _ = _ := by ring
  have he_bound (j : ℕ) : e j ≤ A * (b j * a j) := by
    have hi := (le_abs_self (inner ℝ (alg.g j) (z (j + 1) - xstar))).trans
      (by simpa only [Real.norm_eq_abs] using
        norm_inner_le_norm (𝕜 := ℝ) (alg.g j) (z (j + 1) - xstar))
    change 2 * hyp.s * B j * _ ≤ _
    calc
      _ ≤ 2 * hyp.s * B j * (‖alg.g j‖ * a j) := by
        have := hB j
        gcongr
      _ = _ := by
        dsimp only [b]
        field_simp
  have hrec (m : ℕ) : (a m) ^ 2 ≤ E 1 / A + ∑ j ∈ Finset.Icc 1 m, b j * a j := by
    have hI : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have ht := (henergy (m + 1) (by omega)).trans (htel (m + 1) (by omega))
    rw [hI] at ht
    have hsum := Finset.sum_le_sum (s := Finset.Icc 1 m) (fun j _ => he_bound j)
    rw [← Finset.mul_sum] at hsum
    have hmul : (a m) ^ 2 * A ≤ E 1 + A * ∑ j ∈ Finset.Icc 1 m, b j * a j := by
      change A * (a m) ^ 2 ≤ _ at ht
      linarith only [ht, hsum]
    calc
      (a m) ^ 2 ≤ (E 1 + A * ∑ j ∈ Finset.Icc 1 m, b j * a j) / A :=
        (le_div_iff₀ hA).mpr hmul
      _ = _ := by field_simp
  obtain ⟨C, hC⟩ := (discrete_boundedness_lemma a b (E 1 / A) ha hb
    (div_nonneg hE1 hA.le) hrec hbsum).1
  have hCb (m : ℕ) : a m ≤ C := hC ⟨m, rfl⟩
  have hzbound : ∃ M : ℝ, ∀ n : ℕ, ‖z n - xstar‖ ≤ M := by
    refine ⟨max C ‖z 0 - xstar‖, ?_⟩
    intro n
    cases n with
    | zero => exact le_max_right _ _
    | succ m => exact (hCb m).trans (le_max_left _ _)
  have he : Summable e := by
    have h := summable_perturbation_of_weighted_error hyp.s alpha C alg.g z xstar
      ((ha 0).trans (hCb 0)) hCb herror
    have hcoeff (j : ℕ) : (j : ℝ) + alpha - 1 = B j := by dsimp [B, A]; ring
    simpa only [hcoeff, e] using h
  refine ⟨hzbound, he, ?_⟩
  intro n hn
  change (E (n + 1) + ∑' j : ℕ, if n + 1 ≤ j then e j else 0) + D n ≤
    E n + ∑' j : ℕ, if n ≤ j then e j else 0
  rw [tsum_tail_succ he n]
  linarith only [hstep n hn]

/-- The perturbed Lyapunov recursion and signed tail correction for the inexact method. -/
theorem perturbed_lyapunov_energy_recursion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (psi : H → EReal) (phi : H → ℝ) (gradPhi : H → H)
    (L s alpha : ℝ) (x y g : ℕ → H) (xstar : H)
    (hpsi_ne_bot : ∀ u, psi u ≠ ⊥) (hpsi_lsc : LowerSemicontinuous psi)
    (hpsi_convex : ∀ (u v : H) (t : ℝ), 0 ≤ t → t ≤ 1 →
      psi ((1 - t) • u + t • v) ≤ ((1 - t : ℝ) : EReal) * psi u + (t : EReal) * psi v)
    (hphi_convex : ConvexOn ℝ Set.univ phi) (hphi_c1 : ContDiff ℝ 1 phi)
    (hgrad : ∀ u, HasFDerivAt phi (innerSL ℝ (gradPhi u)) u)
    (hL : 0 < L) (hLip : ∀ u v, ‖gradPhi u - gradPhi v‖ ≤ L * ‖u - v‖)
    (hs : 0 < s) (hstepsize : s < L⁻¹) (halpha : 3 < alpha)
    (hmin : ∀ u, psi xstar + (phi xstar : EReal) ≤ psi u + (phi u : EReal))
    (hstart : psi (x 1) ≠ ⊤)
    (hextrapolation : ∀ n : ℕ, 1 ≤ n →
      y n = x n + (((n : ℝ) - 1) / ((n : ℝ) + alpha - 1)) • (x n - x (n - 1)))
    (hupdate : ∀ n : ℕ, 1 ≤ n →
      let w := y n - s • (gradPhi (y n) - g n)
      ∀ u : H, psi (x (n + 1)) + ((1 / (2 * s) * ‖x (n + 1) - w‖ ^ 2 : ℝ) : EReal) ≤
        psi u + ((1 / (2 * s) * ‖u - w‖ ^ 2 : ℝ) : EReal)) :
    let theta : H → EReal := fun u => psi u + (phi u : EReal)
    let A := alpha - 1
    let B : ℕ → ℝ := fun k => (k : ℝ) + A
    let z : ℕ → H := fun k => (((k : ℝ) + alpha - 1) / A) • y k - ((k : ℝ) / A) • x k
    let delta : ℕ → ℝ := fun k => (theta (x k)).toReal - (theta xstar).toReal
    let E : ℕ → ℝ := fun k => (2 * s / A) * (B k - 1) ^ 2 * delta k + A * ‖z k - xstar‖ ^ 2
    let e : ℕ → ℝ := fun j => 2 * s * B j * inner ℝ (g j) (z (j + 1) - xstar)
    let F : ℕ → ℝ := fun n => E n + ∑' j : ℕ, if n ≤ j then e j else 0
    (theta xstar ≠ ⊤ ∧ theta xstar ≠ ⊥) ∧
    (∀ n : ℕ, 1 ≤ n → theta (x n) ≠ ⊤ ∧ theta (x n) ≠ ⊥) ∧
    (∀ k : ℕ, 1 ≤ k → E k ≤ E 1 + ∑ j ∈ Finset.Ico 1 k, e j) ∧
    (Summable (fun j : ℕ => (j : ℝ) * ‖g j‖) →
      (∃ C : ℝ, ∀ n : ℕ, ‖z n - xstar‖ ≤ C) ∧
      Summable e ∧
      (∀ n : ℕ, 1 ≤ n → F (n + 1) + (2 * s / A) * (alpha - 3) * (n : ℝ) * delta n ≤ F n)) := by
  have hproper : ERealFunction.IsProper psi :=
    ⟨hpsi_ne_bot, ⟨x 1, (ERealFunction.mem_dom_iff psi (x 1)).2 (lt_top_iff_ne_top.mpr hstart)⟩⟩
  let hyp : HypothesisH H :=
    { psi := psi
      phi := phi
      gradPhi := gradPhi
      psi_proper := hproper
      psi_lsc := hpsi_lsc
      psi_convex := hpsi_convex
      phi_convex := hphi_convex
      gradPhi_is_gradient := hgrad
      phi_continuously_differentiable := hphi_c1
      L := L
      L_pos := hL
      grad_lipschitz := hLip
      minimizers_nonempty := ⟨xstar, hmin⟩
      s := s
      s_pos := hs
      s_le_inv_L := hstepsize.le }
  let alg : InexactAcceleratedForwardBackward hyp alpha :=
    { x := x
      y := y
      g := g
      alpha_pos := (by linarith)
      extrapolation := hextrapolation
      update := by
        intro n hn
        refine ProximalMapping.unique _ _ _ ?_
        apply (ProximalMapping.isMinOn_iff_mem_subdifferential hs hproper ?_ _ _).mp
        · exact isMinOn_univ_iff.mpr (hupdate n hn)
        · intro u v t ht0 ht1
          simpa only [add_comm] using hpsi_convex v u t ht0 ht1 }
  exact perturbed_lyapunov_energy_recursion_of_run alg xstar hmin halpha hstepsize hstart

end AttouchRate
