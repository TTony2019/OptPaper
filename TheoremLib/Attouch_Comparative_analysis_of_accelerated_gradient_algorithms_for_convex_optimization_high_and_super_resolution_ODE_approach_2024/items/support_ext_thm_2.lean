import Mathlib
import Foundation.Hilbert.WeakConvergence
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_algo_3
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_def_3

/-! Namespaced reuse of the verified ext_thm_2 proof from Attouch–Fadili (2022).
The algorithms are related to this paper by explicit bridge lemmas. -/
namespace ComparativeSupport


open Filter
open scoped Topology

/-- Scalar consequences of the IGAHD parameter range. -/
private theorem igahd_scalar_prerequisites (α β s : ℝ) (hs₀ : 0 ≤ s) (hα : 3 ≤ α)
    (hβ : 0 < β ∧ β < 2 * Real.sqrt s) :
    0 < s ∧ 0 < α - 1 ∧ 0 < Real.sqrt s ∧ 0 < β * Real.sqrt s := by
  have hs : 0 < s := by
    by_contra! h
    have he : s = 0 := le_antisymm h hs₀
    have hb := hβ.2
    rw [he, Real.sqrt_zero, mul_zero] at hb
    exact (not_lt_of_ge hβ.1.le) hb
  refine ⟨hs, by linarith, Real.sqrt_pos.2 hs, ?_⟩
  exact mul_pos hβ.1 (Real.sqrt_pos.2 hs)

theorem igahd_grad_eq_zero_at_minimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (xStar : H)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hmin : IsMinOn f Set.univ xStar) : grad xStar = 0 := by
  have hlocal : IsLocalMin f xStar := hmin.isLocalMin Filter.univ_mem
  have hderiv : innerSL ℝ (grad xStar) = 0 :=
    hlocal.hasFDerivAt_eq_zero (hgrad_is_gradient xStar)
  have hnorm : ‖grad xStar‖ ^ 2 = 0 := by
    simpa using DFunLike.congr_fun hderiv (grad xStar)
  exact norm_eq_zero.mp ((sq_eq_zero_iff).mp hnorm)

/-- The extrapolation identity in an IGAHD trajectory at every positive index. -/
theorem igahd_extrapolation_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α β s : ℝ) (f : H → ℝ) (x y : ℕ → H)
    (hIG : IsIGAHD α β s f x y) (k : ℕ) (hk : 1 ≤ k) :
    y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) -
      (β * Real.sqrt s) • (gradient f (x k) - gradient f (x (k - 1))) -
      (β * Real.sqrt s / (k : ℝ)) • gradient f (x (k - 1)) := by
  exact (hIG.2 k hk).2.2.2.1

/-- The gradient update identity in an IGAHD trajectory at every positive index. -/
theorem igahd_gradient_step_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α β s : ℝ) (f : H → ℝ) (x y : ℕ → H)
    (hIG : IsIGAHD α β s f x y) (k : ℕ) (hk : 1 ≤ k) :
    x (k + 1) = y k - s • gradient f (y k) := by
  exact (hIG.2 k hk).2.2.2.2

noncomputable def igahdWeight (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) / (α - 1)

noncomputable def igahdMomentum {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (α β s : ℝ) (g : H → H) (x : ℕ → H) (z : H) (k : ℕ) : H :=
  x (k - 1) - z + igahdWeight α k •
    (x k - x (k - 1) + (β * Real.sqrt s) • g (x (k - 1)))

/-- The momentum increment used in the Lyapunov calculation of Attouch et al.,
Theorem 6, equations (14)–(18) of arXiv:1907.10536. -/
private theorem igahd_momentum_increment {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α β s : ℝ) (f : H → ℝ) (x y : ℕ → H)
    (z : H) (hIG : IsIGAHD α β s f x y) (hα : 3 ≤ α) (k : ℕ) (hk : 1 ≤ k) :
    igahdMomentum α β s (gradient f) x z (k + 1) -
        igahdMomentum α β s (gradient f) x z k =
      (-(s * igahdWeight α (k + 1))) • gradient f (y k) := by
  let T := igahdWeight α (k + 1)
  let U := igahdWeight α k
  let B := β * Real.sqrt s
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hα0 : α - 1 ≠ 0 := by linarith
  have hT : T = (k : ℝ) / (α - 1) := by
    dsimp [T, igahdWeight]
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hTU : T * (1 - α / (k : ℝ)) = U - 1 := by
    rw [hT]
    dsimp [U, igahdWeight]
    field_simp
    ring
  have hB : T * (B / (k : ℝ)) = (T - U) * B := by
    rw [hT]
    dsimp [U, igahdWeight]
    field_simp
    ring
  have hy := igahd_extrapolation_eq α β s f x y hIG k hk
  change y k = x k + (1 - α / (k : ℝ)) • (x k - x (k - 1)) -
    B • (gradient f (x k) - gradient f (x (k - 1))) -
    (B / (k : ℝ)) • gradient f (x (k - 1)) at hy
  have hx := igahd_gradient_step_eq α β s f x y hIG k hk
  have hindex : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  unfold igahdMomentum
  rw [hindex]
  change (x k - z + T • (x (k + 1) - x k + B • gradient f (x k))) -
    (x (k - 1) - z + U • (x k - x (k - 1) + B • gradient f (x (k - 1)))) =
      (-(s * T)) • gradient f (y k)
  calc
    _ = T • (x (k + 1) - y k) := by
      rw [hy]
      simp only [smul_add, smul_sub, smul_smul, hTU, hB]
      module
    _ = _ := by
      rw [hx]
      module

private theorem igahd_smooth_upper {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (g : H → H) (L : ℝ)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 ≤ L) (hlip : LipschitzWith L.toNNReal g) (u d : H) :
    f (u + d) ≤ f u + inner ℝ (g u) d + (L / 2) * ‖d‖ ^ 2 := by
  let p : ℝ → H := fun r => u + r • d
  let a : ℝ := inner ℝ (g u) d
  let Q : ℝ → ℝ := fun r => f u + r * a + (L / 2) * r ^ 2 * ‖d‖ ^ 2 - f (p r)
  have hQ (r : ℝ) :
      HasDerivAt Q (a + L * r * ‖d‖ ^ 2 - inner ℝ (g (p r)) d) r := by
    have hp : HasDerivAt p d r := by
      simpa only [p, Pi.add_apply, id_eq, one_smul, zero_add] using
        (hasDerivAt_const r u).add ((hasDerivAt_id r).smul_const d)
    have hfp : HasDerivAt (fun v => f (p v)) (inner ℝ (g (p r)) d) r := by
      simpa [innerSL_apply_apply, Function.comp_def] using (hgrad (p r)).comp_hasDerivAt r hp
    have he := ((hasDerivAt_const r (f u)).add ((hasDerivAt_id r).mul_const a)).add
      ((((hasDerivAt_id r).pow 2).const_mul (L / 2)).mul_const (‖d‖ ^ 2))
    convert he.sub hfp using 1
    simp
    ring_nf
    simp
  have hmono : MonotoneOn Q (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun r _ => (hQ r).continuousAt.continuousWithinAt
    · exact fun r _ => (hQ r).differentiableAt.differentiableWithinAt
    · intro r hr
      have hr0 : 0 ≤ r := (interior_subset hr : r ∈ Set.Icc 0 1).1
      have hl := hlip.dist_le_mul (p r) u
      rw [Real.coe_toNNReal _ hL, dist_eq_norm, dist_eq_norm,
        show p r - u = r • d by simp [p, add_sub_cancel_left]] at hl
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0] at hl
      have hi : inner ℝ (g (p r) - g u) d ≤ L * r * ‖d‖ ^ 2 := by
        calc
          _ ≤ ‖g (p r) - g u‖ * ‖d‖ := real_inner_le_norm _ _
          _ ≤ (L * (r * ‖d‖)) * ‖d‖ :=
            mul_le_mul_of_nonneg_right hl (norm_nonneg _)
          _ = _ := by ring
      rw [(hQ r).deriv]
      rw [inner_sub_left] at hi
      dsimp [a]
      linarith
  have h := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simpa [Q, p, a, sub_nonneg] using h

private theorem igahd_convex_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (g : H → H)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hconv : ConvexOn ℝ Set.univ f) (u v : H) :
    f u + inner ℝ (g u) (v - u) ≤ f v := by
  let p : ℝ →ᵃ[ℝ] H := AffineMap.lineMap u v
  have hc : ConvexOn ℝ Set.univ (fun r => f (p r)) := by
    simpa only [p, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap u v)
  have hp : HasDerivAt (fun r => p r) (v - u) 0 := by
    convert (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const (v - u))
      using 1
    · ext r
      simp [p, AffineMap.lineMap_apply_module']
      module
    · simp
  have hfp : HasDerivAt (fun r => f (p r)) (inner ℝ (g u) (v - u)) 0 := by
    have he := (hgrad u).comp_hasDerivAt_of_eq 0 hp (by simp [p])
    simpa [Function.comp_def, innerSL_apply_apply] using he
  have h := hc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1)
    zero_lt_one hfp
  simp [slope, p] at h
  linarith

/-- Reinforced descent for one gradient step, used in equations (16) and (17)
of the cited preprint. -/
private theorem igahd_reinforced_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (g : H → H) (s L : ℝ)
    (hgrad : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 ≤ L)
    (hlip : LipschitzWith L.toNNReal g) (hs : 0 ≤ s) (hsL : s * L ≤ 1) (u v : H) :
    f (v - s • g v) ≤ f u + inner ℝ (g v) (v - u) -
      (s / 2) * ‖g v‖ ^ 2 - (s / 2) * ‖g v - g u‖ ^ 2 := by
  have hc : (L / 2) * s ^ 2 ≤ s / 2 := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsL)]
  have step (w d : H) :
      f (w - s • d) ≤ f w - s * inner ℝ (g w) d + (s / 2) * ‖d‖ ^ 2 := by
    have hu := igahd_smooth_upper f g L hgrad hL hlip w ((-s) • d)
    simp only [neg_smul, ← sub_eq_add_neg, inner_neg_right, inner_smul_right,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_pow] at hu
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖d‖)]
  let b := g v - g u
  have hb := step u (-b)
  rw [smul_neg, sub_neg_eq_add, inner_neg_right, norm_neg] at hb
  have ha := igahd_convex_support f g hgrad hconv v (u + s • b)
  rw [show (u + s • b) - v = -(v - u) + s • b by abel, inner_add_right,
    inner_neg_right, inner_smul_right] at ha
  have hbb : inner ℝ (g v) b - inner ℝ (g u) b = ‖b‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq b
  have hspan : f v ≤ f u + inner ℝ (g v) (v - u) - (s / 2) * ‖b‖ ^ 2 := by
    nlinarith [congrArg (fun r : ℝ => s * r) hbb]
  have hfinal := step v (g v)
  rw [real_inner_self_eq_norm_sq] at hfinal
  linarith

noncomputable def igahdEnergy {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (α β s : ℝ) (f : H → ℝ) (g : H → H) (x : ℕ → H)
    (z : H) (k : ℕ) : ℝ :=
  igahdWeight α k ^ 2 * (f (x k) - f z) +
    (1 / (2 * s)) * ‖igahdMomentum α β s g x z k‖ ^ 2

/-- The one-step Lyapunov inequality before estimating its mixed gradient term. -/
theorem igahd_energy_difference {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (α β s L : ℝ) (f : H → ℝ) (g : H → H)
    (x y : ℕ → H) (z : H) (hIG : IsIGAHD α β s f x y)
    (hg : gradient f = g) (hgrad : ∀ v, HasFDerivAt f (innerSL ℝ (g v)) v)
    (hconv : ConvexOn ℝ Set.univ f) (hL : 0 ≤ L) (hlip : LipschitzWith L.toNNReal g)
    (hs : 0 < s) (hsL : s * L ≤ 1) (hα : 3 ≤ α) (hz : g z = 0)
    (k : ℕ) (hk : 1 ≤ k) (ht : 1 ≤ igahdWeight α (k + 1)) :
    let T := igahdWeight α (k + 1)
    let U := igahdWeight α k
    igahdEnergy α β s f g x z (k + 1) - igahdEnergy α β s f g x z k ≤
      (T ^ 2 - T - U ^ 2) * (f (x k) - f z) -
        T ^ 2 * (β * Real.sqrt s) * inner ℝ (g (y k)) (g (x k)) -
        (s / 2) * (T ^ 2 - T) * ‖g (y k) - g (x k)‖ ^ 2 -
        (s / 2) * T * ‖g (y k)‖ ^ 2 := by
  let T := igahdWeight α (k + 1)
  let U := igahdWeight α k
  let B := β * Real.sqrt s
  let G := g (y k)
  let V := igahdMomentum α β s g x z k
  let W := igahdMomentum α β s g x z (k + 1)
  have hT : 0 ≤ T := le_trans zero_le_one ht
  let A := (T - 1) • (y k - x k) + (y k - z)
  have hx : x (k + 1) = y k - s • G := by
    simpa only [hg] using igahd_gradient_step_eq α β s f x y hIG k hk
  have hv : W - V = (-(s * T)) • G := by
    simpa only [hg] using igahd_momentum_increment α β s f x y z hIG hα k hk
  have h1 := igahd_reinforced_descent f g s L hgrad hconv hL hlip hs.le hsL (x k) (y k)
  have h2 := igahd_reinforced_descent f g s L hgrad hconv hL hlip hs.le hsL z (y k)
  rw [← hx] at h1 h2
  rw [hz, sub_zero] at h2
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hT (sub_nonneg.mpr ht))
  have h2' := mul_le_mul_of_nonneg_left h2 hT
  have hobj :
      T ^ 2 * (f (x (k + 1)) - f z) ≤
        (T ^ 2 - T) * (f (x k) - f z) + T * inner ℝ G A -
          (s / 2) * T ^ 2 * ‖G‖ ^ 2 -
          (s / 2) * (T ^ 2 - T) * ‖G - g (x k)‖ ^ 2 - (s / 2) * T * ‖G‖ ^ 2 := by
    simp only [A, inner_add_right, inner_smul_right]
    dsimp only [G]
    nlinarith only [h1', h2']
  have hsq : ‖W‖ ^ 2 - ‖V‖ ^ 2 =
      2 * inner ℝ (W - V) W - ‖W - V‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm V W]
    ring
  have hkin : (1 / (2 * s)) * (‖W‖ ^ 2 - ‖V‖ ^ 2) =
      -T * inner ℝ G W - (s / 2) * T ^ 2 * ‖G‖ ^ 2 := by
    rw [hsq, hv, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, neg_sq, mul_pow]
    field_simp
  have hd : A - W = (s * T) • G - (B * T) • g (x k) := by
    have hW : W = x k - z + T • (x (k + 1) - x k + B • g (x k)) := by
      simp only [W, igahdMomentum, Nat.add_sub_cancel, T, B]
    rw [hW, hx]
    unfold A
    module
  have hinner :
      inner ℝ G A - inner ℝ G W = (s * T) * ‖G‖ ^ 2 - (B * T) * inner ℝ G (g (x k)) := by
    rw [← inner_sub_right, hd, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hbalance := congrArg (fun r : ℝ => T * r) hinner
  change T ^ 2 * (f (x (k + 1)) - f z) + (1 / (2 * s)) * ‖W‖ ^ 2 -
      (U ^ 2 * (f (x k) - f z) + (1 / (2 * s)) * ‖V‖ ^ 2) ≤ _
  change _ ≤ (T ^ 2 - T - U ^ 2) * (f (x k) - f z) -
    T ^ 2 * B * inner ℝ G (g (x k)) - (s / 2) * (T ^ 2 - T) * ‖G - g (x k)‖ ^ 2 -
      (s / 2) * T * ‖G‖ ^ 2
  nlinarith only [hobj, hkin, hbalance]

private theorem igahd_gradient_coercivity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s B T : ℝ) (hs : 0 < s)
    (hT : 1 ≤ T) (hlarge : s ≤ ((s - |B - s|) / 4) * T) (u v : H) :
    ((s - |B - s|) / 4) * T ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      T ^ 2 * B * inner ℝ u v + (s / 2) * (T ^ 2 - T) * ‖u - v‖ ^ 2 +
        (s / 2) * T * ‖u‖ ^ 2 := by
  let Q := ‖u‖ ^ 2 + ‖v‖ ^ 2
  let C := inner ℝ u v
  let δ := (s - |B - s|) / 4
  change s ≤ δ * T at hlarge
  have hQ : 0 ≤ Q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC : |C| ≤ Q / 2 := by
    have hi := abs_real_inner_le_norm u v
    dsimp only [C, Q]
    nlinarith only [hi, sq_nonneg (‖u‖ - ‖v‖)]
  have hm : -( |B - s| * (Q / 2)) ≤ (B - s) * C := by
    have hi : |(B - s) * C| ≤ |B - s| * (Q / 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)
    exact (neg_le_of_abs_le hi)
  have hnorm : ‖u - v‖ ^ 2 = Q - 2 * C := by
    rw [norm_sub_sq_real]
    unfold Q C
    ring
  have hbase : 2 * δ * Q ≤ B * C + (s / 2) * ‖u - v‖ ^ 2 := by
    rw [hnorm]
    dsimp only [δ]
    linarith only [hm]
  have herror : -(2 * Q) ≤ ‖u‖ ^ 2 - ‖u - v‖ ^ 2 := by
    have hi := neg_le_of_abs_le hC
    rw [hnorm]
    dsimp only [Q] at hi ⊢
    linarith only [hi, sq_nonneg ‖u‖]
  have hmain := mul_le_mul_of_nonneg_left hbase (sq_nonneg T)
  have herr := mul_le_mul_of_nonneg_left herror (mul_nonneg (by positivity : 0 ≤ s / 2)
    (zero_le_one.trans hT))
  have hsδ := mul_le_mul_of_nonneg_right hlarge (mul_nonneg (zero_le_one.trans hT) hQ)
  change δ * T ^ 2 * Q ≤ T ^ 2 * B * C +
    (s / 2) * (T ^ 2 - T) * ‖u - v‖ ^ 2 + (s / 2) * T * ‖u‖ ^ 2
  nlinarith only [hmain, herr, hsδ]

private theorem igahd_scaled_energy_tendsto_zero (G e d : ℕ → ℝ) (K : ℕ)
    (hG : ∀ k, 0 ≤ G k) (he : ∀ k, 0 ≤ e k) (hd : ∀ k, 0 ≤ d k)
    (hes : Summable e) (hstep : ∀ k ≥ K, G (k + 1) + d k ≤ G k + e k)
    (hdom : ∀ k ≥ K, G k / (k : ℝ) ≤ d k) :
    Tendsto G atTop (𝓝 0) := by
  let F : ℕ → ℝ := fun n => G (K + n) - ∑ k ∈ Finset.range n, e (K + k)
  have he' : Summable (fun k => e (K + k)) := by
    simpa only [Nat.add_comm K] using (summable_nat_add_iff K).mpr hes
  have hmono : Antitone F := antitone_nat_of_succ_le fun n => by
    have h := hstep (K + n) (by omega)
    unfold F
    rw [Finset.sum_range_succ, Nat.add_succ]
    linarith only [h, hd (K + n)]
  have hlow : BddBelow (Set.range F) := by
    refine ⟨-(∑' k, e (K + k)), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h := he'.sum_le_tsum (Finset.range n) (fun k _ => he (K + k))
    unfold F
    linarith only [h, hG (K + n)]
  have hlimit := (tendsto_atTop_ciInf hmono hlow).add he'.hasSum.tendsto_sum_nat
  let L := (⨅ n, F n) + ∑' k, e (K + k)
  have hL : Tendsto (fun n => G (K + n)) atTop (𝓝 L) := by
    refine hlimit.congr (fun n => ?_)
    unfold F
    ring
  have hL0 : 0 ≤ L := le_of_tendsto_of_tendsto' tendsto_const_nhds hL (fun n => hG (K + n))
  have htel (n : ℕ) : (∑ k ∈ Finset.range n, d (K + k)) + G (K + n) ≤
      G K + ∑ k ∈ Finset.range n, e (K + k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_succ]
      linarith only [ih, hstep (K + n) (by omega)]
  have hsd : Summable (fun n => d (K + n)) := by
    apply summable_of_sum_range_le (fun n => hd (K + n))
      (c := G K + ∑' k, e (K + k))
    intro n
    have hh := he'.sum_le_tsum (Finset.range n) (fun k _ => he (K + k))
    linarith only [htel n, hh, hG (K + n)]
  have hLzero : L = 0 := by
    by_contra! hne
    have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    have hev := (tendsto_order.mp hL).1 (L / 2) (by linarith)
    obtain ⟨j, hj⟩ := eventually_atTop.mp hev
    have hsdiv : Summable (fun n : ℕ => (L / 2) * (1 / ((K + (n + j) : ℕ) : ℝ))) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
        ((summable_nat_add_iff j).mpr hsd)
      intro n
      rw [mul_one_div]
      refine le_trans (div_le_div_of_nonneg_right (hj (n + j) (by omega)).le (by positivity)) ?_
      exact hdom (K + (n + j)) (by omega)
    have hh := (summable_mul_left_iff (show L / 2 ≠ 0 by positivity)).mp hsdiv
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (K + j)).mp
    simpa only [Nat.add_left_comm K, Nat.add_assoc, Nat.add_comm K j] using hh
  rw [hLzero] at hL
  exact (tendsto_add_atTop_iff_nat K).mp (by simpa only [Nat.add_comm K] using hL)

set_option maxHeartbeats 1200000 in
theorem igahd_rates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (α β s L : ℝ) (f : H → ℝ) (grad : H → H) (x y : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hgrad_is_gradient : ∀ z : H, HasFDerivAt f (innerSL ℝ (grad z)) z)
    (hgrad : LipschitzWith L.toNNReal grad) (hmin : IsMinOn f Set.univ xStar)
    (hIG : IsIGAHD α β s f x y) (hα : 3 ≤ α) (hβ : 0 < β ∧ β < 2 * Real.sqrt s)
    (hL : 0 ≤ L) (hsL : s * L ≤ 1) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (x k) - f xStar)
      (fun k => 1 / ((k : ℝ) ^ 2)) ∧
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
      (fun k => 1 / (k : ℝ)) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2) ∧
    Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) ∧
    (α > 3 →
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => f (x k) - f xStar)
        (fun k => 1 / ((k : ℝ) ^ 2)) ∧
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖)
        (fun k => 1 / (k : ℝ)) ∧
      ∃ z : H, IsMinOn f Set.univ z ∧ Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
        (nhds (toWeakSpace ℝ H z))) := by
  have hscalar := igahd_scalar_prerequisites α β s hIG.1 hα hβ
  rcases hscalar with ⟨hs, hα1, hsqrt, hβsqrt⟩
  have hgrad_xStar : grad xStar = 0 :=
    igahd_grad_eq_zero_at_minimizer f grad xStar hgrad_is_gradient hmin
  have hgradient : gradient f = grad :=
    gradient_eq fun z => hasGradientAt_iff_hasFDerivAt.mpr (hgrad_is_gradient z)
  let A := α - 1
  let B := β * Real.sqrt s
  let δ := (s - |B - s|) / 4
  let F : ℕ → ℝ := fun k => f (x k) - f xStar
  let E := igahdEnergy α β s f grad x xStar
  let q : ℕ → ℝ := fun k =>
    δ * igahdWeight α (k + 1) ^ 2 * (‖grad (y k)‖ ^ 2 + ‖grad (x k)‖ ^ 2)
  let p : ℕ → ℝ := fun k => ((α - 3) * (k : ℝ) + 1) / A ^ 2 * F k
  have hB : B < 2 * s := by
    have h := mul_lt_mul_of_pos_right hβ.2 hsqrt
    dsimp [B]
    nlinarith only [h, Real.sq_sqrt hs.le]
  have hδ : 0 < δ := by
    have h : |B - s| < s := abs_lt.mpr ⟨by linarith only [hβsqrt], by linarith only [hB]⟩
    dsimp only [δ]
    linarith only [h]
  have hF (k : ℕ) : 0 ≤ F k := sub_nonneg.mpr (hmin (Set.mem_univ (x k)))
  have hE (k : ℕ) : 0 ≤ E k := by
    unfold E igahdEnergy
    exact add_nonneg (mul_nonneg (sq_nonneg _) (hF k)) (by positivity)
  have hq (k : ℕ) : 0 ≤ q k := by
    unfold q
    positivity
  have hp (k : ℕ) : 0 ≤ p k := by
    have ha := sub_nonneg.mpr hα
    have hf := hF k
    unfold p
    positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (max A (A * (s / δ))))
  have hNk (k : ℕ) (hk : N ≤ k) : max 2 (max A (A * (s / δ))) ≤ (k : ℝ) :=
    hN.trans (by exact_mod_cast hk)
  have hT (k : ℕ) : igahdWeight α (k + 1) = (k : ℝ) / A := by
    simp [igahdWeight, A]
  have hstep (k : ℕ) (hk : N ≤ k) : E (k + 1) + (q k + p k) ≤ E k := by
    have hkn := hNk k hk
    have hk2 : 2 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hkn : (2 : ℝ) ≤ k)
    have hT1 : 1 ≤ igahdWeight α (k + 1) := by
      rw [hT, le_div_iff₀ hα1, one_mul]
      exact (le_max_left A _).trans ((le_max_right _ _).trans hkn)
    have hTl : s ≤ δ * igahdWeight α (k + 1) := by
      have h := (le_max_right A (A * (s / δ))).trans ((le_max_right _ _).trans hkn)
      rw [hT, ← div_le_iff₀' hδ, le_div_iff₀ hα1]
      simpa [mul_comm] using h
    have hcoeff : igahdWeight α (k + 1) ^ 2 - igahdWeight α (k + 1) -
        igahdWeight α k ^ 2 = ((3 - α) * (k : ℝ) - 1) / A ^ 2 := by
      rw [hT]
      change ((k : ℝ) / A) ^ 2 - (k : ℝ) / A - (((k : ℝ) - 1) / A) ^ 2 = _
      field_simp [ne_of_gt hα1]
      dsimp [A]
      ring
    have hdec := igahd_energy_difference α β s L f grad x y xStar hIG hgradient
      hgrad_is_gradient hconvex hL hgrad hs hsL hα hgrad_xStar k (by omega) hT1
    have hco := igahd_gradient_coercivity s B (igahdWeight α (k + 1)) hs hT1 hTl
      (grad (y k)) (grad (x k))
    have hpot : (igahdWeight α (k + 1) ^ 2 - igahdWeight α (k + 1) -
        igahdWeight α k ^ 2) * F k = -p k := by
      rw [hcoeff]
      unfold p
      ring
    change q k ≤ _ at hco
    change E (k + 1) - E k ≤ _ at hdec
    change _ ≤
      (igahdWeight α (k + 1) ^ 2 - igahdWeight α (k + 1) - igahdWeight α k ^ 2) * F k -
      _ - _ - _ at hdec
    rw [hpot] at hdec
    linarith only [hdec, hco]
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.range n, (q (N + k) + p (N + k))) + E (N + n) ≤ E N := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hk := hstep (N + n) (by omega)
      rw [Nat.add_succ]
      linarith only [hk, ih]
  have hsum_qp : Summable (fun k => q k + p k) := by
    apply (summable_nat_add_iff N).mp
    apply summable_of_sum_range_le (fun k => add_nonneg (hq (k + N)) (hp (k + N))) (c := E N)
    intro n
    simp only [Nat.add_comm _ N]
    linarith only [hsum n, hE (N + n)]
  have hsum_q : Summable q :=
    Summable.of_nonneg_of_le hq (fun k => le_add_of_nonneg_right (hp k)) hsum_qp
  have hscale : q = fun k : ℕ =>
      (δ / A ^ 2) * ((k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2 + (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) := by
    funext k
    unfold q
    rw [hT]
    ring
  have hweighted : Summable (fun k : ℕ =>
      (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2 + (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) := by
    rw [hscale] at hsum_q
    exact (summable_mul_left_iff (ne_of_gt (by positivity : 0 < δ / A ^ 2))).mp hsum_q
  have hsum_y : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => le_add_of_nonneg_right (by positivity)) hweighted
  have hsum_x : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun _ => le_add_of_nonneg_left (by positivity)) hweighted
  have hEbound (k : ℕ) (hk : N ≤ k) : E k ≤ E N := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, (q (N + k) + p (N + k)) :=
      Finset.sum_nonneg (fun k _ => add_nonneg (hq (N + k)) (hp (N + k)))
    linarith only [hsum n, hnonneg]
  have hweight_ge (k : ℕ) (hk : N ≤ k) : 1 ≤ igahdWeight α (k + 1) := by
    rw [hT, le_div_iff₀ hα1, one_mul]
    exact (le_max_left A _).trans ((le_max_right _ _).trans (hNk k hk))
  have hsz (k : ℕ) (hk : N ≤ k) : (k : ℝ) ≤ (2 * A) * igahdWeight α k := by
    have hk2 : (2 : ℝ) ≤ k := (le_max_left _ _).trans (hNk k hk)
    change (k : ℝ) ≤ (2 * A) * (((k : ℝ) - 1) / A)
    have he : (2 * A) * (((k : ℝ) - 1) / A) = 2 * ((k : ℝ) - 1) := by
      have hA : A ≠ 0 := ne_of_gt hα1
      field_simp
    rw [he]
    linarith only [hk2]
  have hvalues : Asymptotics.IsBigO Filter.atTop F (fun k : ℕ => 1 / ((k : ℝ) ^ 2)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨(2 * A) ^ 2 * E N, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro k hk
    have hk2 : (2 : ℝ) ≤ k := (le_max_left _ _).trans (hNk k hk)
    have hk0 : 0 < (k : ℝ) := by linarith only [hk2]
    have hpot : igahdWeight α k ^ 2 * F k ≤ E N := by
      apply le_trans _ (hEbound k hk)
      unfold E igahdEnergy
      exact le_add_of_nonneg_right (by positivity)
    have hsz2 : (k : ℝ) ^ 2 ≤ (2 * A) ^ 2 * igahdWeight α k ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ hk0.le (hk0.le.trans (hsz k hk))).mpr (hsz k hk)
    rw [Real.norm_of_nonneg (hF k), Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((k : ℝ) ^ 2)),
      mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 2)).mpr
    calc
      F k * (k : ℝ) ^ 2 ≤ F k * ((2 * A) ^ 2 * igahdWeight α k ^ 2) :=
        mul_le_mul_of_nonneg_left hsz2 (hF k)
      _ = (2 * A) ^ 2 * (igahdWeight α k ^ 2 * F k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpot (sq_nonneg _)
  let V := igahdMomentum α β s grad x xStar
  let U := igahdWeight α
  let S := ∑' k : ℕ, (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2
  let C := Real.sqrt (2 * s * E N) + (B / A) * Real.sqrt S
  let M := max ‖x N - xStar‖ C
  let W : ℕ → H := fun k => V k - (U k * B) • grad (x (k - 1))
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  have hC : 0 ≤ C := by unfold C; positivity
  have hW (i : ℕ) (hi : N ≤ i) : ‖W (i + 1)‖ ≤ C := by
    have hm : (1 / (2 * s)) * ‖V (i + 1)‖ ^ 2 ≤ E N := by
      refine le_trans ?_ (hEbound (i + 1) (by omega))
      unfold E igahdEnergy
      exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hF _))
    have hp : ‖V (i + 1)‖ ^ 2 ≤ 2 * s * E N := by
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < 2 * s)] at hm
      simpa only [mul_comm] using hm
    have hm' : ‖V (i + 1)‖ ≤ Real.sqrt (2 * s * E N) := by
      have hz : 0 ≤ 2 * s * E N := mul_nonneg (by positivity) (hE N)
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
        (by simpa only [Real.sq_sqrt hz] using hp)
    have hg : (i : ℝ) ^ 2 * ‖grad (x i)‖ ^ 2 ≤ S :=
      hsum_x.le_tsum i (fun _ _ => by positivity)
    have hg' : (i : ℝ) * ‖grad (x i)‖ ≤ Real.sqrt S := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt hS] using hg
    have hcoef : U (i + 1) * B = (B / A) * (i : ℝ) := by
      change igahdWeight α (i + 1) * B = _
      rw [hT]
      ring
    unfold W C
    rw [Nat.add_sub_cancel, hcoef]
    refine (norm_sub_le _ _).trans (add_le_add hm' ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (B / A) * (i : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hg' (by positivity)
  have hW_eq (i : ℕ) :
      W (i + 1) = (x i - xStar) + U (i + 1) • (x (i + 1) - x i) := by
    unfold W V igahdMomentum
    simp only [Nat.add_sub_cancel, U, B]
    module
  have htrajectory (n : ℕ) : ‖x (N + n) - xStar‖ ≤ M := by
    induction n with
    | zero => simpa only [Nat.add_zero] using le_max_left ‖x N - xStar‖ C
    | succ n ih =>
        let i := N + n
        let t := U (i + 1)
        have ht : 1 ≤ t := hweight_ge i (by omega)
        have ht0 : 0 < t := zero_lt_one.trans_le ht
        have ht_inv : t⁻¹ ≤ 1 := by
          rw [inv_eq_one_div, div_le_iff₀ ht0, one_mul]
          exact ht
        have hrepr : x (i + 1) - xStar =
            (1 - t⁻¹) • (x i - xStar) + t⁻¹ • W (i + 1) := by
          rw [hW_eq, smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt ht0), one_smul]
          module
        rw [Nat.add_succ]
        change ‖x (i + 1) - xStar‖ ≤ M
        rw [hrepr]
        apply (norm_add_le _ _).trans
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht_inv),
          Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
        calc
          _ ≤ (1 - t⁻¹) * M + t⁻¹ * M := by
            exact add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr ht_inv))
              (mul_le_mul_of_nonneg_left ((hW i (by omega)).trans (le_max_right _ _))
                (inv_nonneg.mpr ht0.le))
          _ = M := by ring
  have hvelocity :
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k - x (k - 1)‖) (fun k => 1 / (k : ℝ)) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨(2 * A) * (C + M), Filter.eventually_atTop.mpr ⟨N + 1, ?_⟩⟩
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hi : N ≤ i := by omega
    have hT0 : 0 ≤ U (i + 1) := zero_le_one.trans (hweight_ge i hi)
    rw [Nat.succ_sub_one, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((i + 1 : ℕ) : ℝ)), mul_one_div]
    apply (le_div_iff₀ (by positivity : 0 < ((i + 1 : ℕ) : ℝ))).mpr
    have hb : U (i + 1) * ‖x (i + 1) - x i‖ ≤ C + M := by
      have hv : U (i + 1) • (x (i + 1) - x i) = W (i + 1) - (x i - xStar) := by
        rw [hW_eq]
        abel
      rw [← Real.norm_of_nonneg hT0, ← norm_smul, hv]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact (norm_sub_le _ _).trans (add_le_add (hW (N + n) (by omega)) (htrajectory n))
    calc
      _ ≤ (2 * A * U (i + 1)) * ‖x (i + 1) - x i‖ := by
        rw [mul_comm ‖x (i + 1) - x i‖]
        exact mul_le_mul_of_nonneg_right (hsz (i + 1) (by omega)) (norm_nonneg _)
      _ = (2 * A) * (U (i + 1) * ‖x (i + 1) - x i‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  refine ⟨hvalues, hvelocity, hsum_y, hsum_x, ?_⟩
  intro hstrict
  have hsum_p : Summable p :=
    Summable.of_nonneg_of_le hp (fun k => le_add_of_nonneg_left (hq k)) hsum_qp
  have hsum_F : Summable (fun k : ℕ => (k : ℝ) * F k) := by
    have hc : 0 < (α - 3) / A ^ 2 := div_pos (sub_pos.mpr hstrict) (pow_pos hα1 2)
    apply (summable_mul_left_iff (ne_of_gt hc)).mp
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg hc.le (mul_nonneg (by positivity) (hF k)))
      ?_ hsum_p
    intro k
    calc
      _ = (((α - 3) * (k : ℝ)) / A ^ 2) * F k := by ring
      _ ≤ p k := by
        apply mul_le_mul_of_nonneg_right _ (hF k)
        exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg A)
  let P : ℕ → H := fun k => x k - x (k - 1) + B • grad (x (k - 1))
  let G : ℕ → ℝ := fun k => (k : ℝ) ^ 2 * (s * F k + (1 / 2) * ‖P k‖ ^ 2)
  let D : ℕ → ℝ := fun k => (k : ℝ) * (s * F k + ‖P k‖ ^ 2)
  let C₁ := A * (C + M) + B * Real.sqrt S
  have hPbound (k : ℕ) (hk : N ≤ k) : (k : ℝ) * ‖P (k + 1)‖ ≤ C₁ := by
    have hi : ‖x k - xStar‖ ≤ M := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact htrajectory n
    have hw : U (k + 1) • (x (k + 1) - x k) = W (k + 1) - (x k - xStar) := by
      rw [hW_eq]
      abel
    have hT0 : 0 ≤ U (k + 1) := zero_le_one.trans (hweight_ge k hk)
    have hv := (norm_sub_le (W (k + 1)) (x k - xStar)).trans
      (add_le_add (hW k hk) hi)
    rw [← hw, norm_smul, Real.norm_of_nonneg hT0] at hv
    change igahdWeight α (k + 1) * _ ≤ _ at hv
    rw [hT] at hv
    have hv' := mul_le_mul_of_nonneg_left hv hα1.le
    have hkA : A * ((k : ℝ) / A) = (k : ℝ) := by
      have hA : A ≠ 0 := ne_of_gt hα1
      field_simp
    rw [← mul_assoc, hkA] at hv'
    have hg := hsum_x.le_tsum k (fun _ _ => by positivity)
    have hg' : (k : ℝ) * ‖grad (x k)‖ ≤ Real.sqrt S := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      simpa only [mul_pow, Real.sq_sqrt hS] using hg
    have hb := mul_le_mul_of_nonneg_left hg' (show 0 ≤ B from hβsqrt.le)
    have htri : ‖P (k + 1)‖ ≤ ‖x (k + 1) - x k‖ + B * ‖grad (x k)‖ := by
      simpa only [P, Nat.add_sub_cancel, norm_smul, Real.norm_of_nonneg (show 0 ≤ B from hβsqrt.le)]
        using norm_add_le (x (k + 1) - x k) (B • grad (x k))
    have hm := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg k)
    unfold C₁
    nlinarith only [hb, hv', hm]
  have hsum_grad : Summable (fun k : ℕ => ‖grad (x k)‖) := by
    apply (summable_nat_add_iff 1).mp
    have hinv : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := by
      apply Real.summable_nat_pow_inv.mpr
      decide
    have hsx := ((summable_nat_add_iff 1).mpr hsum_x).add
      ((summable_nat_add_iff 1).mpr hinv)
    apply (summable_mul_left_iff (show (2 : ℝ) ≠ 0 by norm_num)).mp
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ hsx
    intro k
    let n := ((k + 1 : ℕ) : ℝ)
    have hn : n ≠ 0 := by dsimp [n]; positivity
    have hunit : n * n⁻¹ = 1 := mul_inv_cancel₀ hn
    have hsq := sq_nonneg (n * ‖grad (x (k + 1))‖ - n⁻¹)
    have hcross := congrArg (fun q : ℝ => q * ‖grad (x (k + 1))‖) hunit
    change 2 * ‖grad (x (k + 1))‖ ≤ n ^ 2 * ‖grad (x (k + 1))‖ ^ 2 + (n ^ 2)⁻¹
    rw [← inv_pow]
    nlinarith only [hsq, hcross]
  let C₂ := s ^ 2 / 2 + s * B / 2
  let C₃ := 4 * B * A * C₁
  let err : ℕ → ℝ := fun k => 4 * s * ((k : ℝ) * F k) +
    4 * C₂ * ((k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2 + (k : ℝ) ^ 2 * ‖grad (x k)‖ ^ 2) +
    C₃ * ‖grad (x (k - 1))‖
  have hC₁ : 0 ≤ C₁ := by
    have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
    unfold C₁
    positivity
  have herr (k : ℕ) : 0 ≤ err k := by
    have hf := hF k
    unfold err C₂ C₃
    positivity
  have hprev : Summable (fun k : ℕ => ‖grad (x (k - 1))‖) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.add_sub_cancel] using hsum_grad
  have herrsum : Summable err :=
    ((hsum_F.mul_left (4 * s)).add (hweighted.mul_left (4 * C₂))).add (hprev.mul_left C₃)
  obtain ⟨K, hK⟩ := exists_nat_ge (max α (N : ℝ))
  have hscaled (k : ℕ) (hk : K ≤ k) : G (k + 1) + D k ≤ G k + err k := by
    have hkn : max α (N : ℝ) ≤ (k : ℝ) := hK.trans (by exact_mod_cast hk)
    have hkN : N ≤ k := by exact_mod_cast ((le_max_right _ _).trans hkn : (N : ℝ) ≤ k)
    have hka : α ≤ (k : ℝ) := (le_max_left _ _).trans hkn
    let n : ℝ := k
    have hn2 : 2 ≤ n := by linarith only [hka, hα]
    have hn : 0 < n := by linarith only [hn2]
    have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ (k : ℝ) by linarith)
    let a := 1 - α / n
    let b := (B * A / n) • grad (x (k - 1))
    let u := grad (y k)
    let v := grad (x k)
    have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa using hka))
    have ha' : (n + 1) * a ≤ n - 2 := by
      have hid : (n + 1) * a = n - (α - 1) - α / n := by
        unfold a
        field_simp
        ring
      rw [hid]
      have hdiv : 0 ≤ α / n := div_nonneg (by linarith only [hα]) hn.le
      linarith only [hdiv, hα]
    have hloss : (n + 1) ^ 2 * (a ^ 2 / 2) + n ≤ n ^ 2 / 2 := by
      have hh := (sq_le_sq₀ (mul_nonneg (by positivity) ha)
        (sub_nonneg.mpr hn2)).mpr ha'
      rw [mul_pow] at hh
      nlinarith only [hh, hn2]
    have hx : x (k + 1) = y k - s • u := by
      simpa only [hgradient] using igahd_gradient_step_eq α β s f x y hIG k hk1
    have hy := igahd_extrapolation_eq α β s f x y hIG k hk1
    rw [hgradient] at hy
    have hrec : P (k + 1) - a • P k = -s • u + b := by
      have hcoef : B - B / n - a * B = B * A / n := by
        unfold a A
        ring
      unfold P
      rw [Nat.add_sub_cancel, hx, hy]
      simp only [smul_add, smul_sub, smul_smul]
      change _ = -s • u + (B * A / n) • grad (x (k - 1))
      rw [← hcoef]
      unfold a u n B
      module
    have hlook : y k - x k = P (k + 1) + s • u - B • v := by
      unfold P v
      rw [Nat.add_sub_cancel, hx]
      abel
    have hf := igahd_reinforced_descent f grad s L hgrad_is_gradient hconvex hL hgrad
      hs.le hsL (x k) (y k)
    change f (y k - s • u) ≤ f (x k) + inner ℝ u (y k - x k) -
      (s / 2) * ‖u‖ ^ 2 - (s / 2) * ‖u - v‖ ^ 2 at hf
    rw [← hx, hlook, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hf
    have hf' := mul_le_mul_of_nonneg_left hf hs.le
    have hkin :
        (1 / 2 : ℝ) * (‖P (k + 1)‖ ^ 2 - a ^ 2 * ‖P k‖ ^ 2) ≤
          -s * inner ℝ u (P (k + 1)) + inner ℝ b (P (k + 1)) := by
      have hid := norm_sub_sq_real (P (k + 1)) (a • P k)
      rw [norm_smul, Real.norm_of_nonneg ha, mul_pow] at hid
      have he : ‖P (k + 1)‖ ^ 2 - inner ℝ (P (k + 1)) (a • P k) =
          -s * inner ℝ u (P (k + 1)) + inner ℝ b (P (k + 1)) := by
        calc
          _ = inner ℝ (P (k + 1)) (P (k + 1)) - inner ℝ (a • P k) (P (k + 1)) := by
            rw [real_inner_self_eq_norm_sq, real_inner_comm (a • P k) (P (k + 1))]
          _ = inner ℝ (P (k + 1) - a • P k) (P (k + 1)) := (inner_sub_left _ _ _).symm
          _ = inner ℝ (-s • u + b) (P (k + 1)) := congrArg (fun w : H => inner ℝ w (P (k + 1))) hrec
          _ = _ := by
            rw [inner_add_left]
            exact congrArg (fun r : ℝ => r + inner ℝ b (P (k + 1))) (real_inner_smul_left _ _ _)
      linarith only [hid, he, sq_nonneg ‖P (k + 1) - a • P k‖]
    have hsB : 0 ≤ s * B := mul_nonneg hs.le hβsqrt.le
    have huv : -inner ℝ u v ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 := by
      nlinarith only [neg_le_of_abs_le (abs_real_inner_le_norm u v),
        sq_nonneg (‖u‖ - ‖v‖)]
    have hm := mul_le_mul_of_nonneg_left huv hsB
    have hbare :
        s * F (k + 1) + (1 / 2) * ‖P (k + 1)‖ ^ 2 ≤
          s * F k + (a ^ 2 / 2) * ‖P k‖ ^ 2 +
          C₂ * (‖u‖ ^ 2 + ‖v‖ ^ 2) + ‖b‖ * ‖P (k + 1)‖ := by
      unfold F C₂
      nlinarith only [hf', hkin, hm, real_inner_le_norm b (P (k + 1)),
        mul_nonneg (sq_nonneg s) (sq_nonneg ‖u - v‖),
        mul_nonneg (sq_nonneg s) (sq_nonneg ‖v‖)]
    have hw := mul_le_mul_of_nonneg_left hbare (sq_nonneg (n + 1))
    have hsquare : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
      have h := (sq_le_sq₀ (by positivity : 0 ≤ n + 1) (by positivity : 0 ≤ 2 * n)).mpr
        (show n + 1 ≤ 2 * n by linarith only [hn2])
      nlinarith only [h]
    have hqerr := mul_le_mul_of_nonneg_right hsquare
      (show 0 ≤ C₂ * (‖u‖ ^ 2 + ‖v‖ ^ 2) by unfold C₂; positivity)
    have hbnd : (n + 1) ^ 2 * (‖b‖ * ‖P (k + 1)‖) ≤ C₃ * ‖grad (x (k - 1))‖ := by
      have hh := mul_le_mul_of_nonneg_right hsquare
        (mul_nonneg (norm_nonneg b) (norm_nonneg (P (k + 1))))
      have hb' : ‖b‖ = (B * A / n) * ‖grad (x (k - 1))‖ := by
        unfold b
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hb'] at hh
      have heq : 4 * n ^ 2 * ((B * A / n) * ‖grad (x (k - 1))‖ * ‖P (k + 1)‖) =
          (4 * B * A * ‖grad (x (k - 1))‖) * (n * ‖P (k + 1)‖) := by
        field_simp
      rw [heq] at hh
      rw [hb']
      refine hh.trans ?_
      calc
        _ ≤ (4 * B * A * ‖grad (x (k - 1))‖) * C₁ :=
          mul_le_mul_of_nonneg_left (hPbound k hkN) (by positivity)
        _ = _ := by unfold C₃; ring
    have hF0 := hF k
    have hpot := mul_le_mul_of_nonneg_right (show (n + 1) ^ 2 + n ≤ n ^ 2 + 4 * n by
      nlinarith only [hn2]) (mul_nonneg hs.le hF0)
    have hvel := mul_le_mul_of_nonneg_right hloss (sq_nonneg ‖P k‖)
    unfold G D err
    rw [Nat.cast_add, Nat.cast_one]
    change (n + 1) ^ 2 * (s * F (k + 1) + (1 / 2) * ‖P (k + 1)‖ ^ 2) +
        n * (s * F k + ‖P k‖ ^ 2) ≤
      n ^ 2 * (s * F k + (1 / 2) * ‖P k‖ ^ 2) + (4 * s * (n * F k) +
        4 * C₂ * (n ^ 2 * ‖u‖ ^ 2 + n ^ 2 * ‖v‖ ^ 2) + C₃ * ‖grad (x (k - 1))‖)
    nlinarith only [hw, hqerr, hbnd, hpot, hvel]
  have hGzero : Tendsto G atTop (𝓝 0) := by
    have hG k : 0 ≤ G k := by have hf := hF k; unfold G; positivity
    have hD k : 0 ≤ D k := by have hf := hF k; unfold D; positivity
    apply igahd_scaled_energy_tendsto_zero G err D K hG herr hD herrsum hscaled
    intro k hk
    rcases eq_or_ne k 0 with r | hr
    · simp [r, D]
    · have hn : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
      unfold G D
      apply (div_le_iff₀ hn).mpr
      have hh := mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg ‖P k‖)
      nlinarith only [hh]
  have hscaledF : Tendsto (fun k : ℕ => (k : ℝ) ^ 2 * F k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => G k / s) atTop (𝓝 0) := by
      simpa using hGzero.div_const s
    refine tendsto_const_nhds.squeeze hupper (fun k => mul_nonneg (sq_nonneg _) (hF k)) ?_
    intro k
    apply (le_div_iff₀ hs).mpr
    unfold G
    nlinarith only [mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg ‖P k‖)]
  have hscaledP2 : Tendsto (fun k : ℕ => ((k : ℝ) * ‖P k‖) ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k => 2 * G k) atTop (𝓝 0) := by
      simpa using hGzero.const_mul (2 : ℝ)
    refine tendsto_const_nhds.squeeze hupper (fun k => sq_nonneg _) ?_
    intro k
    unfold G
    have hh := mul_nonneg (sq_nonneg (k : ℝ)) (mul_nonneg hs.le (hF k))
    nlinarith only [hh]
  have hscaledP : Tendsto (fun k : ℕ => (k : ℝ) * ‖P k‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto.comp hscaledP2
    rw [Real.sqrt_zero] at hh
    exact hh.congr (fun k => Real.sqrt_sq (show 0 ≤ (k : ℝ) * ‖P k‖ by positivity))
  have hscaledgrad2 : Tendsto (fun k : ℕ => ((k : ℝ) * ‖grad (x k)‖) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_pow] using hsum_x.tendsto_atTop_zero
  have hscaledgrad : Tendsto (fun k : ℕ => (k : ℝ) * ‖grad (x k)‖) atTop (𝓝 0) := by
    have hh := Real.continuous_sqrt.continuousAt (x := (0 : ℝ)).tendsto.comp hscaledgrad2
    rw [Real.sqrt_zero] at hh
    exact hh.congr (fun k => Real.sqrt_sq (show 0 ≤ (k : ℝ) * ‖grad (x k)‖ by positivity))
  have hscaledprev : Tendsto (fun k : ℕ => (k : ℝ) * ‖grad (x (k - 1))‖) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero]
      using hscaledgrad.add hsum_grad.tendsto_atTop_zero
  have hscaledvel : Tendsto (fun k : ℕ => (k : ℝ) * ‖x k - x (k - 1)‖) atTop (𝓝 0) := by
    have hupper := hscaledP.add (hscaledprev.const_mul B)
    rw [mul_zero, add_zero] at hupper
    refine tendsto_const_nhds.squeeze hupper (fun k => by positivity) ?_
    intro k
    dsimp only
    have he : x k - x (k - 1) = P k - B • grad (x (k - 1)) := by unfold P; abel
    have hh := norm_sub_le (P k) (B • grad (x (k - 1)))
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ B from hβsqrt.le)] at hh
    rw [he]
    convert mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k) using 1
    ring
  have hlittle (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (r : ℕ)
      (ht : Tendsto (fun k : ℕ => (k : ℝ) ^ r * u k) atTop (𝓝 0)) :
      Asymptotics.IsLittleO atTop u (fun k : ℕ => 1 / (k : ℝ) ^ r) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp ht).2 ε hε, eventually_ge_atTop (1 : ℕ)] with k hb hk
    have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [Real.norm_of_nonneg (hu k), Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ) ^ r),
      mul_one_div, le_div_iff₀ (pow_pos hk0 r), mul_comm]
    exact hb.le
  refine ⟨hlittle F hF 2 hscaledF, ?_, ?_⟩
  · simpa only [pow_one] using
      hlittle (fun k => ‖x k - x (k - 1)‖) (fun _ => norm_nonneg _) 1
        (by simpa only [pow_one] using hscaledvel)
  let minimizers : Set H := {z | IsMinOn f Set.univ z}
  apply opial_lemma (C := minimizers) ⟨xStar, hmin⟩ x
  · intro z hz
    change IsMinOn f Set.univ z at hz
    have hfz : f z = f xStar := le_antisymm (hz (Set.mem_univ xStar)) (hmin (Set.mem_univ z))
    have hgz := igahd_grad_eq_zero_at_minimizer f grad z hgrad_is_gradient hz
    let Vz := igahdMomentum α β s grad x z
    let Ez := igahdEnergy α β s f grad x z
    have hEz (k : ℕ) : 0 ≤ Ez k := by
      unfold Ez igahdEnergy
      rw [hfz]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (hF k)) (by positivity)
    have hEzstep (k : ℕ) (hk : N ≤ k) : Ez (k + 1) ≤ Ez k := by
      have hkn := hNk k hk
      have hk2 : (2 : ℝ) ≤ k := (le_max_left _ _).trans hkn
      have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
      have hT1 := hweight_ge k hk
      have hTl : s ≤ δ * igahdWeight α (k + 1) := by
        have h := (le_max_right A (A * (s / δ))).trans ((le_max_right _ _).trans hkn)
        rw [hT, ← div_le_iff₀' hδ, le_div_iff₀ hα1]
        simpa [mul_comm] using h
      let t := igahdWeight α (k + 1)
      have hcoeff : t ^ 2 - t - U k ^ 2 = ((3 - α) * (k : ℝ) - 1) / A ^ 2 := by
        unfold t
        rw [hT]
        change ((k : ℝ) / A) ^ 2 - (k : ℝ) / A - (((k : ℝ) - 1) / A) ^ 2 = _
        have hA : A ≠ 0 := ne_of_gt hα1
        field_simp
        unfold A
        ring
      have hcoef0 : t ^ 2 - t - U k ^ 2 ≤ 0 := by
        rw [hcoeff]
        have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα) (Nat.cast_nonneg k)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [he]) (sq_nonneg _)
      have hdec := igahd_energy_difference α β s L f grad x y z hIG hgradient
        hgrad_is_gradient hconvex hL hgrad hs hsL hα hgz k hk1 hT1
      have hco := igahd_gradient_coercivity s B t hs hT1 hTl (grad (y k)) (grad (x k))
      have he := mul_nonpos_of_nonpos_of_nonneg hcoef0 (hF k)
      change Ez (k + 1) - Ez k ≤
        (t ^ 2 - t - U k ^ 2) * (f (x k) - f z) -
          t ^ 2 * B * inner ℝ (grad (y k)) (grad (x k)) -
          (s / 2) * (t ^ 2 - t) * ‖grad (y k) - grad (x k)‖ ^ 2 -
          (s / 2) * t * ‖grad (y k)‖ ^ 2 at hdec
      rw [hfz] at hdec
      change q k ≤ _ at hco
      change (t ^ 2 - t - U k ^ 2) * (f (x k) - f xStar) ≤ 0 at he
      linarith only [hdec, he, hco, hq k]
    let l := ⨅ n : ℕ, Ez (n + N)
    have hzlim : Tendsto Ez atTop (𝓝 l) := by
      apply (tendsto_add_atTop_iff_nat N).mp
      apply tendsto_atTop_ciInf
      · apply antitone_nat_of_succ_le
        intro n
        simpa only [Nat.add_right_comm n 1 N] using hEzstep (n + N) (by omega)
      · exact ⟨0, by rintro _ ⟨n, rfl⟩; exact hEz _⟩
    have hwgt : ∀ᶠ k in atTop, 0 ≤ U k ∧ U k ≤ (k : ℝ) / A := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      change 0 ≤ ((k : ℝ) - 1) / A ∧ ((k : ℝ) - 1) / A ≤ (k : ℝ) / A
      exact ⟨div_nonneg (sub_nonneg.mpr hk1) hα1.le,
        div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hα1.le⟩
    have hpot0 : Tendsto (fun k => U k ^ 2 * F k) atTop (𝓝 0) := by
      have hu : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2 * F k) / A ^ 2) atTop (𝓝 0) := by
        simpa using hscaledF.div_const (A ^ 2)
      refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun k => ?_) ?_
      · exact mul_nonneg (sq_nonneg _) (hF k)
      · filter_upwards [hwgt] with k hk
        have hh := mul_le_mul_of_nonneg_right ((sq_le_sq₀ hk.1 (hk.1.trans hk.2)).mpr hk.2) (hF k)
        simpa only [div_pow, div_mul_eq_mul_div] using hh
    have hkin : Tendsto (fun k => ‖Vz k‖ ^ 2) atTop (𝓝 (2 * s * l)) := by
      have hh := (hzlim.sub hpot0).const_mul (2 * s)
      rw [sub_zero] at hh
      refine hh.congr (fun k => ?_)
      unfold Ez igahdEnergy Vz U
      rw [hfz]
      unfold F
      field_simp
      ring
    have hnorm : Tendsto (fun k => ‖Vz k‖) atTop (𝓝 (Real.sqrt (2 * s * l))) := by
      have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hkin
      exact hh.congr (fun k => Real.sqrt_sq (norm_nonneg (Vz k)))
    have hPerr : Tendsto (fun k => ‖U k • P k‖) atTop (𝓝 0) := by
      have hu : Tendsto (fun k : ℕ => ((k : ℝ) * ‖P k‖) / A) atTop (𝓝 0) := by
        simpa using hscaledP.div_const A
      refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hwgt] with k hk
      rw [norm_smul, Real.norm_of_nonneg hk.1]
      simpa only [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hk.2 (norm_nonneg (P k))
    have hinv : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
    have hvel0 := hvelocity.trans_tendsto hinv
    have hprev0 : Tendsto (fun k => ‖x k - z - Vz k‖) atTop (𝓝 0) := by
      have hu := hvel0.add hPerr
      rw [add_zero] at hu
      refine tendsto_const_nhds.squeeze hu (fun _ => norm_nonneg _) ?_
      intro k
      dsimp only
      have he : x k - z - Vz k = (x k - x (k - 1)) - U k • P k := by
        unfold Vz igahdMomentum U P B
        abel
      rw [he]
      exact norm_sub_le _ _
    refine ⟨Real.sqrt (2 * s * l), ?_⟩
    have hlow := hnorm.sub hprev0
    have hhigh := hnorm.add hprev0
    rw [sub_zero] at hlow
    rw [add_zero] at hhigh
    refine hlow.squeeze hhigh ?_ ?_
    · intro k
      have h := neg_le_of_abs_le (abs_norm_sub_norm_le (x k - z) (Vz k))
      linarith only [h]
    · intro k
      have h := le_of_abs_le (abs_norm_sub_norm_le (x k - z) (Vz k))
      linarith only [h]
  · intro z hz
    obtain ⟨φ, hφ, hsub⟩ := hz.exists_subseq_tendsto
    change IsMinOn f Set.univ z
    have hf0 : Tendsto F atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)
      apply hvalues.trans_tendsto
      simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using hinv.pow 2
    have hval := hf0.comp hφ.tendsto_atTop
    have htest := (weakConvergence_sequence_iff_forall_tendsto_inner_right
      (x ∘ φ) z).mp hsub (grad z)
    have hip : Tendsto (fun k => inner ℝ (grad z) (x (φ k) - z)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => inner ℝ z (grad z)) atTop
          (𝓝 (inner ℝ z (grad z))) := tendsto_const_nhds
      have hh := htest.sub hconst
      simp only [sub_self] at hh
      refine hh.congr (fun k => ?_)
      change inner ℝ (x (φ k)) (grad z) - inner ℝ z (grad z) =
        inner ℝ (grad z) (x (φ k) - z)
      rw [inner_sub_right, real_inner_comm (grad z) (x (φ k)), real_inner_comm (grad z) z]
    have hineq (k : ℕ) : f z - f xStar + inner ℝ (grad z) (x (φ k) - z) ≤ F (φ k) := by
      have hh := igahd_convex_support f grad hgrad_is_gradient hconvex z (x (φ k))
      unfold F
      linarith only [hh]
    have hconst : Tendsto (fun _ : ℕ => f z - f xStar) atTop
        (𝓝 (f z - f xStar)) := tendsto_const_nhds
    have hh := le_of_tendsto_of_tendsto' (hconst.add hip) hval hineq
    rw [add_zero] at hh
    intro w _
    exact (sub_nonpos.mp hh).trans (hmin (Set.mem_univ w))

end ComparativeSupport
