import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.ArgminExistence
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.thm_5
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_4
import TheoremLib.Attouch_Adly_Le_Threshold_dry_friction_2023.items.ext_def_5

open Filter
open scoped Topology
open scoped BigOperators

/-! Corollary 4.1 of Attouch--Adly--Le (2023), *Threshold dry friction*.

Convergence of the perturbed IPAHDD-C1 scheme:
- on the convex branch, weak convergence of `x` to a minimizer of `f`;
- on the nonconvex branch, under a power Kurdyka--Łojasiewicz inequality with
  exponent `p ∈ [1/2, 1)` and the no-dip condition `f̄ ≤ f (x k)`, strong
  convergence of `x` to a critical point of `f`.

The error sequence satisfies `Summable (fun k => ‖e k‖)` per the paper's
Corollary 4.1 (from which `Summable (fun k => ‖e k‖ ^ 2)` is derived).  The
statement adds the proximal-map hypothesis `hprox` needed to invoke Theorem
4.1 (`thm_5`), the boundedness hypothesis on the range of `x` in the
Kurdyka--Łojasiewicz branch, and the no-dip hypothesis.
-/

noncomputable section

/-- Power-form Kurdyka--Łojasiewicz inequality: around every critical point
`xbar` of `grad`, one has `p * (f x - f xbar) ^ (p - 1) * ‖grad x‖ ≥ 1`
on a neighbourhood `U` of `xbar` for all `x` with `f xbar < f x < f xbar + η`.

Corresponds to `θ(t) = t ^ p` in the general `HasKLProperty`. -/
def HasKLPropertyPower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (f : H → ℝ) (grad : H → H) (p : ℝ) : Prop :=
  Differentiable ℝ f ∧ (∀ x v, fderiv ℝ f x v = inner ℝ (grad x) v) ∧
    ∀ xbar : H, grad xbar = 0 → ∃ η : ℝ, 0 < η ∧ ∃ U : Set H,
      U ∈ nhds xbar ∧ ∀ x : H, x ∈ U → f xbar < f x → f x < f xbar + η →
        p * (f x - f xbar) ^ (p - 1) * ‖grad x‖ ≥ 1

/-- A finite partial sum of nonnegative terms is bounded by the total sum. -/
private lemma sum_le_tsum_of_nonneg {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (n : ℕ) : (∑ k ∈ Finset.range n, f k) ≤ ∑' k, f k := by
  have hmono : Monotone (fun N : ℕ => ∑ k ∈ Finset.range N, f k) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hab))
      (by intro i hi hnot; exact hf0 i)
  have ht : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k) atTop (nhds (∑' k, f k)) :=
    hf.hasSum.tendsto_sum_nat
  exact ge_of_tendsto ht (Filter.eventually_atTop.mpr ⟨n, fun m hm => hmono hm⟩)

/-- A shifted finite partial sum of nonnegative terms is bounded by the total sum. -/
private lemma sum_range_add_le_tsum {f : ℕ → ℝ} (hf : Summable f) (hf0 : ∀ k, 0 ≤ f k)
    (a n : ℕ) : (∑ j ∈ Finset.range n, f (a + j)) ≤ ∑' k, f k := by
  have hsplit := Finset.sum_range_add f a n
  have h1 : (∑ k ∈ Finset.range (a + n), f k) - (∑ k ∈ Finset.range a, f k) =
      (∑ j ∈ Finset.range n, f (a + j)) := by
    rw [hsplit]
    ring
  calc
    (∑ j ∈ Finset.range n, f (a + j)) = (∑ k ∈ Finset.range (a + n), f k) -
        (∑ k ∈ Finset.range a, f k) := h1.symm
    _ ≤ ∑ k ∈ Finset.range (a + n), f k :=
      sub_le_self _ (Finset.sum_nonneg (by intro k hk; exact hf0 k))
    _ ≤ ∑' k, f k := sum_le_tsum_of_nonneg hf hf0 (a + n)

/-- Intervals `[m, n)` of a summable nonnegative sequence have arbitrarily small
sums once `m` is large. -/
private lemma ht_Ico (δ : ℝ) (hδ : 0 < δ) {f : ℕ → ℝ} (hf : Summable f) :
    ∃ M, ∀ m n, M ≤ m → m ≤ n → (∑ k ∈ Finset.Ico m n, f k) < δ := by
  have hcauchy : CauchySeq (fun n : ℕ => ∑ k ∈ Finset.range n, f k) :=
    hf.hasSum.tendsto_sum_nat.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy δ hδ
  refine ⟨N, ?_⟩
  intro m n hmN hmn
  have hle : (∑ k ∈ Finset.Ico m n, f k) ≤
      |(∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range m, f k)| := by
    rw [Finset.sum_Ico_eq_sub (fun k => f k) hmn]
    exact le_abs_self _
  calc
    (∑ k ∈ Finset.Ico m n, f k) ≤
        |(∑ k ∈ Finset.range n, f k) - (∑ k ∈ Finset.range m, f k)| := hle
    _ = dist (∑ k ∈ Finset.range n, f k) (∑ k ∈ Finset.range m, f k) := by rw [Real.dist_eq]
    _ < δ := hN n (le_trans hmN hmn) m hmN

/-- From `Summable (fun k => ‖e k‖)` we get `Summable (fun k => ‖e k‖ ^ q)` for
`1 ≤ q`: eventually `‖e k‖ ≤ 1`, so `‖e k‖ ^ q ≤ ‖e k‖`. -/
private lemma norm_e_pow_summable {H : Type*} [NormedAddCommGroup H] (e : ℕ → H)
    (he : Summable (fun k => ‖e k‖)) {q : ℝ} (hq : 1 ≤ q) :
    Summable (fun k => ‖e k‖ ^ q) := by
  have hzero : Tendsto (fun k => ‖e k‖) atTop (nhds 0) := he.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hzero) 1 zero_lt_one)
  have hsum_shift : Summable (fun n => ‖e (n + N)‖ ^ q) := by
    refine Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (norm_nonneg _) q) (fun n => ?_)
      ((summable_nat_add_iff (f := fun k => ‖e k‖) N).mpr he)
    have hle1 : ‖e (n + N)‖ ≤ 1 := le_of_lt (by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN (n + N) (by omega : N ≤ n + N))
    exact Real.rpow_le_self_of_le_one (norm_nonneg _) hle1 hq
  exact (summable_nat_add_iff (f := fun k => ‖e k‖ ^ q) N).mp hsum_shift

/-- `x = max x 0 - max (-x) 0`. -/
private lemma eq_max_sub_max_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
    have hneg : -x ≤ 0 := by linarith
    rw [max_eq_right hneg]
    simp
  · have hx0 : x ≤ 0 := le_of_not_ge hx
    have hneg : 0 ≤ -x := by linarith
    rw [max_eq_right hx0, max_eq_left hneg]
    simp

/-- Drop inequality for the power map: for `0 < p < 1`,
`p * r ^ (p - 1) * (r - r') ≤ r ^ p - r' ^ p` when `0 ≤ r' ≤ r`. -/
private lemma rpow_drop_ineq (p r r' : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (hr' : 0 ≤ r') (hrr' : r' ≤ r) :
    p * r ^ (p - 1) * (r - r') ≤ r ^ p - r' ^ p := by
  by_cases hr'0 : r' = 0
  · have hpp1 : p - 1 ≤ 0 := by linarith [hp1]
    have hx : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    have hstep : r ^ (p - 1) * r = r ^ p := by
      have h1 : r ^ (p - 1) * r ^ (1 : ℝ) = r ^ p := by
        calc
          r ^ (p - 1) * r ^ (1 : ℝ) = r ^ ((p - 1) + 1) := by rw [← Real.rpow_add hr]
          _ = r ^ p := by congr 1; ring
      rwa [Real.rpow_one] at h1
    calc
      p * r ^ (p - 1) * (r - r') = p * r ^ (p - 1) * r := by simp [hr'0]
      _ = p * r ^ p := by rw [mul_assoc, hstep]
      _ ≤ r ^ p := by
        have hneg : (p - 1) * r ^ p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hpp1 hx
        nlinarith
      _ ≤ r ^ p - r' ^ p := by
        have hr'p : r' ^ p = 0 := by rw [hr'0]; exact Real.zero_rpow hp0.ne'
        nlinarith [hr'p]
  · have hr'pos : 0 < r' := lt_of_le_of_ne hr' (Ne.symm hr'0)
    by_cases hr'r : r' = r
    · simp [hr'r]
    · have hlt : r' < r := lt_of_le_of_ne hrr' (by intro h; exact hr'r h)
      have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.Icc r' r) :=
        (Real.continuous_rpow_const hp0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo r' r,
          HasDerivAt (fun u : ℝ => u ^ p) (p * t ^ (p - 1)) t := by
        intro t ht
        have htpos : 0 < t := lt_trans hr'pos (Set.mem_Ioo.mp ht).1
        exact (Real.hasStrictDerivAt_rpow_const_of_ne (ne_of_gt htpos) p).hasDerivAt
      obtain ⟨c, hcIoo, hc⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ p)
        (fun t : ℝ => p * t ^ (p - 1)) hlt hcont hderiv
      have hcle : c ≤ r := le_of_lt (Set.mem_Ioo.mp hcIoo).2
      have hcpos : 0 < c := lt_trans hr'pos (Set.mem_Ioo.mp hcIoo).1
      have h1p : 0 < 1 - p := by linarith
      have hdiv : 1 ≤ r / c := by
        rw [le_div_iff₀ hcpos]
        simpa using hcle
      have hpow1 : 1 ≤ (r / c) ^ (1 - p) := Real.one_le_rpow hdiv (le_of_lt h1p)
      have hc' : c ^ (1 - p) ≤ r ^ (1 - p) := by
        have hdivrpow : (r / c) ^ (1 - p) = r ^ (1 - p) / c ^ (1 - p) :=
          Real.div_rpow (le_of_lt hr) (le_of_lt hcpos) (1 - p)
        rw [hdivrpow] at hpow1
        exact (by simpa using (le_div_iff₀ (Real.rpow_pos_of_pos hcpos (1 - p))).mp hpow1)
      have hrneg : r ^ (p - 1) = (r ^ (1 - p))⁻¹ := by
        rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg (le_of_lt hr) (1 - p)]
      have hcneg : c ^ (p - 1) = (c ^ (1 - p))⁻¹ := by
        rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg (le_of_lt hcpos) (1 - p)]
      have hcm1 : r ^ (p - 1) ≤ c ^ (p - 1) := by
        rw [hrneg, hcneg]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hr (1 - p))
          (Real.rpow_pos_of_pos hcpos (1 - p))).mpr hc'
      have hmul : p * r ^ (p - 1) ≤ p * c ^ (p - 1) :=
        mul_le_mul_of_nonneg_left hcm1 (le_of_lt hp0)
      have hc'' : p * r ^ (p - 1) ≤ (r ^ p - r' ^ p) / (r - r') := hmul.trans_eq hc
      have hrmm : 0 < r - r' := sub_pos.mpr hlt
      calc
        p * r ^ (p - 1) * (r - r') ≤ ((r ^ p - r' ^ p) / (r - r')) * (r - r') :=
          mul_le_mul_of_nonneg_right hc'' (le_of_lt hrmm)
        _ = r ^ p - r' ^ p := by exact div_mul_cancel₀ _ (ne_of_gt hrmm)

/-- Squared norm of `a - t • b` expanded. -/
private lemma norm_sub_smul_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) (t : ℝ) : ‖a - t • b‖ ^ 2 = ‖a‖ ^ 2 - 2 * t * inner ℝ a b + t ^ 2 * ‖b‖ ^ 2 := by
  have hns := norm_sub_sq (𝕜 := ℝ) a (t • b)
  have h₁ : ‖t • b‖ ^ 2 = t ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, mul_pow]
    rw [Real.norm_eq_abs, sq_abs]
  have h₂ : inner ℝ a (t • b) = t * inner ℝ a b := by
    calc
      inner ℝ a (t • b) = inner ℝ (t • b) a := (real_inner_comm a (t • b)).symm
      _ = t * inner ℝ b a := inner_smul_left (x := b) (y := a) (r := t)
      _ = t * inner ℝ a b := by rw [real_inner_comm b a]
  rw [h₁, h₂] at hns
  simp at hns
  rw [hns]
  ring_nf

/-- Supporting-gradient inequality for a convex function with Lipschitz
gradient: `f x - f z ≤ ⟪grad x, x - z⟫`. -/
private lemma supporting_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} {L : ℝ} {grad : H → H}
    (hL : HasDifferentiableLipschitzGradient f L grad) (hconv : ConvexOn ℝ Set.univ f)
    {x z : H} : f x - f z ≤ inner ℝ (x - z) (grad x) := by
  let φ : ℝ → ℝ := fun t => f (AffineMap.lineMap x z t)
  have hφconv : ConvexOn ℝ Set.univ φ := by
    have h1 := ConvexOn.comp_affineMap (g := (AffineMap.lineMap x z : ℝ →ᵃ[ℝ] H)) hconv
    simpa [φ] using h1
  have hφdiff (t : ℝ) : HasDerivAt φ (fderiv ℝ f (AffineMap.lineMap x z t) (z - x)) t := by
    have hg : HasDerivAt (fun u : ℝ => AffineMap.lineMap x z u) (z - x) t :=
      AffineMap.hasDerivAt_lineMap
    have hf' : HasFDerivAt f (fderiv ℝ f (AffineMap.lineMap x z t)) (AffineMap.lineMap x z t) :=
      (hL.1 (AffineMap.lineMap x z t)).hasFDerivAt
    simpa [φ, Function.comp_def] using (hf'.comp_hasDerivAt (x := t) hg)
  have hd0 : HasDerivAt φ (inner ℝ (grad x) (z - x)) 0 := by
    have h1 := hφdiff 0
    convert h1 using 1
    have hline : AffineMap.lineMap x z (0 : ℝ) = x := by simp [AffineMap.lineMap_apply]
    rw [hline, hL.2.1]
  have hslope := hφconv.le_slope_of_hasDerivAt (x := 0) (y := 1)
    (f' := inner ℝ (grad x) (z - x)) (by simp) (by simp) (by norm_num) hd0
  have hslope' : inner ℝ (grad x) (z - x) ≤ f z - f x := by
    simpa [slope, φ, AffineMap.lineMap_apply] using hslope
  calc
    f x - f z = -(f z - f x) := by ring
    _ ≤ -inner ℝ (grad x) (z - x) := neg_le_neg hslope'
    _ = inner ℝ (grad x) (x - z) := by
      have h : inner ℝ (grad x) (x - z) = -(inner ℝ (grad x) (z - x)) := by
        rw [inner_sub_right, inner_sub_right]
        ring
      rw [h]
    _ = inner ℝ (x - z) (grad x) := by rw [real_inner_comm]

/-- A sequence with increments bounded above by a summable sequence of
nonnegative numbers converges (when its values are nonnegative). -/
private lemma tendsto_of_le_add_summable {u b : ℕ → ℝ} (hb0 : ∀ k, 0 ≤ b k) (K : ℕ)
    (hrec : ∀ k ≥ K, u (k + 1) ≤ u k + b k) (hb : Summable b) (hu0 : ∀ k, 0 ≤ u k) :
    ∃ l : ℝ, Tendsto u atTop (nhds l) := by
  let u' : ℕ → ℝ := fun j => u (K + j)
  let b' : ℕ → ℝ := fun j => b (K + j)
  let down : ℕ → ℝ := fun j => max (u' j - u' (j + 1)) 0
  have hb0' (j : ℕ) : 0 ≤ b' j := by dsimp [b']; exact hb0 (K + j)
  have hu0' (j : ℕ) : 0 ≤ u' j := by dsimp [u']; exact hu0 (K + j)
  have hdown0 (j : ℕ) : 0 ≤ down j := by dsimp [down]; positivity
  have hrec' (j : ℕ) : u' (j + 1) ≤ u' j + b' j := by
    have h1 := hrec (K + j) (Nat.le_add_right K j)
    simpa [u', b', Nat.add_assoc] using h1
  have hb' : Summable b' := by
    simpa [b', Nat.add_comm] using (summable_nat_add_iff K).mpr hb
  let S : ℝ := ∑' j, b' j
  have hS0 : 0 ≤ S := tsum_nonneg hb0'
  have hsplit (x : ℝ) : max x 0 = x + max (-x) 0 := by
    have h := eq_max_sub_max_neg x
    nlinarith [h]
  have hup (j : ℕ) : max (u' (j + 1) - u' j) 0 ≤ b' j := by
    have hx : u' (j + 1) - u' j ≤ b' j := by linarith [hrec' j]
    have hmax : max (u' (j + 1) - u' j) 0 ≤ max (b' j) 0 := max_le_max hx le_rfl
    simpa [max_eq_left (hb0' j)] using hmax
  have htel (N : ℕ) : (∑ j ∈ Finset.range N, (u' j - u' (j + 1))) = u' 0 - u' N := by
    calc
      (∑ j ∈ Finset.range N, (u' j - u' (j + 1))) = -∑ j ∈ Finset.range N, (u' (j + 1) - u' j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      _ = -(u' N - u' 0) := by rw [Finset.sum_range_sub (fun j => u' j) N]
      _ = u' 0 - u' N := by ring
  have htel_le (N : ℕ) : (∑ j ∈ Finset.range N, (u' j - u' (j + 1))) ≤ u' 0 := by
    rw [htel N]
    exact sub_le_self _ (hu0' N)
  have hdown_sum : Summable down := by
    refine summable_of_sum_range_le (c := u' 0 + S) hdown0 ?_
    intro N
    calc
      (∑ j ∈ Finset.range N, down j)
          = (∑ j ∈ Finset.range N, ((u' j - u' (j + 1)) + max (u' (j + 1) - u' j) 0)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        dsimp [down]
        rw [hsplit (u' j - u' (j + 1))]
        simp [neg_sub]
      _ = (∑ j ∈ Finset.range N, (u' j - u' (j + 1))) +
          (∑ j ∈ Finset.range N, max (u' (j + 1) - u' j) 0) := by
        rw [Finset.sum_add_distrib]
      _ ≤ u' 0 + ∑ j ∈ Finset.range N, b' j :=
        add_le_add (htel_le N) (Finset.sum_le_sum (by intro j hj; exact hup j))
      _ ≤ u' 0 + S := by nlinarith [sum_le_tsum_of_nonneg hb' hb0' N]
  have habs (x : ℝ) : |x| ≤ max x 0 + max (-x) 0 := by
    by_cases h : 0 ≤ x
    · have hx : |x| = x := abs_of_nonneg h
      simp [hx]
    · have hx : |x| = -x := abs_of_neg (lt_of_not_ge h)
      simp [hx]
  have hbounded (m n : ℕ) (hmn : m ≤ n) :
      |u' n - u' m| ≤ (∑ j ∈ Finset.Ico m n, b' j) + (∑ j ∈ Finset.Ico m n, down j) := by
    have htel2 : u' n - u' m = ∑ j ∈ Finset.Ico m n, (u' (j + 1) - u' j) := by
      rw [← Finset.sum_Ico_sub (fun j => u' j) hmn]
    calc
      |u' n - u' m| = |∑ j ∈ Finset.Ico m n, (u' (j + 1) - u' j)| := by rw [htel2]
      _ ≤ ∑ j ∈ Finset.Ico m n, |u' (j + 1) - u' j| := by
        rw [← Real.norm_eq_abs]
        exact norm_sum_le (s := Finset.Ico m n) (f := fun j => u' (j + 1) - u' j)
      _ ≤ (∑ j ∈ Finset.Ico m n, b' j) + (∑ j ∈ Finset.Ico m n, down j) := by
        have hpt (j : ℕ) : |u' (j + 1) - u' j| ≤ b' j + down j := by
          calc
            |u' (j + 1) - u' j| ≤ max (u' (j + 1) - u' j) 0 + max (u' j - u' (j + 1)) 0 := by
              simpa [neg_sub] using habs (u' (j + 1) - u' j)
            _ ≤ b' j + down j := add_le_add (hup j) le_rfl
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (by intro j hj; exact hpt j)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, Tendsto u' atTop (nhds l) := by
    have hcauchy : CauchySeq u' := by
      refine Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      have hε2 : 0 < ε / 2 := by positivity
      obtain ⟨M₁, hM₁⟩ := ht_Ico (δ := ε / 2) hε2 hb'
      obtain ⟨M₂, hM₂⟩ := ht_Ico (δ := ε / 2) hε2 hdown_sum
      refine ⟨max M₁ M₂, ?_⟩
      intro n hn m hm
      by_cases hnm : n ≤ m
      · have h1 := hbounded n m hnm
        have h2 : (∑ j ∈ Finset.Ico n m, b' j) < ε / 2 :=
          hM₁ n m (le_trans (le_max_left M₁ M₂) hn) hnm
        have h3 : (∑ j ∈ Finset.Ico n m, down j) < ε / 2 :=
          hM₂ n m (le_trans (le_max_right M₁ M₂) hn) hnm
        have hmain : |u' m - u' n| < ε := by nlinarith [h1, h2, h3]
        simpa [Real.dist_eq, abs_sub_comm] using hmain
      · have hmn' : m ≤ n := le_of_lt (lt_of_not_ge hnm)
        have h1 := hbounded m n hmn'
        have h2 : (∑ j ∈ Finset.Ico m n, b' j) < ε / 2 :=
          hM₁ m n (le_trans (le_max_left M₁ M₂) hm) hmn'
        have h3 : (∑ j ∈ Finset.Ico m n, down j) < ε / 2 :=
          hM₂ m n (le_trans (le_max_right M₁ M₂) hm) hmn'
        have hmain : |u' n - u' m| < ε := by nlinarith [h1, h2, h3]
        simpa [Real.dist_eq] using hmain
    exact cauchySeq_tendsto_of_complete hcauchy
  have hcauchy_u : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq ε hε
    refine ⟨M + K, ?_⟩
    intro n hn m hm
    have hn' : n = K + (n - K) := by omega
    have hm' : m = K + (m - K) := by omega
    have hnd : n - K ≥ M := by omega
    have hmd : m - K ≥ M := by omega
    have hd : dist (u (K + (n - K))) (u (K + (m - K))) < ε := hM (n - K) hnd (m - K) hmd
    rw [← hn', ← hm'] at hd
    exact hd
  have hul : Tendsto u atTop (nhds l) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hcauchy_u (ε / 2) hε2
    obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hl) (ε / 2) hε2)
    rw [Filter.eventually_atTop]
    refine ⟨max (M + K) (K + j₀), ?_⟩
    intro n hn
    let j : ℕ := n - K
    have hnj : n = K + j := by omega
    have huj : dist (u (K + j)) l < ε / 2 := hj₀ j (by omega)
    have hun : dist (u n) (u (K + j)) < ε / 2 := by
      simpa [hnj] using hM n (by omega) (K + j) (by omega)
    have htri : dist (u n) l ≤ dist (u n) (u (K + j)) + dist (u (K + j)) l :=
      dist_triangle (u n) (u (K + j)) l
    nlinarith [huj, hun, htri]
  exact ⟨l, hul⟩

/-- Bounded-iteration product bound:
`u n ≤ (∏_{j < n} (1 + a j)) * (u 0 + ∑_{j < n} c j)` for the recurrence
`u (j + 1) ≤ (1 + a j) * u j + c j` with nonnegative `a`, `c`. -/
private lemma prod_bound_le {u a c : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (hc0 : ∀ j, 0 ≤ c j)
    (hrec : ∀ j, u (j + 1) ≤ (1 + a j) * u j + c j) (n : ℕ) :
    u n ≤ (∏ j ∈ Finset.range n, (1 + a j)) * (u 0 + ∑ j ∈ Finset.range n, c j) := by
  induction' n with n ih
  · simp
  · have hPi1 : 1 ≤ ∏ j ∈ Finset.range n, (1 + a j) := by
      exact Finset.one_le_prod (by intro j hj; nlinarith [ha0 j])
    have hX1 : 1 ≤ (1 + a n) * ∏ j ∈ Finset.range n, (1 + a j) := by
      nlinarith [ha0 n, hPi1]
    have hcn : c n ≤ (1 + a n) * (∏ j ∈ Finset.range n, (1 + a j)) * c n := by
      nlinarith [hc0 n, hX1]
    have hstep : (1 + a n) * u n + c n ≤
        (1 + a n) * (∏ j ∈ Finset.range n, (1 + a j)) * (u 0 + ∑ j ∈ Finset.range n, c j + c n) := by
      nlinarith [ih, hcn]
    calc
      u (n + 1) ≤ (1 + a n) * u n + c n := hrec n
      _ ≤ (1 + a n) * (∏ j ∈ Finset.range n, (1 + a j)) * (u 0 + ∑ j ∈ Finset.range n, c j + c n) := hstep
      _ = (∏ j ∈ Finset.range (n + 1), (1 + a j)) * (u 0 + ∑ j ∈ Finset.range (n + 1), c j) := by
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        ring

/-- `∏_{j < n} (1 + a j) ≤ exp (∑_{j < n} a j)` for nonnegative `a`. -/
private lemma prod_le_exp {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + a j)) ≤ Real.exp (∑ j ∈ Finset.range n, a j) := by
  have hstep (j : ℕ) : 1 + a j ≤ Real.exp (a j) := by
    nlinarith [Real.add_one_le_exp (a j)]
  calc
    (∏ j ∈ Finset.range n, (1 + a j)) ≤ ∏ j ∈ Finset.range n, Real.exp (a j) := by
      exact Finset.prod_le_prod (by intro j hj; nlinarith [ha0 j]) (by intro j hj; exact hstep j)
    _ = Real.exp (∑ j ∈ Finset.range n, a j) := by rw [Real.exp_sum]

set_option maxHeartbeats 4000000

private theorem perturbed_tail_descent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → ℝ) (grad : H → H) (L : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (u v : H) :
    f v ≤ f u + inner ℝ (grad u) (v - u) + (L / 2) * ‖v - u‖ ^ 2 := by
  rcases hL with ⟨hDiff, hderiv, hLip⟩
  let line : ℝ → H := fun t => AffineMap.lineMap u v t
  let rem : ℝ → ℝ := fun t =>
    f (line t) - f u - t * inner ℝ (grad u) (v - u) -
      (L / 2) * t ^ 2 * ‖v - u‖ ^ 2
  have hrem0 : rem 0 = 0 := by simp [rem, line]
  have hline_f (t0 : ℝ) : HasDerivAt (fun t : ℝ => f (line t))
      (inner ℝ (grad (line t0)) (v - u)) t0 := by
    have hline : HasDerivAt line (v - u) t0 := by
      simpa [line] using AffineMap.hasDerivAt_lineMap (a := u) (b := v) (x := t0)
    have hgrad : HasFDerivAt f (innerSL ℝ (grad (line t0))) (line t0) := by
      convert (hDiff (line t0)).hasFDerivAt using 1
      ext w
      simpa [innerSL_apply_apply] using (hderiv (line t0) w).symm
    simpa using hgrad.comp_hasDerivAt t0 hline
  have hrem_deriv (t : ℝ) : HasDerivAt rem
      (inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2) t := by
    have h2 : HasDerivAt (fun _ : ℝ => f u) 0 t := hasDerivAt_const t (f u)
    have h3 : HasDerivAt (fun w : ℝ => w * inner ℝ (grad u) (v - u))
        (inner ℝ (grad u) (v - u)) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (grad u) (v - u))
    have h4 : HasDerivAt (fun w : ℝ => (L / 2) * w ^ 2 * ‖v - u‖ ^ 2)
        (L * t * ‖v - u‖ ^ 2) t := by
      have hw : HasDerivAt (fun w : ℝ => w ^ 2) (2 * t) t := by
        simpa [Nat.cast_ofNat] using hasDerivAt_pow 2 t
      convert (hw.const_mul (L / 2)).mul_const (‖v - u‖ ^ 2) using 1 ; ring
    simpa [rem, sub_sub, inner_sub_left] using (((hline_f t).sub h2).sub h3).sub h4
  have hrem_diff (t : ℝ) : DifferentiableAt ℝ rem t := (hrem_deriv t).differentiableAt
  have hrem_cont : Continuous rem := continuous_iff_continuousAt.mpr fun t =>
    (hrem_diff t).continuousAt
  have hrem_deriv_nonpos {t : ℝ} (ht : 0 < t) :
      inner ℝ (grad (line t) - grad u) (v - u) - L * t * ‖v - u‖ ^ 2 ≤ 0 := by
    have hcauchy := real_inner_le_norm (grad (line t) - grad u) (v - u)
    have hlip : ‖grad (line t) - grad u‖ ≤ L * ‖line t - u‖ := by
      simpa [dist_eq_norm] using hLip (line t) u
    have hnorm_line : ‖line t - u‖ = t * ‖v - u‖ := by
      have hdist : dist u (AffineMap.lineMap u v t) = ‖t‖ * dist u v :=
        dist_left_lineMap u v t
      simpa [line, dist_eq_norm, norm_sub_rev, abs_of_pos ht, mul_comm] using hdist
    have hinner_bound : inner ℝ (grad (line t) - grad u) (v - u) ≤
        L * t * ‖v - u‖ ^ 2 := by
      calc
        inner ℝ (grad (line t) - grad u) (v - u) ≤
            ‖grad (line t) - grad u‖ * ‖v - u‖ := hcauchy
        _ ≤ (L * ‖line t - u‖) * ‖v - u‖ := by
          nlinarith [hlip, norm_nonneg (v - u)]
        _ = L * t * ‖v - u‖ ^ 2 := by rw [hnorm_line]; ring
    linarith
  obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope rem (by norm_num : (0 : ℝ) < 1)
    hrem_cont.continuousOn (fun t _ => (hrem_diff t).differentiableWithinAt)
  have hderiv_c : deriv rem c =
      inner ℝ (grad (line c) - grad u) (v - u) - L * c * ‖v - u‖ ^ 2 :=
    (hrem_deriv c).deriv
  have hderiv_c_nonpos : deriv rem c ≤ 0 := by
    rw [hderiv_c]
    exact hrem_deriv_nonpos hc.1
  rw [show (1 : ℝ) - 0 = 1 by norm_num, div_one, hrem0, sub_zero] at hc_eq
  have hrem1_nonpos : rem 1 ≤ 0 := by linarith
  simp [rem, line] at hrem1_nonpos
  linarith


/-- Corollary 4.1 of Attouch--Adly--Le (2023): convergence of the perturbed
IPAHDD-C1 scheme.

- Convex branch: when `f` is convex and attains its minimum, `x` converges
  weakly to a minimizer of `f`.
- Kurdyka--Łojasiewicz branch: when `H` is finite-dimensional, `x` is
  bounded, the values `f (x k)` have a limit `f̄` with no dips
  (`f̄ ≤ f (x k)` for every `k`), and `f` satisfies the power KL inequality
  with exponent `p ∈ [1/2, 1)`, then `x` converges strongly to a critical
  point of `grad`.
-/

theorem ext_cor_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (e x y : ℕ → H) (f φ : H → ℝ) (grad prox : H → H) (L r h γ β : ℝ)
    (hL : HasDifferentiableLipschitzGradient f L grad) (hdf : DryFriction r φ) (hr : 0 < r)
    (hbdd : BddBelow (Set.range f))
    (hparams : 0 < h ∧ 0 < γ ∧ 0 < β ∧ h * L < 2 * γ / (γ * β + 1))
    (hprox : ∀ u ξ : H,
      (h / (1 + γ * h)) * φ (prox u) + ‖u - prox u‖ ^ 2 / 2 ≤
        (h / (1 + γ * h)) * φ ξ + ‖u - ξ‖ ^ 2 / 2)
    (he : Summable (fun k => ‖e k‖))
    (hgen : (k : ℕ) → 1 ≤ k →
      y k = h⁻¹ • (x k - x (k - 1)) + β • (grad (x (k - 1)) + e (k - 1)) ∧
      x (k + 1) = x k - (β * h) • (grad (x k) + e k) + h • prox
        ((1 + γ * h)⁻¹ • y k + (((γ * β - 1) * h) / (1 + γ * h)) • (grad (x k) + e k))) :
    (ConvexOn ℝ Set.univ f → (∃ xmin : H, ∀ z : H, f xmin ≤ f z) →
      ∃ xmin : H, (∀ z : H, f xmin ≤ f z) ∧
        Filter.Tendsto (fun k => toWeakSpace ℝ H (x k)) Filter.atTop
          (nhds (toWeakSpace ℝ H xmin))) ∧
    (∀ [FiniteDimensional ℝ H], Bornology.IsBounded (Set.range x) →
      (∃ fbar : ℝ, Filter.Tendsto (fun k => f (x k)) Filter.atTop (nhds fbar) ∧
        ∀ k : ℕ, fbar ≤ f (x k)) →
      (∃ p : ℝ, 1 / 2 ≤ p ∧ p < 1 ∧ HasKLPropertyPower f grad p) →
      ∃ xLim : H, Filter.Tendsto x Filter.atTop (nhds xLim) ∧ IsCriticalPoint grad xLim) := by
  have hparams' := hparams
  rcases hparams with ⟨hpos, hγ, hβ, hstrict⟩
  have hweight : 0 < γ * β + 1 := by positivity
  have hdelta : 0 < γ / h - (γ * β + 1) * (L / 2) := by
    have hh0 : h ≠ 0 := ne_of_gt hpos
    have hscaled : h * L * (γ * β + 1) < 2 * γ := by
      calc
        h * L * (γ * β + 1) < (2 * γ / (γ * β + 1)) * (γ * β + 1) := by gcongr
        _ = 2 * γ := by field_simp [hweight.ne']
    field_simp [hh0]
    nlinarith
  let A : ℝ := (γ / h - (γ * β + 1) * (L / 2)) / 2
  let B : ℝ := β * h / 2
  let c : ℝ := (γ * β) ^ 2 / (2 * (γ / h - (γ * β + 1) * (L / 2))) + β * h / 2
  have hApos : 0 < A := by dsimp [A]; positivity
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hcpos : 0 < c := by
    dsimp [c]
    positivity
  have hAmul' : 0 < 4 * c / A := by positivity
  have hleCA : c / A ≤ 4 * c / A := by
    have hcApos : 0 < c / A := by
      have h1 : c / A = (4 * c / A) * (1 / 4) := by ring_nf
      rw [h1]
      exact mul_pos hAmul' (by norm_num)
    simpa [mul_div_assoc] using
      (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) (le_of_lt hcApos))
  let T : ℝ := Real.sqrt (4 * c / A)
  have hTpos : 0 < T := by
    dsimp [T]
    exact Real.sqrt_pos.mpr hAmul'
  let c₁ : ℝ := 1 / (h * β) + 1 / T
  let c₂ : ℝ := 4 * (γ * β + 1) / A
  let c₃ : ℝ := c₁ * c₂
  have hc₁pos : 0 < c₁ := by
    dsimp [c₁]
    positivity
  have hc₂pos : 0 < c₂ := by
    dsimp [c₂]
    positivity
  have hc₃pos : 0 < c₃ := by dsimp [c₃]; positivity
  have hβh : 0 < h * β := by positivity
  have he2 : Summable (fun k => ‖e k‖ ^ 2) := by
    simpa [Real.rpow_natCast] using (norm_e_pow_summable e he (by norm_num : 1 ≤ (2 : ℝ)))
  obtain ⟨⟨k0, hk0eq⟩, hgrad_tail, hd_tail, _, _⟩ :=
    thm_5 x y e f grad prox φ L r h γ β hL hdf hr hbdd hparams' hprox he2 hgen
  have hgrad_sum : Summable (fun k => ‖grad (x k)‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hgrad_tail
  have hd_sum : Summable (fun k => ‖x (k + 1) - x k‖ ^ 2) :=
    (summable_nat_add_iff 1).mp hd_tail
  have hdeq (k : ℕ) (hk : k0 ≤ k) : x (k + 1) - x k = -(h * β) • (grad (x k) + e k) := by
    have h1 := hk0eq k hk
    calc
      x (k + 1) - x k = h • (h⁻¹ • (x (k + 1) - x k)) := by
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
      _ = h • (-β • (grad (x k) + e k)) := by
        congr 1
        rw [smul_add, add_comm, ← h1, neg_smul]
        abel
      _ = -(h * β) • (grad (x k) + e k) := by
        rw [neg_smul, smul_neg, smul_smul, ← neg_smul]
  let K₁ : ℕ := k0 + 1
  have hstep (k : ℕ) (hk : K₁ ≤ k) :
      A * ‖x (k + 1) - x k‖ ^ 2 + B * ‖grad (x k)‖ ^ 2 ≤
        (γ * β + 1) * (f (x k) - f (x (k + 1))) + c * ‖e k‖ ^ 2 := by
    let d := x (k + 1) - x k
    let g := grad (x k)
    let δ := γ / h - (γ * β + 1) * (L / 2)
    have hd : d = -(h * β) • (g + e k) := hdeq k (by omega)
    have hg : inner ℝ g d = -(h * β) * (‖g‖ ^ 2 + inner ℝ g (e k)) := by
      rw [hd, real_inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq]
    have hsum : inner ℝ (g + e k) d = -(h * β) * ‖g + e k‖ ^ 2 := by
      rw [hd, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖d‖ ^ 2 = (h * β) ^ 2 * ‖g + e k‖ ^ 2 := by
      rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    have hδ : 0 < δ := hdelta
    have heq : (γ * β + 1) * inner ℝ g d =
        -(β * h) * ‖g‖ ^ 2 - (γ / h) * ‖d‖ ^ 2 -
          (β * h) * inner ℝ g (e k) - γ * β * inner ℝ (e k) d := by
      have hsplit : inner ℝ g d = inner ℝ (g + e k) d - inner ℝ (e k) d := by
        rw [inner_add_left, add_sub_cancel_right]
      have hcoef : (γ / h) * (h * β) ^ 2 = γ * β * (h * β) := by
        field_simp [hpos.ne']
        <;> ring
      calc
        (γ * β + 1) * inner ℝ g d =
            inner ℝ g d + γ * β * (inner ℝ (g + e k) d - inner ℝ (e k) d) := by
          rw [← hsplit]
          ring
        _ = _ := by rw [hg, hsum, hnorm, ← mul_assoc (γ / h), hcoef]; ring
    have hdes := perturbed_tail_descent f grad L hL (x k) (x (k + 1))
    change f (x (k + 1)) ≤ f (x k) + inner ℝ g d + (L / 2) * ‖d‖ ^ 2 at hdes
    have hweighted := mul_le_mul_of_nonneg_left hdes hweight.le
    rw [mul_add, mul_add, heq] at hweighted
    have hgd := mul_le_mul_of_nonneg_left (real_inner_le_norm (-g) (e k)) hβh.le
    rw [inner_neg_left, norm_neg] at hgd
    have hed := mul_le_mul_of_nonneg_left (real_inner_le_norm (-(e k)) d)
      (mul_pos hγ hβ).le
    rw [inner_neg_left, norm_neg] at hed
    have hgyoung : (h * β) * (‖g‖ * ‖e k‖) ≤
        β * h / 2 * ‖g‖ ^ 2 + β * h / 2 * ‖e k‖ ^ 2 := by
      nlinarith [mul_nonneg hβh.le (sq_nonneg (‖g‖ - ‖e k‖))]
    have hdyoung : γ * β * (‖e k‖ * ‖d‖) ≤
        δ / 2 * ‖d‖ ^ 2 + (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 := by
      rw [show δ / 2 * ‖d‖ ^ 2 + (γ * β) ^ 2 / (2 * δ) * ‖e k‖ ^ 2 =
          (δ ^ 2 * ‖d‖ ^ 2 + (γ * β) ^ 2 * ‖e k‖ ^ 2) / (2 * δ) by
        field_simp [hδ.ne']]
      apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).mpr
      nlinarith [sq_nonneg (δ * ‖d‖ - γ * β * ‖e k‖)]
    change (δ / 2) * ‖d‖ ^ 2 + (β * h / 2) * ‖g‖ ^ 2 ≤
      (γ * β + 1) * (f (x k) - f (x (k + 1))) +
        ((γ * β) ^ 2 / (2 * δ) + β * h / 2) * ‖e k‖ ^ 2
    have hδterm : δ * ‖d‖ ^ 2 =
        (γ / h) * ‖d‖ ^ 2 - (γ * β + 1) * ((L / 2) * ‖d‖ ^ 2) := by
      dsimp [δ]
      ring
    linarith only [hweighted, hδterm, hgd, hed, hgyoung, hdyoung]
  constructor
  · -- convex branch
    intro hconv harg
    rcases harg with ⟨z₀, hz₀min⟩
    let C : Set H := {z : H | ∀ w : H, f z ≤ f w}
    have hz₀C : z₀ ∈ C := hz₀min
    have hC : C.Nonempty := ⟨z₀, hz₀min⟩
    have hsup (z : H) (hz : z ∈ C) (k : ℕ) :
        f (x k) - f z ≤ inner ℝ (x k - z) (grad (x k)) := by
      exact supporting_gradient (x := x k) (z := z) hL hconv
    have hsmul (k : ℕ) (hk : k0 ≤ k) (z : H) :
        ‖x (k + 1) - z‖ ^ 2 = ‖x k - z‖ ^ 2 -
            2 * (h * β) * inner ℝ (x k - z) (grad (x k) + e k) +
            (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 := by
      have hx' : x (k + 1) - z = (x k - z) - (h * β) • (grad (x k) + e k) := by
        have hd := hdeq k hk
        calc
          x (k + 1) - z = (x k - z) + (x (k + 1) - x k) := by abel
          _ = (x k - z) + (-(h * β) • (grad (x k) + e k)) := by rw [hd]
          _ = (x k - z) - (h * β) • (grad (x k) + e k) := by
            rw [neg_smul]
            abel
      have hns := norm_sub_smul_sq (x k - z) (grad (x k) + e k) (h * β)
      rw [hx']
      rw [hns]
    have hd2 (k : ℕ) (hk : k0 ≤ k) :
        (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 = ‖x (k + 1) - x k‖ ^ 2 := by
      have hd := hdeq k hk
      calc
        (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 = ‖(h * β) • (grad (x k) + e k)‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs]
          ring_nf
          rw [sq_abs]
          ring
        _ = ‖x (k + 1) - x k‖ ^ 2 := by
          have hdn : ‖(h * β) • (grad (x k) + e k)‖ = ‖x (k + 1) - x k‖ := by
            rw [hd]
            rw [neg_smul, norm_neg]
          rw [hdn.symm]
    have hu_step (z : H) (hz : z ∈ C) (k : ℕ) (hk : k0 ≤ k) :
        ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
          2 * h * β * ‖e k‖ * ‖x k - z‖ - 2 * h * β * (f (x k) - f z) := by
      have hinner (k : ℕ) (hk : k0 ≤ k) :
          f (x k) - f z - ‖x k - z‖ * ‖e k‖ ≤
            inner ℝ (x k - z) (grad (x k) + e k) := by
        have hinner2 : inner ℝ (x k - z) (grad (x k) + e k) =
            inner ℝ (x k - z) (grad (x k)) + inner ℝ (x k - z) (e k) := by
          rw [inner_add_right]
        have he_inner : -(‖x k - z‖ * ‖e k‖) ≤ inner ℝ (x k - z) (e k) := by
          have habs := abs_real_inner_le_norm (x k - z) (e k)
          have h1 : -|inner ℝ (x k - z) (e k)| ≤ inner ℝ (x k - z) (e k) :=
            neg_abs_le (inner ℝ (x k - z) (e k))
          have h2 : -(‖x k - z‖ * ‖e k‖) ≤ -|inner ℝ (x k - z) (e k)| := neg_le_neg habs
          exact le_trans h2 h1
        have h1 : f (x k) - f z - ‖x k - z‖ * ‖e k‖ ≤
            inner ℝ (x k - z) (grad (x k)) + inner ℝ (x k - z) (e k) := by
          nlinarith [hsup z hz k, he_inner]
        rwa [← hinner2] at h1
      have hmain : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 -
          2 * (h * β) * (f (x k) - f z - ‖x k - z‖ * ‖e k‖) +
          (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 := by
        have hns := hsmul k hk z
        have hle : -2 * (h * β) * inner ℝ (x k - z) (grad (x k) + e k) ≤
            -2 * (h * β) * (f (x k) - f z - ‖x k - z‖ * ‖e k‖) := by
          have hneg : -2 * (h * β) ≤ 0 := by nlinarith [hβh]
          exact mul_le_mul_of_nonpos_left (hinner k hk) hneg
        calc
          ‖x (k + 1) - z‖ ^ 2 = ‖x k - z‖ ^ 2 -
              2 * (h * β) * inner ℝ (x k - z) (grad (x k) + e k) +
              (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 := hns
          _ ≤ ‖x k - z‖ ^ 2 -
              2 * (h * β) * (f (x k) - f z - ‖x k - z‖ * ‖e k‖) +
              (h * β) ^ 2 * ‖grad (x k) + e k‖ ^ 2 := by nlinarith [hle]
      have hmain' : ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 -
          2 * (h * β) * (f (x k) - f z - ‖x k - z‖ * ‖e k‖) +
          ‖x (k + 1) - x k‖ ^ 2 := by
        rw [← hd2 k hk]
        exact hmain
      calc
        ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 -
            2 * (h * β) * (f (x k) - f z - ‖x k - z‖ * ‖e k‖) +
            ‖x (k + 1) - x k‖ ^ 2 := hmain'
        _ = ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
            2 * h * β * ‖e k‖ * ‖x k - z‖ - 2 * h * β * (f (x k) - f z) := by
          ring
    have hu_prod (z : H) (hz : z ∈ C) (k : ℕ) (hk : k0 ≤ k) :
        ‖x (k + 1) - z‖ ^ 2 ≤ (1 + h * β * ‖e k‖) * ‖x k - z‖ ^ 2 +
          ‖x (k + 1) - x k‖ ^ 2 + h * β * ‖e k‖ := by
      have h1 := hu_step z hz k hk
      have hsub : -2 * h * β * (f (x k) - f z) ≤ 0 := by
        have hf : 0 ≤ f (x k) - f z := sub_nonneg.mpr (hz (x k))
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hβh] : -2 * h * β ≤ 0) hf
      have h2ab : 2 * h * β * ‖e k‖ * ‖x k - z‖ ≤
          h * β * ‖e k‖ * ‖x k - z‖ ^ 2 + h * β * ‖e k‖ := by
        have hxy : 2 * ‖x k - z‖ ≤ ‖x k - z‖ ^ 2 + 1 := by
          nlinarith [sq_nonneg (‖x k - z‖ - 1)]
        have hcoef : 0 ≤ h * β * ‖e k‖ := by positivity
        calc
          2 * h * β * ‖e k‖ * ‖x k - z‖ = (h * β * ‖e k‖) * (2 * ‖x k - z‖) := by ring
          _ ≤ (h * β * ‖e k‖) * (‖x k - z‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hxy hcoef
          _ = h * β * ‖e k‖ * ‖x k - z‖ ^ 2 + h * β * ‖e k‖ := by ring
      calc
        ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
            2 * h * β * ‖e k‖ * ‖x k - z‖ - 2 * h * β * (f (x k) - f z) := h1
        _ ≤ ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 + 2 * h * β * ‖e k‖ * ‖x k - z‖ := by
          linarith
        _ ≤ ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
            (h * β * ‖e k‖ * ‖x k - z‖ ^ 2 + h * β * ‖e k‖) := by
          linarith [h2ab]
        _ = (1 + h * β * ‖e k‖) * ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 + h * β * ‖e k‖ := by
          ring
    let Se : ℝ := ∑' k, ‖e k‖
    let Sd : ℝ := ∑' k, ‖x (k + 1) - x k‖ ^ 2
    have hSe0 : 0 ≤ Se := tsum_nonneg (fun k => norm_nonneg _)
    have hSd0 : 0 ≤ Sd := tsum_nonneg (fun k => sq_nonneg _)
    have hsum_e_shift (n : ℕ) : (∑ j ∈ Finset.range n, ‖e (k0 + j)‖) ≤ Se := by
      simpa [Se] using sum_range_add_le_tsum he (fun k => norm_nonneg _) k0 n
    have hsum_d_shift (n : ℕ) : (∑ j ∈ Finset.range n, ‖x (k0 + j + 1) - x (k0 + j)‖ ^ 2) ≤ Sd := by
      simpa [Sd] using sum_range_add_le_tsum hd_sum (fun k => sq_nonneg _) k0 n
    have hprod' (z : H) (hz : z ∈ C) (n : ℕ) :
        ‖x (k0 + n) - z‖ ^ 2 ≤
          Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se) := by
      let a' : ℕ → ℝ := fun j => h * β * ‖e (k0 + j)‖
      let c' : ℕ → ℝ := fun j => ‖x (k0 + j + 1) - x (k0 + j)‖ ^ 2 + h * β * ‖e (k0 + j)‖
      let u' : ℕ → ℝ := fun j => ‖x (k0 + j) - z‖ ^ 2
      have ha0 (j : ℕ) : 0 ≤ a' j := by dsimp [a']; positivity
      have hc0 (j : ℕ) : 0 ≤ c' j := by dsimp [c']; positivity
      have hrec (j : ℕ) : u' (j + 1) ≤ (1 + a' j) * u' j + c' j := by
        have h1 := hu_prod z hz (k0 + j) (Nat.le_add_right k0 j)
        dsimp [u', a', c'] at h1 ⊢
        rw [Nat.add_assoc] at h1 ⊢
        rw [add_assoc] at h1
        exact h1
      have hb := prod_bound_le ha0 hc0 hrec n
      have hPi : (∏ j ∈ Finset.range n, (1 + a' j)) ≤ Real.exp (h * β * Se) := by
        calc
          (∏ j ∈ Finset.range n, (1 + a' j)) ≤ Real.exp (∑ j ∈ Finset.range n, a' j) :=
            prod_le_exp ha0 n
          _ ≤ Real.exp (h * β * Se) := by
            have hsum : (∑ j ∈ Finset.range n, a' j) ≤ h * β * Se := by
              calc
                (∑ j ∈ Finset.range n, a' j) = h * β * (∑ j ∈ Finset.range n, ‖e (k0 + j)‖) := by
                  simp [a', Finset.mul_sum]
                _ ≤ h * β * Se := by
                  exact mul_le_mul_of_nonneg_left (hsum_e_shift n) (by positivity : 0 ≤ h * β)
            exact Real.exp_le_exp.mpr hsum
      have hsumc : (∑ j ∈ Finset.range n, c' j) ≤ Sd + h * β * Se := by
        calc
          (∑ j ∈ Finset.range n, c' j) =
              (∑ j ∈ Finset.range n, ‖x (k0 + j + 1) - x (k0 + j)‖ ^ 2) +
                (∑ j ∈ Finset.range n, h * β * ‖e (k0 + j)‖) := by
            simp [c', Finset.sum_add_distrib]
          _ ≤ Sd + h * β * Se := by
            have h1 : (∑ j ∈ Finset.range n, ‖x (k0 + j + 1) - x (k0 + j)‖ ^ 2) ≤ Sd :=
              hsum_d_shift n
            have h2 : (∑ j ∈ Finset.range n, h * β * ‖e (k0 + j)‖) ≤ h * β * Se := by
              calc
                (∑ j ∈ Finset.range n, h * β * ‖e (k0 + j)‖) =
                    h * β * (∑ j ∈ Finset.range n, ‖e (k0 + j)‖) := by
                  simp [Finset.mul_sum]
                _ ≤ h * β * Se := by
                  exact mul_le_mul_of_nonneg_left (hsum_e_shift n) (by positivity : 0 ≤ h * β)
            exact add_le_add h1 h2
      have hc0' : 0 ≤ ‖x k0 - z‖ ^ 2 + ∑ j ∈ Finset.range n, c' j := by positivity
      have hmain : ‖x (k0 + n) - z‖ ^ 2 ≤
          (∏ j ∈ Finset.range n, (1 + a' j)) * (‖x k0 - z‖ ^ 2 + ∑ j ∈ Finset.range n, c' j) := by
        simpa [u'] using hb
      calc
        ‖x (k0 + n) - z‖ ^ 2 ≤
            (∏ j ∈ Finset.range n, (1 + a' j)) * (‖x k0 - z‖ ^ 2 + ∑ j ∈ Finset.range n, c' j) :=
          hmain
        _ ≤ Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + ∑ j ∈ Finset.range n, c' j) :=
          mul_le_mul_of_nonneg_right hPi hc0'
        _ ≤ Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se) := by
          have hle : ‖x k0 - z‖ ^ 2 + (∑ j ∈ Finset.range n, c' j) ≤
              ‖x k0 - z‖ ^ 2 + Sd + h * β * Se := by
            linarith [hsumc]
          exact mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.exp (h * β * Se))
    have hMbound (z : H) (hz : z ∈ C) (k : ℕ) (hk : k0 ≤ k) :
        ‖x k - z‖ ^ 2 ≤ Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se) := by
      obtain ⟨d, hkd⟩ := Nat.exists_eq_add_of_le hk
      have h1 := hprod' z hz d
      simpa [hkd] using h1
    have hu_sharp (k : ℕ) (hk : k0 ≤ k) :
        ‖x (k + 1) - z₀‖ ^ 2 ≤ ‖x k - z₀‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
          2 * h * β * ‖e k‖ * Real.sqrt
            (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) -
              2 * h * β * (f (x k) - f z₀) := by
      have h1 := hu_step z₀ hz₀C k hk
      have hw : ‖x k - z₀‖ ≤ Real.sqrt
          (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) := by
        have hM := hMbound z₀ hz₀C k hk
        have hsq : Real.sqrt (‖x k - z₀‖ ^ 2) = ‖x k - z₀‖ := by
          rw [Real.sqrt_sq_eq_abs]
          exact abs_of_nonneg (norm_nonneg _)
        rw [← hsq]
        exact Real.sqrt_le_sqrt hM
      have hle : 2 * h * β * ‖e k‖ * ‖x k - z₀‖ ≤ 2 * h * β * ‖e k‖ * Real.sqrt
          (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) := by
        exact mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * h * β * ‖e k‖)
      nlinarith [h1, hle]
    let r : ℕ → ℝ := fun k => f (x k) - f z₀
    have hr0 (k : ℕ) : 0 ≤ r k := sub_nonneg.mpr (hz₀min (x k))
    have hr_sum (n : ℕ) :
        (∑ k ∈ Finset.Ico k0 (k0 + n), r k) ≤
          (‖x k0 - z₀‖ ^ 2 + Sd +
            2 * h * β * Real.sqrt (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) *
              Se) / (2 * h * β) := by
      have hterm (k : ℕ) (hk : k0 ≤ k) :
          2 * h * β * (f (x k) - f z₀) ≤
            ‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
              2 * h * β * ‖e k‖ * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) := by
        nlinarith [hu_sharp k hk]
      have hsum_term : (∑ k ∈ Finset.Ico k0 (k0 + n), 2 * h * β * (f (x k) - f z₀)) ≤
          (∑ k ∈ Finset.Ico k0 (k0 + n),
            (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
              2 * h * β * ‖e k‖ * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)))) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        exact hterm k (Finset.mem_Ico.mp hk).1
      have htel : (∑ k ∈ Finset.Ico k0 (k0 + n), (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2)) =
          ‖x k0 - z₀‖ ^ 2 - ‖x (k0 + n) - z₀‖ ^ 2 := by
        calc
          (∑ k ∈ Finset.Ico k0 (k0 + n), (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2)) =
              -∑ k ∈ Finset.Ico k0 (k0 + n), (‖x (k + 1) - z₀‖ ^ 2 - ‖x k - z₀‖ ^ 2) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
          _ = -(‖x (k0 + n) - z₀‖ ^ 2 - ‖x k0 - z₀‖ ^ 2) := by
            rw [Finset.sum_Ico_sub (fun k => ‖x k - z₀‖ ^ 2) (by omega : k0 ≤ k0 + n)]
          _ = ‖x k0 - z₀‖ ^ 2 - ‖x (k0 + n) - z₀‖ ^ 2 := by ring
      have htel_le : (∑ k ∈ Finset.Ico k0 (k0 + n), (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2)) ≤
          ‖x k0 - z₀‖ ^ 2 := by
        rw [htel]
        exact sub_le_self _ (sq_nonneg _)
      have hdsum_le : (∑ k ∈ Finset.Ico k0 (k0 + n), ‖x (k + 1) - x k‖ ^ 2) ≤ Sd := by
        calc
          (∑ k ∈ Finset.Ico k0 (k0 + n), ‖x (k + 1) - x k‖ ^ 2) ≤
              ∑ k ∈ Finset.range (k0 + n), ‖x (k + 1) - x k‖ ^ 2 := by
            exact Finset.sum_le_sum_of_subset_of_nonneg (by
              intro k hk
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k hk hk' => sq_nonneg _)
          _ ≤ Sd := by
            simpa [Sd] using sum_le_tsum_of_nonneg hd_sum (fun k => sq_nonneg _) (k0 + n)
      have hes_le : (∑ k ∈ Finset.Ico k0 (k0 + n),
            2 * h * β * ‖e k‖ * Real.sqrt
              (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se))) ≤
          2 * h * β * Real.sqrt
            (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) * Se := by
        calc
          (∑ k ∈ Finset.Ico k0 (k0 + n),
              2 * h * β * ‖e k‖ * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se))) =
              (2 * h * β * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se))) *
                (∑ k ∈ Finset.Ico k0 (k0 + n), ‖e k‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k hk
            ring
          _ ≤ 2 * h * β * Real.sqrt
              (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) * Se := by
            have hle : (∑ k ∈ Finset.Ico k0 (k0 + n), ‖e k‖) ≤ Se := by
              calc
                (∑ k ∈ Finset.Ico k0 (k0 + n), ‖e k‖) ≤
                    ∑ k ∈ Finset.range (k0 + n), ‖e k‖ := by
                  exact Finset.sum_le_sum_of_subset_of_nonneg (by
                    intro k hk
                    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun k hk hk' => norm_nonneg _)
                _ ≤ Se := by
                  simpa [Se] using sum_le_tsum_of_nonneg he (fun k => norm_nonneg _) (k0 + n)
            exact mul_le_mul_of_nonneg_left hle (by
              positivity : 0 ≤ 2 * h * β * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)))
      have hmain : (∑ k ∈ Finset.Ico k0 (k0 + n), 2 * h * β * (f (x k) - f z₀)) ≤
          ‖x k0 - z₀‖ ^ 2 + Sd +
            2 * h * β * Real.sqrt
              (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) * Se := by
        calc
          (∑ k ∈ Finset.Ico k0 (k0 + n), 2 * h * β * (f (x k) - f z₀))
              ≤ (∑ k ∈ Finset.Ico k0 (k0 + n),
                  (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
                    2 * h * β * ‖e k‖ * Real.sqrt
                      (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)))) :=
            hsum_term
          _ = (∑ k ∈ Finset.Ico k0 (k0 + n), (‖x k - z₀‖ ^ 2 - ‖x (k + 1) - z₀‖ ^ 2)) +
              (∑ k ∈ Finset.Ico k0 (k0 + n), ‖x (k + 1) - x k‖ ^ 2) +
              (∑ k ∈ Finset.Ico k0 (k0 + n),
                2 * h * β * ‖e k‖ * Real.sqrt
                  (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ ≤ ‖x k0 - z₀‖ ^ 2 + Sd +
              2 * h * β * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) * Se := by
            nlinarith [htel_le, hdsum_le, hes_le]
      have hfac : (∑ k ∈ Finset.Ico k0 (k0 + n), 2 * h * β * (f (x k) - f z₀)) =
          (2 * h * β) * (∑ k ∈ Finset.Ico k0 (k0 + n), r k) := by
        rw [Finset.mul_sum]
      exact (le_div_iff₀ (by positivity : 0 < 2 * h * β)).mpr (by
        have hmain' : (2 * h * β) * (∑ k ∈ Finset.Ico k0 (k0 + n), r k) ≤
            ‖x k0 - z₀‖ ^ 2 + Sd +
              2 * h * β * Real.sqrt
                (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) * Se := by
          rwa [hfac] at hmain
        simpa [mul_comm] using hmain')
    have hr_shift (n : ℕ) : (∑ j ∈ Finset.range n, r (k0 + j)) ≤
        (‖x k0 - z₀‖ ^ 2 + Sd +
          2 * h * β * Real.sqrt (Real.exp (h * β * Se) * (‖x k0 - z₀‖ ^ 2 + Sd + h * β * Se)) *
            Se) / (2 * h * β) := by
      have hsplit := Finset.sum_range_add r k0 n
      have hIco : (∑ k ∈ Finset.Ico k0 (k0 + n), r k) =
          (∑ k ∈ Finset.range (k0 + n), r k) - (∑ k ∈ Finset.range k0, r k) :=
        Finset.sum_Ico_eq_sub r (by omega : k0 ≤ k0 + n)
      have hmain : (∑ j ∈ Finset.range n, r (k0 + j)) = (∑ k ∈ Finset.Ico k0 (k0 + n), r k) := by
        calc
          (∑ j ∈ Finset.range n, r (k0 + j)) = (∑ k ∈ Finset.range (k0 + n), r k) -
              (∑ k ∈ Finset.range k0, r k) := by
            rw [hsplit]
            ring
          _ = (∑ k ∈ Finset.Ico k0 (k0 + n), r k) := hIco.symm
      rw [hmain]
      exact hr_sum n
    have hr_summable : Summable r := by
      have hshift : Summable (fun j => r (k0 + j)) := by
        exact summable_of_sum_range_le (fun j => hr0 (k0 + j)) (fun n => hr_shift n)
      have hshift' : Summable (fun n => r (n + k0)) := by
        simpa [Nat.add_comm] using hshift
      exact (summable_nat_add_iff k0).mp hshift'
    have hr_tendsto : Tendsto r atTop (nhds 0) := hr_summable.tendsto_atTop_zero
    have hfz_tendsto : Tendsto (fun k => f (x k)) atTop (nhds (f z₀)) := by
      have h1 := hr_tendsto.add_const (f z₀)
      simpa [r] using h1
    have hfcont : Continuous f := hL.1.continuous
    have hu_recur (z : H) (hz : z ∈ C) (k : ℕ) (hk : k0 ≤ k) :
        ‖x (k + 1) - z‖ ^ 2 ≤ ‖x k - z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2 +
          2 * h * β * ‖e k‖ * Real.sqrt
            (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se)) := by
      have h1 := hu_step z hz k hk
      have hw : ‖x k - z‖ ≤ Real.sqrt
          (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se)) := by
        have hM := hMbound z hz k hk
        have hsq : Real.sqrt (‖x k - z‖ ^ 2) = ‖x k - z‖ := by
          rw [Real.sqrt_sq_eq_abs]
          exact abs_of_nonneg (norm_nonneg _)
        rw [← hsq]
        exact Real.sqrt_le_sqrt hM
      have hle : 2 * h * β * ‖e k‖ * ‖x k - z‖ ≤ 2 * h * β * ‖e k‖ * Real.sqrt
          (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se)) := by
        exact mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * h * β * ‖e k‖)
      have hsub : -2 * h * β * (f (x k) - f z) ≤ 0 := by
        have hf : 0 ≤ f (x k) - f z := sub_nonneg.mpr (hz (x k))
        exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hβh] : -2 * h * β ≤ 0) hf
      nlinarith [h1, hle]
    have hdist : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n => ‖x n - z‖) atTop (𝓝 l) := by
      intro z hz
      let b : ℕ → ℝ := fun k => ‖x (k + 1) - x k‖ ^ 2 +
        2 * h * β * ‖e k‖ * Real.sqrt
          (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se))
      have hb0 (k : ℕ) : 0 ≤ b k := by dsimp [b]; positivity
      have hb_summable : Summable b := by
        have h2 : Summable (fun k => 2 * h * β * ‖e k‖ * Real.sqrt
            (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se))) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Summable.mul_left (2 * h * β * Real.sqrt
              (Real.exp (h * β * Se) * (‖x k0 - z‖ ^ 2 + Sd + h * β * Se))) he)
        dsimp [b]
        simpa [add_assoc] using hd_sum.add h2
      obtain ⟨l, hl⟩ := tendsto_of_le_add_summable (u := fun k => ‖x k - z‖ ^ 2) (b := b)
        hb0 k0 (by
          intro k hk
          simpa [b, add_assoc] using hu_recur z hz k hk) hb_summable (fun k => sq_nonneg _)
      have hsqrt' : Tendsto (fun n => Real.sqrt (‖x n - z‖ ^ 2)) atTop (𝓝 (Real.sqrt l)) := hl.sqrt
      have hc : (fun n : ℕ => Real.sqrt (‖x n - z‖ ^ 2)) = fun n : ℕ => ‖x n - z‖ := by
        funext n
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
      refine ⟨Real.sqrt l, ?_⟩
      simpa [hc] using hsqrt'
    let F : H → EReal := fun w => (f w : EReal)
    have hFmin : ERealFunction.IsMinimizingSequence F x := by
      constructor
      · intro n
        rw [ERealFunction.mem_dom_iff]
        exact EReal.coe_lt_top (f (x n))
      · have hsInf : sInf (Set.range F) = (f z₀ : EReal) := by
          have hmem : (f z₀ : EReal) ∈ Set.range F := ⟨z₀, rfl⟩
          have hle1 : sInf (Set.range F) ≤ (f z₀ : EReal) := sInf_le hmem
          have hlb : ∀ b ∈ Set.range F, (f z₀ : EReal) ≤ b := by
            intro b hb
            rcases hb with ⟨w, rfl⟩
            exact EReal.coe_le_coe_iff.mpr (hz₀min w)
          have hle2 : (f z₀ : EReal) ≤ sInf (Set.range F) :=
            le_csInf ⟨(f z₀ : EReal), ⟨z₀, rfl⟩⟩ hlb
          exact le_antisymm hle1 hle2
        have ht : Tendsto (fun k => (f (x k) : EReal)) atTop (nhds ((f z₀ : EReal))) :=
          continuous_coe_real_ereal.continuousAt.tendsto.comp hfz_tendsto
        simpa [F, hsInf] using ht
    have hFquasi : QuasiconvexOn ℝ Set.univ F := by
      rw [ERealFunction.quasiconvexOn_univ_iff_convex_lowerLevelSet]
      intro ξ
      have hset : ERealFunction.lowerLevelSet F ξ = {x : H | f x ≤ ξ} := by
        ext x
        rw [ERealFunction.mem_lowerLevelSet_iff]
        simp [F, EReal.coe_le_coe_iff]
      rw [hset]
      rw [convex_iff_forall_pos]
      intro x hx y hy a b ha hb hab
      have hx' : f x ≤ ξ := hx
      have hy' : f y ≤ ξ := hy
      have hf := hconv.2 (x := x) (y := y) trivial trivial ha.le hb.le hab
      have hle : a • f x + b • f y ≤ ξ := by
        have h1 : a • f x ≤ a • ξ := smul_le_smul_of_nonneg_left hx' ha.le
        have h2 : b • f y ≤ b • ξ := smul_le_smul_of_nonneg_left hy' hb.le
        calc
          a • f x + b • f y ≤ a • ξ + b • ξ := add_le_add h1 h2
          _ = ξ := by
            rw [← add_smul, hab, one_smul]
      exact le_trans hf hle
    have hFlsc : LowerSemicontinuous F := by
      have hcont : Continuous F := continuous_coe_real_ereal.comp hfcont
      exact hcont.lowerSemicontinuous
    have hcluster : ∀ z : H, IsSequentialClusterPt (fun n => toWeakSpace ℝ H (x n))
        (toWeakSpace ℝ H z) → z ∈ C := by
      intro z hz
      have hz' := ERealFunction.IsSequentialClusterPt.mem_argmin_of_isMinimizingSequence_of_quasiconvexOn_univ
        (f := F) (xₙ := x) (x := z) hz hFquasi hFlsc hFmin
      have hle : ∀ w : H, F z ≤ F w := by
        intro w
        exact ((ERealFunction.mem_argmin_iff).mp hz') (Set.mem_univ w)
      intro w
      exact (EReal.coe_le_coe_iff).mp (by simpa [F] using (hle w))
    obtain ⟨z, hzC, hzlim⟩ := opial_lemma hC x hdist hcluster
    refine ⟨z, hzC, hzlim⟩
  · -- Kurdyka--Łojasiewicz branch
    intro hfdim hbdd hnd hklp
    haveI : FiniteDimensional ℝ H := hfdim
    rcases hnd with ⟨fbar, hfbartend, hfbarle⟩
    rcases hklp with ⟨p, hp12, hp1, hkl_power⟩
    have hp0 : 0 < p := by nlinarith [hp12]
    have h1mp : 0 < 1 - p := by linarith
    have h2p1 : 1 ≤ 2 * p := by nlinarith [hp12]
    have h1qp : 1 ≤ p / (1 - p) := (le_div_iff₀ h1mp).mpr (by nlinarith [hp12])
    have hsum2p : Summable (fun k => ‖e k‖ ^ (2 * p)) := norm_e_pow_summable e he h2p1
    have hsumpp : Summable (fun k => ‖e k‖ ^ (p / (1 - p))) := norm_e_pow_summable e he h1qp
    let rk : ℕ → ℝ := fun k => f (x k) - fbar
    have hrk0 (k : ℕ) : 0 ≤ rk k := sub_nonneg.mpr (hfbarle k)
    have hrk_tendsto : Tendsto rk atTop (nhds 0) := by
      have h1 : Tendsto (fun k => f (x k) - fbar) atTop (nhds (fbar - fbar)) :=
        hfbartend.sub tendsto_const_nhds
      simpa [rk] using h1
    have hfcont : Continuous f := hL.1.continuous
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hxb (n : ℕ) : ‖x n‖ ≤ C := hC (x n) (Set.mem_range_self n)
    haveI : ProperSpace H := FiniteDimensional.proper ℝ H
    obtain ⟨xbar, hxbarcl, φ, hφ, hxφ⟩ :=
      tendsto_subseq_of_bounded hbdd (fun n => Set.mem_range_self n)
    have hgradcont : Continuous grad := by
      by_cases hL0 : 0 ≤ L
      · have hlip : LipschitzWith ⟨L, hL0⟩ grad := by
          rw [lipschitzWith_iff_dist_le_mul]
          intro x y
          exact hL.2.2 x y
        exact hlip.continuous
      · have hneg : L < 0 := lt_of_not_ge hL0
        have hconst : ∀ x y : H, grad x = grad y := by
          intro x y
          have hd : dist (grad x) (grad y) ≤ 0 :=
            le_trans (hL.2.2 x y) (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) dist_nonneg)
          exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
        exact continuous_iff_continuousAt.mpr (fun x => by
          have hpt : grad = fun _ : H => grad x := by
            funext y
            exact (hconst x y).symm
          rw [ContinuousAt, hpt]
          exact tendsto_const_nhds)
    have hgrad_of_seq {a : H} (hs : ℕ → ℕ) (hh : Tendsto hs atTop atTop)
        (hxa : Tendsto (fun k => x (hs k)) atTop (nhds a)) :
        grad a = 0 := by
      have hg0norm : Tendsto (fun k => ‖grad (x k)‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun k => Real.sqrt (‖grad (x k)‖ ^ 2)) atTop (nhds 0) := by
          simpa using (hgrad_sum.tendsto_atTop_zero.sqrt)
        have hc : (fun k : ℕ => Real.sqrt (‖grad (x k)‖ ^ 2)) = fun k : ℕ => ‖grad (x k)‖ := by
          funext k
          rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
        rwa [hc] at h1
      have hg0 : Tendsto (fun k => grad (x k)) atTop (nhds 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hg0norm
      have hg0' : Tendsto (fun k => grad (x (hs k))) atTop (nhds 0) := hg0.comp hh
      have hglim : Tendsto (fun k => grad (x (hs k))) atTop (nhds (grad a)) :=
        (hgradcont.continuousAt.tendsto.comp hxa)
      exact tendsto_nhds_unique hglim hg0'
    have hgrad_xbar : grad xbar = 0 := hgrad_of_seq φ hφ.tendsto_atTop hxφ
    have hfbar_eq : f xbar = fbar := by
      have h1 : Tendsto (fun k => f (x (φ k))) atTop (nhds (f xbar)) :=
        (hfcont.continuousAt.tendsto.comp hxφ)
      have h2 : Tendsto (fun k => f (x (φ k))) atTop (nhds fbar) := hfbartend.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    rcases hkl_power with ⟨hkl_diff, hkl_fderiv, hkl_ineq⟩
    obtain ⟨η, hη, U, hU, hkl_ineq'⟩ := hkl_ineq xbar hgrad_xbar
    have ht_rkp (δ : ℝ) (hδ : 0 < δ) : ∃ M, ∀ m ≥ M, (rk m) ^ p < δ := by
      have ht : Tendsto (fun m => (rk m) ^ p) atTop (nhds 0) := by
        have h1 := Filter.Tendsto.rpow hrk_tendsto tendsto_const_nhds (Or.inr hp0)
        simpa [Real.zero_rpow (ne_of_gt hp0)] using h1
      have hε : ∀ ε > 0, ∀ᶠ m in atTop, dist ((rk m) ^ p) 0 < ε := (Metric.tendsto_nhds.mp ht)
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hε δ hδ)
      refine ⟨M, ?_⟩
      intro m hm
      have hd : dist ((rk m) ^ p) 0 = (rk m) ^ p := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (hrk0 m) p)]
      simpa [hd] using hM m hm
    have ht_scale (δ : ℝ) (hδ : 0 < δ) (K : ℝ) (hK : 0 ≤ K) {f : ℕ → ℝ}
        (hf0 : ∀ k, 0 ≤ f k) (hM : ∀ δ' > 0, ∃ M, ∀ m n, M ≤ m → m ≤ n →
          (∑ k ∈ Finset.Ico m n, f k) < δ') :
        ∃ M, ∀ m n, M ≤ m → m ≤ n → K * (∑ k ∈ Finset.Ico m n, f k) < δ := by
      by_cases hK0 : K = 0
      · refine ⟨0, ?_⟩
        intro m n hm hn
        rw [hK0]
        simpa using hδ
      · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
        obtain ⟨M, hM'⟩ := hM (δ / (K + 1)) (div_pos hδ (by positivity : 0 < K + 1))
        refine ⟨M, ?_⟩
        intro m n hm hn
        have hsum : (∑ k ∈ Finset.Ico m n, f k) < δ / (K + 1) := hM' m n hm hn
        have hmain : K * (∑ k ∈ Finset.Ico m n, f k) < K * (δ / (K + 1)) :=
          mul_lt_mul_of_pos_left hsum hKpos
        have hle : K * (δ / (K + 1)) ≤ δ := by
          have hdiv : K / (K + 1) ≤ 1 := by
            rw [div_le_iff₀ (by positivity : 0 < K + 1)]
            nlinarith [hK]
          calc
            K * (δ / (K + 1)) = (K / (K + 1)) * δ := by
              rw [div_eq_mul_inv]
              ring
            _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hdiv (le_of_lt hδ)
            _ = δ := by ring
        exact lt_of_lt_of_le hmain hle
    have hd_sqrt (k : ℕ) (hd2 : A * ‖x (k + 1) - x k‖ ^ 2 ≤ c * ‖e k‖ ^ 2) :
        ‖x (k + 1) - x k‖ ≤ Real.sqrt (c / A) * ‖e k‖ := by
      have h1 : ‖x (k + 1) - x k‖ ^ 2 ≤ c / A * ‖e k‖ ^ 2 := by
        have hd2' : ‖x (k + 1) - x k‖ ^ 2 * A ≤ c * ‖e k‖ ^ 2 := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hd2
        have hd2'' : ‖x (k + 1) - x k‖ ^ 2 ≤ (c * ‖e k‖ ^ 2) / A := (le_div_iff₀ hApos).mpr hd2'
        simpa [div_mul_eq_mul_div] using hd2''
      have h2 : (Real.sqrt (c / A) * ‖e k‖) ^ 2 = c / A * ‖e k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt (by positivity : 0 < c / A))]
      exact le_of_sq_le_sq (by simpa [h2] using h1)
        (by positivity : 0 ≤ Real.sqrt (c / A) * ‖e k‖)
    have hnonG (k : ℕ) (hG' : ‖x (k + 1) - x k‖ ^ 2 < 4 * c / A * ‖e k‖ ^ 2) :
        ‖x (k + 1) - x k‖ ≤ Real.sqrt (4 * c / A) * ‖e k‖ := by
      have hX : 0 ≤ Real.sqrt (4 * c / A) * ‖e k‖ := by positivity
      have hX2 : (Real.sqrt (4 * c / A) * ‖e k‖) ^ 2 = 4 * c / A * ‖e k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hAmul')]
      exact le_of_sq_le_sq (le_of_lt (by simpa [hX2] using hG')) hX
    have hrise_mass (k : ℕ) (hk : K₁ ≤ k) (hrise : rk k < rk (k + 1)) :
        ‖x (k + 1) - x k‖ ≤ Real.sqrt (4 * c / A) * ‖e k‖ := by
      have hstep' := hstep k hk
      have hneg : (γ * β + 1) * (f (x k) - f (x (k + 1))) ≤ 0 := by
        have hle : rk k ≤ rk (k + 1) := le_of_lt hrise
        have h1 : (γ * β + 1) * (rk k - rk (k + 1)) ≤ 0 := by
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ γ * β + 1)
            (sub_nonpos.mpr hle)
        simpa [rk] using h1
      have hd2 : A * ‖x (k + 1) - x k‖ ^ 2 ≤ c * ‖e k‖ ^ 2 := by nlinarith [hstep', hneg]
      exact (hd_sqrt k hd2).trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt hleCA) (norm_nonneg _))
    have hGdrop (k : ℕ) (hk : K₁ ≤ k) (hU_k : x k ∈ U) (hrklt : rk k < η)
        (hG' : 4 * c / A * ‖e k‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2)
        (hdrop : rk (k + 1) ≤ rk k) (hrkpos : 0 < rk k) :
        ‖x (k + 1) - x k‖ ≤ c₃ * (rk k ^ p - rk (k + 1) ^ p) := by
      have hkl := hkl_ineq' (x k) hU_k (by
        simpa [rk, hfbar_eq] using (sub_pos.mp hrkpos)) (by
        simpa [rk, hfbar_eq, add_comm] using (sub_lt_iff_lt_add.mp hrklt))
      have hkl' : 1 ≤ p * rk k ^ (p - 1) * ‖grad (x k)‖ := by
        simpa [rk, hfbar_eq] using hkl
      have hdnorm : ‖x (k + 1) - x k‖ = h * β * ‖grad (x k) + e k‖ := by
        rw [hdeq k (le_trans (by omega : k0 ≤ K₁) hk)]
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < h * β)]
      have hg_le : ‖grad (x k)‖ ≤ ‖e k‖ + ‖x (k + 1) - x k‖ / (h * β) := by
        have htg : ‖grad (x k)‖ ≤ ‖grad (x k) + e k‖ + ‖e k‖ := by
          simpa using (norm_sub_le (grad (x k) + e k) (e k))
        have hG : ‖grad (x k) + e k‖ = ‖x (k + 1) - x k‖ / (h * β) := by
          rw [hdnorm]
          field_simp [ne_of_gt hβh]
        rw [hG] at htg
        simpa [add_comm] using htg
      have he_le : ‖e k‖ ≤ ‖x (k + 1) - x k‖ / T := by
        have h1 : ‖e k‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2 / (4 * c / A) := by
          have hG'1 : ‖e k‖ ^ 2 * (4 * c / A) ≤ ‖x (k + 1) - x k‖ ^ 2 := by
            simpa [mul_comm] using hG'
          exact (le_div_iff₀ hAmul').mpr hG'1
        have hT2 : T ^ 2 = 4 * c / A := by
          dsimp [T]
          rw [Real.sq_sqrt (le_of_lt hAmul')]
        have h2 : ‖x (k + 1) - x k‖ ^ 2 / (4 * c / A) = (‖x (k + 1) - x k‖ / T) ^ 2 := by
          rw [div_pow, hT2]
        exact le_of_sq_le_sq (by simpa [h2] using h1)
          (by positivity : 0 ≤ ‖x (k + 1) - x k‖ / T)
      have hgrad_le : ‖grad (x k)‖ ≤ c₁ * ‖x (k + 1) - x k‖ := by
        calc
          ‖grad (x k)‖ ≤ ‖e k‖ + ‖x (k + 1) - x k‖ / (h * β) := hg_le
          _ ≤ ‖x (k + 1) - x k‖ / T + ‖x (k + 1) - x k‖ / (h * β) :=
            add_le_add_left he_le (‖x (k + 1) - x k‖ / (h * β))
          _ = c₁ * ‖x (k + 1) - x k‖ := by
            have hfac : ‖x (k + 1) - x k‖ / T + ‖x (k + 1) - x k‖ / (h * β) =
                ‖x (k + 1) - x k‖ * (1 / T + 1 / (h * β)) := by
              calc
                ‖x (k + 1) - x k‖ / T + ‖x (k + 1) - x k‖ / (h * β)
                    = (‖x (k + 1) - x k‖ * (1 / T)) + (‖x (k + 1) - x k‖ * (1 / (h * β))) := by
                  congr 1 <;> rw [div_eq_mul_inv, one_div]
                _ = ‖x (k + 1) - x k‖ * (1 / T + 1 / (h * β)) := by ring
            have hsum : 1 / T + 1 / (h * β) = 1 / (h * β) + 1 / T := by ring
            calc
              ‖x (k + 1) - x k‖ / T + ‖x (k + 1) - x k‖ / (h * β)
                  = ‖x (k + 1) - x k‖ * (1 / T + 1 / (h * β)) := hfac
              _ = ‖x (k + 1) - x k‖ * (1 / (h * β) + 1 / T) := by rw [hsum]
              _ = c₁ * ‖x (k + 1) - x k‖ := by
                dsimp [c₁]
                ring
      have hd2 (k : ℕ) (hk : K₁ ≤ k) (hG' : 4 * c / A * ‖e k‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2)
          (hdrop : rk (k + 1) ≤ rk k) :
          ‖x (k + 1) - x k‖ ^ 2 ≤ c₂ * (rk k - rk (k + 1)) := by
        have hstep' := hstep k hk
        have hcG : c * ‖e k‖ ^ 2 ≤ A / 4 * ‖x (k + 1) - x k‖ ^ 2 := by
          have hA4 : 0 < A / 4 := by positivity
          have hmain : c * ‖e k‖ ^ 2 ≤ A / 4 * (4 * c / A * ‖e k‖ ^ 2) := by
            have hEQ : A / 4 * (4 * c / A * ‖e k‖ ^ 2) = c * ‖e k‖ ^ 2 := by
              field_simp [ne_of_gt hApos]
            rw [hEQ]
          exact hmain.trans (mul_le_mul_of_nonneg_left hG' (le_of_lt hA4))
        have hmain : (3 * A / 4) * ‖x (k + 1) - x k‖ ^ 2 ≤
            (γ * β + 1) * (f (x k) - f (x (k + 1))) := by
          nlinarith [hstep', hcG]
        have hmain' : (3 * A / 4) * ‖x (k + 1) - x k‖ ^ 2 ≤
            (γ * β + 1) * (rk k - rk (k + 1)) := by
          simpa [rk] using hmain
        have hd1 : ‖x (k + 1) - x k‖ ^ 2 ≤ 4 * (γ * β + 1) / (3 * A) * (rk k - rk (k + 1)) := by
          have h1 : ‖x (k + 1) - x k‖ ^ 2 ≤
              (γ * β + 1) * (rk k - rk (k + 1)) / (3 * A / 4) := by
            exact (le_div_iff₀ (by positivity : 0 < 3 * A / 4)).mpr (by
              simpa [mul_comm, mul_assoc] using hmain')
          have hf : (γ * β + 1) * (rk k - rk (k + 1)) / (3 * A / 4) =
              4 * (γ * β + 1) / (3 * A) * (rk k - rk (k + 1)) := by
            field_simp [ne_of_gt hApos]
          rwa [hf] at h1
        have hc2le : 4 * (γ * β + 1) / (3 * A) ≤ c₂ := by
          dsimp [c₂]
          field_simp [ne_of_gt hApos]
          nlinarith [hweight, hApos]
        exact hd1.trans (mul_le_mul_of_nonneg_right hc2le (sub_nonneg.mpr hdrop))
      have hdrop' : rk k - rk (k + 1) ≥ 0 := sub_nonneg.mpr hdrop
      have hd2' : ‖x (k + 1) - x k‖ ^ 2 ≤ c₂ * (rk k - rk (k + 1)) := hd2 k hk hG' hdrop
      have hgpos : 0 < ‖grad (x k)‖ := by
        have hcoef : 0 < p * rk k ^ (p - 1) := mul_pos hp0 (Real.rpow_pos_of_pos hrkpos (p - 1))
        by_contra hnot
        have hg0 : ‖grad (x k)‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
        have : (1 : ℝ) ≤ 0 := by simpa [hg0] using hkl'
        linarith
      have hkl_div : 1 / ‖grad (x k)‖ ≤ p * rk k ^ (p - 1) := by
        have h1 : 1 * ‖grad (x k)‖⁻¹ ≤ (p * rk k ^ (p - 1)) * ‖grad (x k)‖ * ‖grad (x k)‖⁻¹ := by
          simpa [mul_assoc] using (mul_le_mul_of_nonneg_right hkl' (le_of_lt (inv_pos.mpr hgpos)))
        have h2 : (p * rk k ^ (p - 1)) * ‖grad (x k)‖ * ‖grad (x k)‖⁻¹ = p * rk k ^ (p - 1) := by
          field_simp [ne_of_gt hgpos]
        calc
          1 / ‖grad (x k)‖ = 1 * ‖grad (x k)‖⁻¹ := by rw [one_div, one_mul]
          _ ≤ (p * rk k ^ (p - 1)) * ‖grad (x k)‖ * ‖grad (x k)‖⁻¹ := h1
          _ = p * rk k ^ (p - 1) := h2
      have hdmiddle : ‖x (k + 1) - x k‖ ^ 2 / ‖grad (x k)‖ ≤
          ‖x (k + 1) - x k‖ ^ 2 * (p * rk k ^ (p - 1)) := by
        simpa [div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left hkl_div (sq_nonneg _))
      have hdhead : ‖x (k + 1) - x k‖ / c₁ ≤ ‖x (k + 1) - x k‖ ^ 2 / ‖grad (x k)‖ := by
        by_cases hd0 : ‖x (k + 1) - x k‖ = 0
        · simp [hd0]
        · have hdpos : 0 < ‖x (k + 1) - x k‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
          have hcross : ‖x (k + 1) - x k‖ * ‖grad (x k)‖ ≤
              c₁ * ‖x (k + 1) - x k‖ * ‖x (k + 1) - x k‖ := by
            calc
              ‖x (k + 1) - x k‖ * ‖grad (x k)‖ ≤
                  ‖x (k + 1) - x k‖ * (c₁ * ‖x (k + 1) - x k‖) :=
                mul_le_mul_of_nonneg_left hgrad_le (norm_nonneg _)
              _ = c₁ * ‖x (k + 1) - x k‖ * ‖x (k + 1) - x k‖ := by ring
          exact (div_le_div_iff₀ hc₁pos hgpos).mpr (by
            simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hcross)
      have hdfirst : ‖x (k + 1) - x k‖ ^ 2 * (p * rk k ^ (p - 1)) ≤
          c₂ * (p * rk k ^ (p - 1)) * (rk k - rk (k + 1)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul_of_nonneg_right hd2' (by positivity : 0 ≤ p * rk k ^ (p - 1)))
      have hdsecond : c₂ * (p * rk k ^ (p - 1)) * (rk k - rk (k + 1)) ≤
          c₂ * (rk k ^ p - rk (k + 1) ^ p) := by
        have hdropineq := rpow_drop_ineq p (rk k) (rk (k + 1)) hp0 hp1 hrkpos (hrk0 (k + 1)) hdrop
        have hd1 : (p * rk k ^ (p - 1)) * (rk k - rk (k + 1)) ≤ rk k ^ p - rk (k + 1) ^ p := by
          simpa [mul_assoc] using hdropineq
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left hd1 (le_of_lt hc₂pos)
      have hchain : ‖x (k + 1) - x k‖ / c₁ ≤ c₂ * (rk k ^ p - rk (k + 1) ^ p) := by
        calc
          ‖x (k + 1) - x k‖ / c₁ ≤ ‖x (k + 1) - x k‖ ^ 2 / ‖grad (x k)‖ := hdhead
          _ ≤ ‖x (k + 1) - x k‖ ^ 2 * (p * rk k ^ (p - 1)) := hdmiddle
          _ ≤ c₂ * (p * rk k ^ (p - 1)) * (rk k - rk (k + 1)) := hdfirst
          _ ≤ c₂ * (rk k ^ p - rk (k + 1) ^ p) := hdsecond
      have hfinal : ‖x (k + 1) - x k‖ ≤ c₃ * (rk k ^ p - rk (k + 1) ^ p) := by
        have h1 : ‖x (k + 1) - x k‖ ≤ c₁ * (c₂ * (rk k ^ p - rk (k + 1) ^ p)) := by
          have hmul : ‖x (k + 1) - x k‖ ≤ (c₂ * (rk k ^ p - rk (k + 1) ^ p)) * c₁ :=
            (div_le_iff₀ hc₁pos).mp hchain
          simpa [mul_comm, mul_assoc] using hmul
        simpa [c₃, mul_assoc, mul_left_comm, mul_comm] using h1
      exact hfinal
    have hpt (k : ℕ) (hk : K₁ ≤ k) (hU_k : x k ∈ U) (hrklt : rk k < η) :
        ‖x (k + 1) - x k‖ ≤ Real.sqrt (4 * c / A) * ‖e k‖ +
          c₃ * max (rk k ^ p - rk (k + 1) ^ p) 0 +
          c₃ * max (rk (k + 1) ^ p - rk k ^ p) 0 := by
      have hpos0 : 0 ≤ Real.sqrt (4 * c / A) * ‖e k‖ := by positivity
      by_cases hrise : rk k < rk (k + 1)
      · exact (hrise_mass k hk hrise).trans (by
          nlinarith [hc₃pos, hpos0, le_max_right (rk k ^ p - rk (k + 1) ^ p) 0,
            le_max_right (rk (k + 1) ^ p - rk k ^ p) 0])
      · have hdrop : rk (k + 1) ≤ rk k := le_of_not_gt hrise
        by_cases hG' : 4 * c / A * ‖e k‖ ^ 2 ≤ ‖x (k + 1) - x k‖ ^ 2
        · by_cases hrkpos : 0 < rk k
          · have h1 := hGdrop k hk hU_k hrklt hG' hdrop hrkpos
            have hamono : rk (k + 1) ^ p ≤ rk k ^ p :=
              Real.rpow_le_rpow (hrk0 (k + 1)) hdrop (le_of_lt hp0)
            have hmax : max (rk k ^ p - rk (k + 1) ^ p) 0 = rk k ^ p - rk (k + 1) ^ p :=
              max_eq_left (sub_nonneg.mpr hamono)
            exact h1.trans (by
              rw [hmax]
              nlinarith [hc₃pos, hpos0, le_max_right (rk (k + 1) ^ p - rk k ^ p) 0])
          · have hrk0' : rk k = 0 := le_antisymm (le_of_not_gt hrkpos) (hrk0 k)
            have hrk1' : rk (k + 1) = 0 :=
              le_antisymm (le_trans hdrop (le_of_eq hrk0')) (hrk0 (k + 1))
            have hd2 : A * ‖x (k + 1) - x k‖ ^ 2 ≤ c * ‖e k‖ ^ 2 := by
              have hstep' := hstep k hk
              nlinarith [hstep', hrk0', hrk1']
            have hsq : Real.sqrt (c / A) * ‖e k‖ ≤ Real.sqrt (4 * c / A) * ‖e k‖ :=
              mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt hleCA) (norm_nonneg _)
            exact (hd_sqrt k hd2).trans (hsq.trans (by
              nlinarith [hc₃pos, hpos0, le_max_right (rk k ^ p - rk (k + 1) ^ p) 0,
                le_max_right (rk (k + 1) ^ p - rk k ^ p) 0]))
        · exact (hnonG k (lt_of_not_ge hG')).trans (by
            nlinarith [hc₃pos, hpos0, le_max_right (rk k ^ p - rk (k + 1) ^ p) 0,
              le_max_right (rk (k + 1) ^ p - rk k ^ p) 0])
    have hrise_val (k : ℕ) (hk : K₁ ≤ k) (hU_k : x k ∈ U) (hrklt : rk k < η)
        (hrise : rk k < rk (k + 1)) :
        rk (k + 1) ^ p - rk k ^ p ≤
          (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) +
            2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) * ‖e k‖ ^ (p / (1 - p)) := by
      have hriseb : (γ * β + 1) * (rk (k + 1) - rk k) ≤ c * ‖e k‖ ^ 2 := by
        have hE' := hstep k hk
        have hpos : 0 ≤ A * ‖x (k + 1) - x k‖ ^ 2 + B * ‖grad (x k)‖ ^ 2 :=
          add_nonneg (mul_nonneg hApos.le (sq_nonneg _)) (mul_nonneg hBpos.le (sq_nonneg _))
        have h1 : (γ * β + 1) * (f (x (k + 1)) - f (x k)) ≤ c * ‖e k‖ ^ 2 := by
          nlinarith [hE', hpos]
        have h1' : (γ * β + 1) * (rk (k + 1) - rk k) ≤ c * ‖e k‖ ^ 2 := by
          simpa [rk] using h1
        exact h1'
      by_cases hb : rk k < rk (k + 1) - rk k
      · -- case (b): rise > rk k
        have hrk2 : rk (k + 1) ≤ 2 * (rk (k + 1) - rk k) := by nlinarith [hb]
        have hmain : rk (k + 1) ≤ 2 * c / (γ * β + 1) * ‖e k‖ ^ 2 := by
          have h2 : (γ * β + 1) * rk (k + 1) ≤ 2 * c * ‖e k‖ ^ 2 := by
            nlinarith [hriseb, hrk2, hweight]
          have h2' : rk (k + 1) ≤ 2 * c * ‖e k‖ ^ 2 / (γ * β + 1) :=
            (le_div_iff₀ hweight).mpr (by simpa [mul_comm] using h2)
          simpa [div_mul_eq_mul_div] using h2'
        have hpow : rk (k + 1) ^ p ≤ (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) := by
          have h1 : rk (k + 1) ^ p ≤ (2 * c / (γ * β + 1) * ‖e k‖ ^ 2) ^ p :=
            Real.rpow_le_rpow (hrk0 (k + 1)) hmain (le_of_lt hp0)
          have h2 : (2 * c / (γ * β + 1) * ‖e k‖ ^ 2) ^ p =
              (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) := by
            rw [Real.mul_rpow (le_of_lt (by positivity : 0 < 2 * c / (γ * β + 1)))
              (sq_nonneg (‖e k‖))]
            have h3 : (‖e k‖ ^ 2) ^ p = ‖e k‖ ^ (2 * p) := by
              calc
                (‖e k‖ ^ 2) ^ p = (‖e k‖ ^ (2 : ℝ)) ^ p := by
                  congr 1
                  norm_num
                _ = ‖e k‖ ^ ((2 : ℝ) * p) := by
                  rw [Real.rpow_mul (norm_nonneg _)]
                _ = ‖e k‖ ^ (2 * p) := by
                  congr 1
            rw [h3]
          exact h1.trans_eq h2
        have hfinal' : rk (k + 1) ^ p - rk k ^ p ≤ (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) := by
          calc
            rk (k + 1) ^ p - rk k ^ p ≤ rk (k + 1) ^ p :=
              sub_le_self _ (Real.rpow_nonneg (hrk0 k) p)
            _ ≤ (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) := hpow
        exact hfinal'.trans (by
          have hB : 0 ≤ 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
              ‖e k‖ ^ (p / (1 - p)) := by positivity
          nlinarith [hB])
      · -- case (c): rise ≤ rk k
        have hrise_le : rk (k + 1) - rk k ≤ rk k := le_of_not_gt hb
        have hrk2 : rk (k + 1) ≤ 2 * rk k := by nlinarith [hrise_le]
        have hpow2 : rk (k + 1) ^ p ≤ 2 ^ p * rk k ^ p := by
          have h1 : rk (k + 1) ^ p ≤ (2 * rk k) ^ p :=
            Real.rpow_le_rpow (hrk0 (k + 1)) hrk2 (le_of_lt hp0)
          exact h1.trans_eq (by
            rw [Real.mul_rpow zero_le_two (hrk0 k)])
        have hstep2 : rk (k + 1) ^ p - rk k ^ p ≤ 2 ^ p * rk k ^ p := by
          calc
            rk (k + 1) ^ p - rk k ^ p ≤ rk (k + 1) ^ p :=
              sub_le_self _ (Real.rpow_nonneg (hrk0 k) p)
            _ ≤ 2 ^ p * rk k ^ p := hpow2
        have hrkpos' : 0 < rk k := lt_of_lt_of_le (sub_pos.mpr hrise) hrise_le
        have hkl := hkl_ineq' (x k) hU_k (by
          simpa [rk, hfbar_eq] using (sub_pos.mp hrkpos')) (by
          simpa [rk, hfbar_eq, add_comm] using (sub_lt_iff_lt_add.mp hrklt))
        have hkl' : 1 ≤ p * rk k ^ (p - 1) * ‖grad (x k)‖ := by
          simpa [rk, hfbar_eq] using hkl
        have hrk1mp : rk k ^ (1 - p) ≤ p * ‖grad (x k)‖ := by
          have hgpos : 0 < ‖grad (x k)‖ := by
            have hcoef : 0 < p * rk k ^ (p - 1) :=
              mul_pos hp0 (Real.rpow_pos_of_pos hrkpos' (p - 1))
            by_contra hnot
            have hg0 : ‖grad (x k)‖ = 0 := le_antisymm (le_of_not_gt hnot) (norm_nonneg _)
            have : (1 : ℝ) ≤ 0 := by simpa [hg0] using hkl'
            linarith
          have h1 : rk k ^ (1 - p) ≤ (p * rk k ^ (p - 1) * ‖grad (x k)‖) * rk k ^ (1 - p) := by
            simpa using mul_le_mul_of_nonneg_right hkl'
              (le_of_lt (Real.rpow_pos_of_pos hrkpos' (1 - p)))
          have h2 : (p * rk k ^ (p - 1) * ‖grad (x k)‖) * rk k ^ (1 - p) = p * ‖grad (x k)‖ := by
            have h3 : rk k ^ (p - 1) * rk k ^ (1 - p) = 1 := by
              rw [← Real.rpow_add hrkpos' (p - 1) (1 - p)]
              have hz : (p - 1) + (1 - p) = 0 := by ring
              rw [hz, Real.rpow_zero]
            calc
              (p * rk k ^ (p - 1) * ‖grad (x k)‖) * rk k ^ (1 - p) =
                  p * ‖grad (x k)‖ * (rk k ^ (p - 1) * rk k ^ (1 - p)) := by ring
              _ = p * ‖grad (x k)‖ * 1 := by rw [h3]
              _ = p * ‖grad (x k)‖ := by ring
          exact h1.trans_eq h2
        have hgB : ‖grad (x k)‖ ≤ Real.sqrt (c / B) * ‖e k‖ := by
          have hstep' := hstep k hk
          have hneg : (γ * β + 1) * (f (x k) - f (x (k + 1))) ≤ 0 := by
            have hle : rk k ≤ rk (k + 1) := le_of_lt hrise
            have h1 : (γ * β + 1) * (rk k - rk (k + 1)) ≤ 0 := by
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ γ * β + 1)
                (sub_nonpos.mpr hle)
            simpa [rk] using h1
          have hg2 : B * ‖grad (x k)‖ ^ 2 ≤ c * ‖e k‖ ^ 2 := by nlinarith [hstep', hneg]
          have h1 : ‖grad (x k)‖ ^ 2 ≤ c / B * ‖e k‖ ^ 2 := by
            have hg2' : ‖grad (x k)‖ ^ 2 * B ≤ c * ‖e k‖ ^ 2 := by
              simpa [mul_comm, mul_left_comm, mul_assoc] using hg2
            have hg2'' : ‖grad (x k)‖ ^ 2 ≤ (c * ‖e k‖ ^ 2) / B := (le_div_iff₀ hBpos).mpr hg2'
            simpa [div_mul_eq_mul_div] using hg2''
          have h2 : (Real.sqrt (c / B) * ‖e k‖) ^ 2 = c / B * ‖e k‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt (by positivity : 0 < c / B))]
          exact le_of_sq_le_sq (by simpa [h2] using h1)
            (by positivity : 0 ≤ Real.sqrt (c / B) * ‖e k‖)
        have hrk1mp' : rk k ^ (1 - p) ≤ p * Real.sqrt (c / B) * ‖e k‖ := by
          nlinarith [hrk1mp, hgB, hp0]
        have hq : 0 < p / (1 - p) := by positivity
        have hrew : (rk k ^ (1 - p)) ^ (p / (1 - p)) = rk k ^ p := by
          rw [← Real.rpow_mul (hrk0 k)]
          congr 1
          field_simp [h1mp.ne']
        have hrkp : rk k ^ p ≤ (p * Real.sqrt (c / B) * ‖e k‖) ^ (p / (1 - p)) := by
          have hpowle : (rk k ^ (1 - p)) ^ (p / (1 - p)) ≤
              (p * Real.sqrt (c / B) * ‖e k‖) ^ (p / (1 - p)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (hrk0 k) (1 - p)) hrk1mp' hq.le
          rwa [hrew] at hpowle
        have hsqrt : Real.sqrt (c / B) = Real.sqrt (2 * c / (β * h)) := by
          congr 1
          dsimp [B]
          field_simp [ne_of_gt hβh]
        have hstep3 : rk (k + 1) ^ p - rk k ^ p ≤
            2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) * ‖e k‖ ^ (p / (1 - p)) := by
          have h1 : 2 ^ p * rk k ^ p ≤ 2 ^ p * (p * Real.sqrt (c / B) * ‖e k‖) ^ (p / (1 - p)) :=
            mul_le_mul_of_nonneg_left hrkp (by positivity : 0 ≤ (2 : ℝ) ^ p)
          have h2 : (p * Real.sqrt (c / B) * ‖e k‖) ^ (p / (1 - p)) =
              (p * Real.sqrt (c / B)) ^ (p / (1 - p)) * ‖e k‖ ^ (p / (1 - p)) := by
            rw [Real.mul_rpow (by positivity : 0 ≤ p * Real.sqrt (c / B)) (norm_nonneg _)]
          calc
            rk (k + 1) ^ p - rk k ^ p ≤ 2 ^ p * rk k ^ p := hstep2
            _ ≤ 2 ^ p * (p * Real.sqrt (c / B) * ‖e k‖) ^ (p / (1 - p)) := h1
            _ = 2 ^ p * (p * Real.sqrt (c / B)) ^ (p / (1 - p)) * ‖e k‖ ^ (p / (1 - p)) := by
              rw [h2]
              ring
            _ = 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) * ‖e k‖ ^ (p / (1 - p)) := by
              rw [hsqrt]
        exact hstep3.trans (by
          have hA : 0 ≤ (2 * c / (γ * β + 1)) ^ p * ‖e k‖ ^ (2 * p) := by positivity
          nlinarith [hA])
    have hrise_sum (m n : ℕ) (hmK : K₁ ≤ m) (hmn : m ≤ n)
        (hU : ∀ k : ℕ, m ≤ k → k < n → x k ∈ U)
        (hrklt : ∀ k : ℕ, m ≤ k → k < n → rk k < η) :
        (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) ≤
          (2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
            2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
              (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p))) := by
      let A : ℝ := (2 * c / (γ * β + 1)) ^ p
      let B : ℝ := 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p))
      have hterm (k : ℕ) (hk : k ∈ Finset.Ico m n) :
          max (rk (k + 1) ^ p - rk k ^ p) 0 ≤ A * ‖e k‖ ^ (2 * p) + B * ‖e k‖ ^ (p / (1 - p)) := by
        have hk1 : K₁ ≤ k := le_trans hmK (Finset.mem_Ico.mp hk).1
        have hkn : k < n := (Finset.mem_Ico.mp hk).2
        have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
        by_cases hrise : rk k < rk (k + 1)
        · have h1 := hrise_val k hk1 (hU k hkm hkn) (hrklt k hkm hkn) hrise
          have hamono : rk k ^ p ≤ rk (k + 1) ^ p :=
            Real.rpow_le_rpow (hrk0 k) (le_of_lt hrise) (le_of_lt hp0)
          have hmax : max (rk (k + 1) ^ p - rk k ^ p) 0 = rk (k + 1) ^ p - rk k ^ p :=
            max_eq_left (sub_nonneg.mpr hamono)
          rw [hmax]
          simpa [A, B] using h1
        · have hamono : rk (k + 1) ^ p ≤ rk k ^ p :=
            Real.rpow_le_rpow (hrk0 (k + 1)) (le_of_not_gt hrise) (le_of_lt hp0)
          have hmax : max (rk (k + 1) ^ p - rk k ^ p) 0 = 0 := max_eq_right (sub_nonpos.mpr hamono)
          rw [hmax]
          have hA : 0 ≤ A * ‖e k‖ ^ (2 * p) := by
            dsimp [A]
            positivity
          have hB : 0 ≤ B * ‖e k‖ ^ (p / (1 - p)) := by
            dsimp [B]
            positivity
          nlinarith
      have hsum : (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) ≤
          ∑ k ∈ Finset.Ico m n, (A * ‖e k‖ ^ (2 * p) + B * ‖e k‖ ^ (p / (1 - p))) := by
        exact Finset.sum_le_sum hterm
      exact hsum.trans_eq (by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum])
    have htv (m n : ℕ) (hmn : m ≤ n) :
        (∑ k ∈ Finset.Ico m n, max (rk k ^ p - rk (k + 1) ^ p) 0) =
          (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) + (rk m ^ p - rk n ^ p) := by
      calc
        (∑ k ∈ Finset.Ico m n, max (rk k ^ p - rk (k + 1) ^ p) 0)
            = (∑ k ∈ Finset.Ico m n,
                ((rk k ^ p - rk (k + 1) ^ p) + max (rk (k + 1) ^ p - rk k ^ p) 0)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          have h := eq_max_sub_max_neg (rk k ^ p - rk (k + 1) ^ p)
          have hneg' : -(rk k ^ p - rk (k + 1) ^ p) = rk (k + 1) ^ p - rk k ^ p := by ring
          rw [hneg'] at h
          nlinarith [h]
        _ = (∑ k ∈ Finset.Ico m n, (rk k ^ p - rk (k + 1) ^ p)) +
            (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) := by
          rw [Finset.sum_add_distrib]
        _ = (rk m ^ p - rk n ^ p) + (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) := by
          have htel : (∑ k ∈ Finset.Ico m n, (rk k ^ p - rk (k + 1) ^ p)) = rk m ^ p - rk n ^ p := by
            calc
              (∑ k ∈ Finset.Ico m n, (rk k ^ p - rk (k + 1) ^ p)) =
                  -∑ k ∈ Finset.Ico m n, (rk (k + 1) ^ p - rk k ^ p) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl ?_
                intro k hk
                ring
              _ = -(rk n ^ p - rk m ^ p) := by
                rw [Finset.sum_Ico_sub (fun k => rk k ^ p) hmn]
              _ = rk m ^ p - rk n ^ p := by ring
          rw [htel]
        _ = (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) + (rk m ^ p - rk n ^ p) := by
          abel
    have hblock_bound (m n : ℕ) (hmK : K₁ ≤ m) (hmn : m ≤ n)
        (hU : ∀ k : ℕ, m ≤ k → k < n → x k ∈ U)
        (hrklt : ∀ k : ℕ, m ≤ k → k < n → rk k < η) :
        (∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖) ≤
          Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) + c₃ * (rk m ^ p - rk n ^ p) +
            2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
              2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
                (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p)))) := by
      have hptsum : (∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖) ≤
          (∑ k ∈ Finset.Ico m n,
            (Real.sqrt (4 * c / A) * ‖e k‖ + c₃ * max (rk k ^ p - rk (k + 1) ^ p) 0 +
              c₃ * max (rk (k + 1) ^ p - rk k ^ p) 0)) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        have hk1 : K₁ ≤ k := le_trans hmK (Finset.mem_Ico.mp hk).1
        have hk2 : k < n := (Finset.mem_Ico.mp hk).2
        have hk3 : m ≤ k := (Finset.mem_Ico.mp hk).1
        exact hpt k hk1 (hU k hk3 hk2) (hrklt k hk3 hk2)
      have hsplit : (∑ k ∈ Finset.Ico m n,
            (Real.sqrt (4 * c / A) * ‖e k‖ + c₃ * max (rk k ^ p - rk (k + 1) ^ p) 0 +
              c₃ * max (rk (k + 1) ^ p - rk k ^ p) 0)) =
          Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) +
            c₃ * (∑ k ∈ Finset.Ico m n, max (rk k ^ p - rk (k + 1) ^ p) 0) +
            c₃ * (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm, add_assoc]
      have hrise_sum' : (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) ≤
          (2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
            2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
              (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p))) :=
        hrise_sum m n hmK hmn hU hrklt
      calc
        (∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖)
            ≤ Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) +
                c₃ * (∑ k ∈ Finset.Ico m n, max (rk k ^ p - rk (k + 1) ^ p) 0) +
                c₃ * (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) := by
          rw [← hsplit]
          exact hptsum
        _ = Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) +
            c₃ * ((∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) + (rk m ^ p - rk n ^ p)) +
            c₃ * (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) := by
          rw [htv m n hmn]
        _ ≤ Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) + c₃ * (rk m ^ p - rk n ^ p) +
            2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
              2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
                (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p)))) := by
          have h1 : c₃ * (∑ k ∈ Finset.Ico m n, max (rk (k + 1) ^ p - rk k ^ p) 0) ≤
              c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
                2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
                  (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p)))) :=
            mul_le_mul_of_nonneg_left hrise_sum' (le_of_lt hc₃pos)
          nlinarith [h1, hc₃pos]
    -- eventual confinement of `x` in `U`:
    have hconf : ∃ K₂ : ℕ, ∀ k ≥ K₂, x k ∈ U := by
      obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.mp
        ((Metric.tendsto_nhds.mp hxφ) (ρ / 2) (by positivity : 0 < ρ / 2))
      by_contra hnot
      push Not at hnot
      have hexit : ∀ K₂ : ℕ, ∃ k ≥ K₂, ρ ≤ dist (x k) xbar := by
        intro K₂
        obtain ⟨k, hk, hxU⟩ := hnot K₂
        refine ⟨k, hk, ?_⟩
        have hmem : x k ∉ Metric.ball xbar ρ := by
          intro hmem'
          exact hxU (hball hmem')
        exact le_of_not_gt (by
          intro hlt
          exact hmem (Metric.mem_ball.mpr hlt))
      have hδ8 : 0 < ρ / 8 := by positivity
      obtain ⟨M₁, hM₁⟩ := ht_scale (ρ / 8) hδ8 (Real.sqrt (4 * c / A)) (le_of_lt hTpos)
        (fun k => norm_nonneg _)
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖) he)
      obtain ⟨M₂, hM₂⟩ := ht_rkp (ρ / (8 * c₃)) (by positivity : 0 < ρ / (8 * c₃))
      have hT2m (m : ℕ) (hm : M₂ ≤ m) : c₃ * (rk m) ^ p < ρ / 8 := by
        have hmain : c₃ * (rk m) ^ p < c₃ * (ρ / (8 * c₃)) :=
          mul_lt_mul_of_pos_left (hM₂ m hm) hc₃pos
        have heq : c₃ * (ρ / (8 * c₃)) = ρ / 8 := by
          field_simp [hc₃pos.ne']
        simpa [heq] using hmain
      obtain ⟨M₃, hM₃⟩ := ht_scale (ρ / 8) hδ8 (2 * c₃ * (2 * c / (γ * β + 1)) ^ p)
        (by positivity : 0 ≤ 2 * c₃ * (2 * c / (γ * β + 1)) ^ p)
        (fun k => Real.rpow_nonneg (norm_nonneg _) (2 * p))
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖ ^ (2 * p)) hsum2p)
      obtain ⟨M₄, hM₄⟩ := ht_scale (ρ / 8) hδ8 (2 * c₃ * 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)))
        (by positivity : 0 ≤ 2 * c₃ * 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)))
        (fun k => Real.rpow_nonneg (norm_nonneg _) (p / (1 - p)))
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖ ^ (p / (1 - p))) hsumpp)
      obtain ⟨Kη, hKη⟩ := Filter.eventually_atTop.mp
        (hrk_tendsto.eventually_lt_const (by simpa using hη))
      let Mmax : ℕ := max M₁ (max M₂ (max M₃ M₄))
      let j₀' : ℕ := max j₀ (max K₁ (max Kη Mmax))
      let m₀ : ℕ := φ j₀'
      have hM₁j : M₁ ≤ j₀' := by
        dsimp [j₀']
        exact le_trans (le_max_left M₁ (max M₂ (max M₃ M₄)))
          (le_trans (le_max_of_le_right (le_max_right Kη Mmax))
            (le_max_right j₀ (max K₁ (max Kη Mmax))))
      have hM₂j : M₂ ≤ j₀' := by
        dsimp [j₀', Mmax]
        omega
      have hM₃j : M₃ ≤ j₀' := by
        dsimp [j₀', Mmax]
        omega
      have hM₄j : M₄ ≤ j₀' := by
        dsimp [j₀', Mmax]
        omega
      have hKηj : Kη ≤ j₀' := by
        dsimp [j₀']
        exact le_trans (le_max_left Kη Mmax)
          (le_trans (le_max_right K₁ (max Kη Mmax))
            (le_max_right j₀ (max K₁ (max Kη Mmax))))
      have hK₁j : K₁ ≤ j₀' := by
        dsimp [j₀']
        exact le_trans (le_max_left K₁ (max Kη Mmax))
          (le_max_right j₀ (max K₁ (max Kη Mmax)))
      have hj₀j : j₀ ≤ j₀' := by
        dsimp [j₀']
        exact le_max_left j₀ (max K₁ (max Kη Mmax))
      have hm₀ (i : ℕ) (hi : i ≤ j₀') : i ≤ m₀ := le_trans hi (hφ.id_le j₀')
      have hdm₀ : dist (x m₀) xbar < ρ / 2 := hj₀ j₀' hj₀j
      let P : ℕ → Prop := fun t => m₀ + 1 ≤ t ∧ ρ ≤ dist (x t) xbar
      have hPnon : ∃ t, P t := hexit (m₀ + 1)
      let t₀ : ℕ := Nat.find hPnon
      have ht₀ : P t₀ := Nat.find_spec hPnon
      have hconf_loc (k : ℕ) (hk₀ : m₀ ≤ k) (hkt : k < t₀) : dist (x k) xbar < ρ := by
        by_cases hk₀' : k = m₀
        · subst hk₀'
          exact lt_trans hdm₀ (by linarith : ρ / 2 < ρ)
        · have hk1 : m₀ + 1 ≤ k := by omega
          have hnotP : ¬P k := by
            intro hp
            have ht₀le : t₀ ≤ k := Nat.find_min' hPnon hp
            omega
          have hnotρ : ¬ρ ≤ dist (x k) xbar := by
            intro hρle
            exact hnotP ⟨hk1, hρle⟩
          exact lt_of_not_ge hnotρ
      have hU_loc (k : ℕ) (hk₀ : m₀ ≤ k) (hkt : k < t₀) : x k ∈ U :=
        hball (Metric.mem_ball.mpr (hconf_loc k hk₀ hkt))
      have hη_loc (k : ℕ) (hk₀ : m₀ ≤ k) (hkt : k < t₀) : rk k < η := by
        have hkη : Kη ≤ k := le_trans (hm₀ Kη hKηj) hk₀
        simpa [rk] using hKη k hkη
      have hbb := hblock_bound m₀ t₀ (hm₀ K₁ hK₁j) (le_trans (by omega : m₀ ≤ m₀ + 1) ht₀.1)
        hU_loc hη_loc
      have hT1 : Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖) < ρ / 8 :=
        hM₁ m₀ t₀ (hm₀ M₁ hM₁j) (le_trans (by omega : m₀ ≤ m₀ + 1) ht₀.1)
      have hT2 : c₃ * (rk m₀ ^ p - rk t₀ ^ p) ≤ c₃ * (rk m₀) ^ p := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (hrk0 t₀) p)) (le_of_lt hc₃pos)
      have hT2' : c₃ * (rk m₀) ^ p < ρ / 8 := hT2m m₀ (hm₀ M₂ hM₂j)
      have hT3 : 2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖ ^ (2 * p))) <
          ρ / 8 := by
        simpa [mul_assoc] using
          (hM₃ m₀ t₀ (hm₀ M₃ hM₃j) (le_trans (by omega : m₀ ≤ m₀ + 1) ht₀.1))
      have hT4 : 2 * c₃ * (2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
          (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖ ^ (p / (1 - p)))) < ρ / 8 := by
        simpa [mul_assoc] using
          (hM₄ m₀ t₀ (hm₀ M₄ hM₄j) (le_trans (by omega : m₀ ≤ m₀ + 1) ht₀.1))
      have hbb' : (∑ k ∈ Finset.Ico m₀ t₀, ‖x (k + 1) - x k‖) < ρ / 2 := by
        have hR : Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖) +
            c₃ * (rk m₀ ^ p - rk t₀ ^ p) +
            2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖ ^ (2 * p)) +
              2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
                (∑ k ∈ Finset.Ico m₀ t₀, ‖e k‖ ^ (p / (1 - p)))) < ρ / 2 := by
          nlinarith [hT1, hT2, hT2', hT3, hT4]
        exact lt_of_le_of_lt hbb hR
      have hdist_le : ‖x m₀ - x t₀‖ ≤ ∑ k ∈ Finset.Ico m₀ t₀, ‖x (k + 1) - x k‖ := by
        have htel' : x t₀ - x m₀ = ∑ k ∈ Finset.Ico m₀ t₀, (x (k + 1) - x k) :=
          (Finset.sum_Ico_sub x (le_trans (by omega : m₀ ≤ m₀ + 1) ht₀.1)).symm
        calc
          ‖x m₀ - x t₀‖ = ‖x t₀ - x m₀‖ := by rw [← neg_sub, norm_neg]
          _ = ‖∑ k ∈ Finset.Ico m₀ t₀, (x (k + 1) - x k)‖ := by rw [htel']
          _ ≤ ∑ k ∈ Finset.Ico m₀ t₀, ‖x (k + 1) - x k‖ := norm_sum_le _ _
      have htri : dist (x t₀) xbar ≤ dist (x t₀) (x m₀) + dist (x m₀) xbar :=
        dist_triangle (x t₀) (x m₀) xbar
      have hρle' : ρ ≤ dist (x t₀) (x m₀) + dist (x m₀) xbar := le_trans ht₀.2 htri
      have hd₀ : ρ / 2 ≤ dist (x t₀) (x m₀) := by
        nlinarith [hρle', hdm₀]
      have hd₀' : ρ / 2 ≤ ‖x m₀ - x t₀‖ := by
        rw [← neg_sub, norm_neg]
        simpa [dist_eq_norm] using hd₀
      have hlt : ρ / 2 < ρ / 2 := lt_of_le_of_lt hd₀' (lt_of_le_of_lt hdist_le hbb')
      linarith
    -- eventual block bound:
    have hblock_ε (δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
        (∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖) < δ := by
      obtain ⟨Kη, hKη⟩ := Filter.eventually_atTop.mp
        (hrk_tendsto.eventually_lt_const (by simpa using hη))
      obtain ⟨K₂, hK₂⟩ := hconf
      have hδ4 : 0 < δ / 4 := by positivity
      obtain ⟨M₁, hM₁⟩ := ht_scale (δ / 4) hδ4 (Real.sqrt (4 * c / A)) (le_of_lt hTpos)
        (fun k => norm_nonneg _)
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖) he)
      obtain ⟨M₂, hM₂⟩ := ht_rkp (δ / (4 * c₃)) (by positivity : 0 < δ / (4 * c₃))
      have hT2m (m : ℕ) (hm : M₂ ≤ m) : c₃ * (rk m) ^ p < δ / 4 := by
        have hmain : c₃ * (rk m) ^ p < c₃ * (δ / (4 * c₃)) :=
          mul_lt_mul_of_pos_left (hM₂ m hm) hc₃pos
        have heq : c₃ * (δ / (4 * c₃)) = δ / 4 := by
          field_simp [hc₃pos.ne']
        simpa [heq] using hmain
      obtain ⟨M₃, hM₃⟩ := ht_scale (δ / 4) hδ4 (2 * c₃ * (2 * c / (γ * β + 1)) ^ p)
        (by positivity : 0 ≤ 2 * c₃ * (2 * c / (γ * β + 1)) ^ p)
        (fun k => Real.rpow_nonneg (norm_nonneg _) (2 * p))
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖ ^ (2 * p)) hsum2p)
      obtain ⟨M₄, hM₄⟩ := ht_scale (δ / 4) hδ4 (2 * c₃ * 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)))
        (by positivity : 0 ≤ 2 * c₃ * 2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)))
        (fun k => Real.rpow_nonneg (norm_nonneg _) (p / (1 - p)))
        (fun δ' hδ' => ht_Ico δ' hδ' (f := fun k => ‖e k‖ ^ (p / (1 - p))) hsumpp)
      let M : ℕ := max K₁ (max K₂ (max Kη (max M₁ (max M₂ (max M₃ M₄)))))
      have hK₁M : K₁ ≤ M := le_max_left K₁ (max K₂ (max Kη (max M₁ (max M₂ (max M₃ M₄)))))
      have hK₂M : K₂ ≤ M :=
        le_trans (le_max_left K₂ (max Kη (max M₁ (max M₂ (max M₃ M₄))))) (le_max_right K₁ _)
      have hKηM : Kη ≤ M :=
        le_trans (le_max_left Kη (max M₁ (max M₂ (max M₃ M₄))))
          (le_trans (le_max_right K₂ (max Kη (max M₁ (max M₂ (max M₃ M₄))))) (le_max_right K₁ _))
      have hM₁M : M₁ ≤ M :=
        le_trans (le_max_left M₁ (max M₂ (max M₃ M₄)))
          (le_trans (le_max_right Kη (max M₁ (max M₂ (max M₃ M₄))))
            (le_trans (le_max_right K₂ (max Kη (max M₁ (max M₂ (max M₃ M₄)))))
              (le_max_right K₁ _)))
      have hM₂M : M₂ ≤ M := by
        dsimp [M]
        omega
      have hM₃M : M₃ ≤ M := by
        dsimp [M]
        omega
      have hM₄M : M₄ ≤ M := by
        dsimp [M]
        omega
      refine ⟨M, ?_⟩
      intro m n hmM hmn
      have hmK : K₁ ≤ m := le_trans hK₁M hmM
      have hbb := hblock_bound m n hmK hmn
        (fun k hk hkn => hK₂ k (le_trans (le_trans hK₂M hmM) hk))
        (fun k hk hkn => by
          have hkη : Kη ≤ k := le_trans (le_trans hKηM hmM) hk
          simpa [rk] using hKη k hkη)
      have hT1 : Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) < δ / 4 :=
        hM₁ m n (le_trans hM₁M hmM) hmn
      have hT2' : c₃ * (rk m ^ p - rk n ^ p) ≤ c₃ * (rk m) ^ p := by
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg (hrk0 n) p)) (le_of_lt hc₃pos)
      have hT2 : c₃ * (rk m) ^ p < δ / 4 := hT2m m (le_trans hM₂M hmM)
      have hT3 : 2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p))) <
          δ / 4 := by
        simpa [mul_assoc] using (hM₃ m n (le_trans hM₃M hmM) hmn)
      have hT4 : 2 * c₃ * (2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
          (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p)))) < δ / 4 := by
        simpa [mul_assoc] using (hM₄ m n (le_trans hM₄M hmM) hmn)
      have hR : Real.sqrt (4 * c / A) * (∑ k ∈ Finset.Ico m n, ‖e k‖) +
          c₃ * (rk m ^ p - rk n ^ p) +
          2 * c₃ * ((2 * c / (γ * β + 1)) ^ p * (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (2 * p)) +
            2 ^ p * (p * Real.sqrt (2 * c / (β * h))) ^ (p / (1 - p)) *
              (∑ k ∈ Finset.Ico m n, ‖e k‖ ^ (p / (1 - p)))) < δ := by
        nlinarith [hT1, hT2', hT2, hT3, hT4]
      exact lt_of_le_of_lt hbb hR
    have hxcauchy : CauchySeq x := by
      refine Metric.cauchySeq_iff.mpr ?_
      intro ε hε
      obtain ⟨M, hM⟩ := hblock_ε ε hε
      refine ⟨M, ?_⟩
      intro n hn m hm
      by_cases hnm : n ≤ m
      · have h1 : ‖x m - x n‖ ≤ ∑ k ∈ Finset.Ico n m, ‖x (k + 1) - x k‖ := by
          have htel' : x m - x n = ∑ k ∈ Finset.Ico n m, (x (k + 1) - x k) :=
            (Finset.sum_Ico_sub x hnm).symm
          rw [htel']
          exact norm_sum_le _ _
        have h2 : ‖x n - x m‖ = ‖x m - x n‖ := by rw [← neg_sub, norm_neg]
        have hsum : (∑ k ∈ Finset.Ico n m, ‖x (k + 1) - x k‖) < ε := hM n m hn hnm
        calc
          dist (x n) (x m) = ‖x n - x m‖ := dist_eq_norm _ _
          _ = ‖x m - x n‖ := h2
          _ ≤ ∑ k ∈ Finset.Ico n m, ‖x (k + 1) - x k‖ := h1
          _ < ε := hsum
      · have hmn' : m ≤ n := le_of_lt (lt_of_not_ge hnm)
        have h1 : ‖x n - x m‖ ≤ ∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖ := by
          have htel' : x n - x m = ∑ k ∈ Finset.Ico m n, (x (k + 1) - x k) :=
            (Finset.sum_Ico_sub x hmn').symm
          rw [htel']
          exact norm_sum_le _ _
        have hsum : (∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖) < ε := hM m n hm hmn'
        calc
          dist (x n) (x m) = ‖x n - x m‖ := dist_eq_norm _ _
          _ ≤ ∑ k ∈ Finset.Ico m n, ‖x (k + 1) - x k‖ := h1
          _ < ε := hsum
    obtain ⟨xLim, hxlim⟩ := cauchySeq_tendsto_of_complete hxcauchy
    have hgrad0 : grad xLim = 0 := hgrad_of_seq (fun k => k) tendsto_id hxlim
    exact ⟨xLim, hxlim, hgrad0⟩
