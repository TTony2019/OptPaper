import Mathlib.Tactic
import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_def_1
import Foundation.Analysis.ExtendedRealFunctions
import Foundation.Convex.WeakClosed
import Foundation.Hilbert.WeakConvergence

namespace AttouchSvaiter2011

open Filter Topology
open ERealFunction
open scoped InnerProductSpace

private theorem tendsto_norm_of_summable_norm_sq_local
    {H : Type*} [NormedAddCommGroup H] {q : ℕ → H}
    (hs : Summable (fun n => ‖q n‖ ^ 2)) :
    Tendsto (fun n => ‖q n‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n => ‖q n‖ ^ 2) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def] at hsqrt
  simpa only [Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- A nonnegative sequence with summable positive increments has a limit. -/
private theorem tendsto_of_nonneg_succ_le_add_summable_local
    {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : Summable b)
    (hb0 : ∀ n, 0 ≤ b n) (hsucc : ∀ n, a (n + 1) ≤ a n + b n) :
    ∃ L, Tendsto a atTop (𝓝 L) := by
  let t : ℕ → ℝ := fun n => ∑' k, b (k + n)
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_sum_nat_add b
  have htrec : ∀ n, t n = b n + t (n + 1) := by
    intro n
    have hs := ((summable_nat_add_iff n).2 hb).sum_add_tsum_nat_add 1
    dsimp [t]
    convert hs.symm using 1; simp [Nat.add_comm]
    apply tsum_congr
    intro i
    congr 1
    omega
  have hanti : Antitone (fun n => a n + t n) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [htrec n]
    linarith [hsucc n]
  have hbelow : BddBelow (Set.range (fun n => a n + t n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg (ha n) (tsum_nonneg fun i => hb0 (i + n))
  have hconv := tendsto_atTop_ciInf hanti hbelow
  refine ⟨(⨅ n, a n + t n), ?_⟩
  have hadd : Tendsto (fun n => a n + t n) atTop
      (𝓝 ((⨅ n, a n + t n) + 0)) := by
    simpa using hconv
  simpa using hadd.sub ht0

private theorem convex_lowerLevelSet_of_epigraph_convex_local
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (hconv : Convex ℝ (ERealFunction.epigraph f)) (r : ℝ) :
    Convex ℝ (ERealFunction.lowerLevelSet f r) := by
  intro a ha b hb u v hu hv huv
  have ha' : (a, r) ∈ ERealFunction.epigraph f := ha
  have hb' : (b, r) ∈ ERealFunction.epigraph f := hb
  have hab := hconv ha' hb' hu hv huv
  rw [ERealFunction.mem_epigraph_iff] at hab
  change f (u • a + v • b) ≤ ((u * r + v * r : ℝ) : EReal) at hab
  rw [ERealFunction.mem_lowerLevelSet_iff]
  calc
    f (u • a + v • b) ≤ ((u * r + v * r : ℝ) : EReal) := hab
    _ = (r : EReal) := by
      congr 1
      calc
        u * r + v * r = (u + v) * r := by ring
        _ = 1 * r := by rw [huv]
        _ = r := one_mul _

/-- External inexact proximal-point convergence theorem. -/
theorem inexact_proximal_point_convergence_with_summable_errors
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (x e : ℕ → H) (hf : ERealFunction.IsProper f)
    (hconvex : Convex ℝ (ERealFunction.epigraph f)) (hlsc : LowerSemicontinuous f)
    (hmin : Set.Nonempty {y | ∀ z, f y ≤ f z}) (lam : ℝ) (hlam : 0 < lam)
    (he : Summable (fun n => ‖e n‖))
    (hprox : ∀ n, ∃ g : H, g ∈ subdifferential f (x (n + 1)) ∧
      g + lam • (x (n + 1) - x n) = e n) :
    ∃ xbar, (∀ z, f xbar ≤ f z) ∧ Tendsto (fun n => toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xbar)) := by
  rcases hmin with ⟨p, hp⟩
  choose g hg hres using hprox
  have hsupport : ∀ n, f p ≥ f (x (n + 1)) + (inner ℝ (g n) (p - x (n + 1)) : EReal) := by
    intro n
    have hs : f (x (n + 1)) + (inner ℝ (g n) (p - x (n + 1)) : EReal) ≤ f p := by
      simpa [real_inner_comm, add_comm] using (hg n) p
    exact hs
  have hpoint_in_dom : ∀ n, x (n + 1) ∈ ERealFunction.dom f := by
    intro n
    rw [ERealFunction.mem_dom_iff]
    by_contra htop
    have htop' : f (x (n + 1)) = ⊤ := top_unique (not_lt.mp htop)
    rcases hf.2 with ⟨w, hw⟩
    have hbad : f (x (n + 1)) + (inner ℝ (g n) (w - x (n + 1)) : EReal) ≤ f w := by
      simpa [real_inner_comm, add_comm] using (hg n) w
    rw [htop', EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hbad
    exact (not_le_of_gt ((ERealFunction.mem_dom_iff f w).mp hw)) hbad
  have hinner_nonpos : ∀ n, inner ℝ (g n) (p - x (n + 1)) ≤ 0 := by
    intro n
    have hle : f (x (n + 1)) + (inner ℝ (g n) (p - x (n + 1)) : EReal) ≤
        f (x (n + 1)) := (hsupport n).trans (hp _)
    have htop : f (x (n + 1)) ≠ ⊤ :=
      ne_of_lt ((ERealFunction.mem_dom_iff f (x (n + 1))).mp (hpoint_in_dom n))
    have hbot : f (x (n + 1)) ≠ ⊥ := hf.1 _
    rw [← EReal.coe_toReal htop hbot] at hle
    have hcoe : (inner ℝ (g n) (p - x (n + 1)) : EReal) ≤ 0 := by
      apply ((EReal.addLECancellable_coe ((f (x (n + 1))).toReal)).add_le_add_iff_left).mp
      simpa using hle
    exact EReal.coe_le_coe_iff.mp (by simpa using hcoe)
  have hinner_nonpos_min : ∀ z, (∀ w, f z ≤ f w) → ∀ n,
      inner ℝ (g n) (z - x (n + 1)) ≤ 0 := by
    intro z hz n
    have hsubz : f (x (n + 1)) + (inner ℝ (g n) (z - x (n + 1)) : EReal) ≤ f z := by
      simpa [real_inner_comm, add_comm] using (hg n) z
    have hle : f (x (n + 1)) + (inner ℝ (g n) (z - x (n + 1)) : EReal) ≤
        f (x (n + 1)) := hsubz.trans (hz _)
    have htop : f (x (n + 1)) ≠ ⊤ :=
      ne_of_lt ((ERealFunction.mem_dom_iff f (x (n + 1))).mp (hpoint_in_dom n))
    have hbot : f (x (n + 1)) ≠ ⊥ := hf.1 _
    rw [← EReal.coe_toReal htop hbot] at hle
    have hcoe : (inner ℝ (g n) (z - x (n + 1)) : EReal) ≤ 0 := by
      apply ((EReal.addLECancellable_coe ((f (x (n + 1))).toReal)).add_le_add_iff_left).mp
      simpa using hle
    exact EReal.coe_le_coe_iff.mp (by simpa using hcoe)
  have hfejer : ∀ z, (∀ w, f z ≤ f w) → ∀ n,
      ‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 ≤
        ‖x n - z‖ ^ 2 + (2 / lam) * inner ℝ (e n) (x (n + 1) - z) := by
    intro z hz n
    have hg' : g n = e n - lam • (x (n + 1) - x n) :=
      eq_sub_of_add_eq (hres n)
    have hi := hinner_nonpos_min z hz n
    rw [hg', inner_sub_left, real_inner_smul_left] at hi
    have hpol : 2 * inner ℝ (x (n + 1) - x n) (x (n + 1) - z) =
        ‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 - ‖x n - z‖ ^ 2 := by
      have h := norm_sub_sq_real (x (n + 1) - z) (x (n + 1) - x n)
      have hab : (x (n + 1) - z) - (x (n + 1) - x n) = x n - z := by abel
      rw [hab] at h
      have hcomm : inner ℝ (x (n + 1) - x n) (x (n + 1) - z) =
          inner ℝ (x (n + 1) - z) (x (n + 1) - x n) := real_inner_comm _ _
      linarith [h, hcomm]
    have hsigne : inner ℝ (e n) (z - x (n + 1)) =
        -inner ℝ (e n) (x (n + 1) - z) := by
      rw [show z - x (n + 1) = -(x (n + 1) - z) by abel, inner_neg_right]
    have hsignd : inner ℝ (x (n + 1) - x n) (z - x (n + 1)) =
        -inner ℝ (x (n + 1) - x n) (x (n + 1) - z) := by
      rw [show z - x (n + 1) = -(x (n + 1) - z) by abel, inner_neg_right]
    rw [hsigne, hsignd] at hi
    have hmul : lam * (‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2) ≤
        lam * ‖x n - z‖ ^ 2 + 2 * inner ℝ (e n) (x (n + 1) - z) := by
      nlinarith [hpol]
    calc
      ‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 =
          (lam * (‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2)) / lam := by
            field_simp
      _ ≤ (lam * ‖x n - z‖ ^ 2 + 2 * inner ℝ (e n) (x (n + 1) - z)) / lam :=
        div_le_div_of_nonneg_right hmul hlam.le
      _ = ‖x n - z‖ ^ 2 + (2 / lam) * inner ℝ (e n) (x (n + 1) - z) := by
        field_simp
  have hdist : ∀ z, (∀ w, f z ≤ f w) → ∃ L : ℝ,
      Tendsto (fun n => ‖x n - z‖) atTop (𝓝 L) := by
    intro z hz
    let c : ℝ := 2 / lam
    have hc0 : 0 ≤ c := by
      dsimp [c]
      positivity
    have hrec : ∀ n, ‖x (n + 1) - z‖ ≤ ‖x n - z‖ + c * ‖e n‖ := by
      intro n
      have hf := hfejer z hz n
      have hf' : ‖x (n + 1) - z‖ ^ 2 + ‖x (n + 1) - x n‖ ^ 2 ≤
          ‖x n - z‖ ^ 2 + c * inner ℝ (e n) (x (n + 1) - z) := by
        simpa [c] using hf
      have hin : inner ℝ (e n) (x (n + 1) - z) ≤ ‖e n‖ * ‖x (n + 1) - z‖ :=
        real_inner_le_norm _ _
      have hcin : c * inner ℝ (e n) (x (n + 1) - z) ≤
          c * (‖e n‖ * ‖x (n + 1) - z‖) :=
        mul_le_mul_of_nonneg_left hin hc0
      have hsq : ‖x (n + 1) - z‖ ^ 2 ≤
          ‖x n - z‖ ^ 2 + c * ‖e n‖ * ‖x (n + 1) - z‖ := by
        nlinarith [hf']
      nlinarith [sq_nonneg (‖x (n + 1) - z‖ - ‖x n - z‖),
        norm_nonneg (x (n + 1) - z), norm_nonneg (x n - z),
        mul_nonneg hc0 (norm_nonneg (e n))]
    have hsum : Summable (fun n => c * ‖e n‖) := by
      exact he.mul_left c
    exact tendsto_of_nonneg_succ_le_add_summable_local
      (fun n => norm_nonneg _) hsum (fun n => mul_nonneg hc0 (norm_nonneg _)) hrec
  have hbound : Bornology.IsBounded (Set.range x) :=
    bounded_range_of_convergent_distance_to_point (hdist p hp)
  rcases isBounded_iff_forall_norm_le.mp hbound with ⟨B, hB⟩
  let M : ℝ := B + ‖p‖
  have hB0 : 0 ≤ B := (norm_nonneg (x 0)).trans (hB _ (Set.mem_range_self _))
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact add_nonneg hB0 (norm_nonneg _)
  have hMp : ∀ n, ‖x (n + 1) - p‖ ≤ M := by
    intro n
    calc
      ‖x (n + 1) - p‖ ≤ ‖x (n + 1)‖ + ‖p‖ := norm_sub_le _ _
      _ ≤ B + ‖p‖ := add_le_add (hB _ (Set.mem_range_self _)) le_rfl
      _ = M := rfl
  let c : ℝ := 2 / lam
  have hc0 : 0 ≤ c := by
    dsimp [c]
    positivity
  have herr_sum : Summable (fun n => c * ‖e n‖ * M) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (he.mul_left (c * M))
  have herr0 : ∀ n, 0 ≤ c * ‖e n‖ * M := by
    intro n
    exact mul_nonneg (mul_nonneg hc0 (norm_nonneg _)) hM0
  have hstep_sq_sum : Summable (fun n => ‖x (n + 1) - x n‖ ^ 2) := by
    refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2 +
      ∑' n, c * ‖e n‖ * M) (fun n => sq_nonneg _) ?_
    intro N
    have hfinite : ∀ N, (∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2) +
        ‖x N - p‖ ^ 2 ≤ ‖x 0 - p‖ ^ 2 +
          ∑ n ∈ Finset.range N, c * ‖e n‖ * M := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hf := hfejer p hp N
        have hf' : ‖x (N + 1) - p‖ ^ 2 + ‖x (N + 1) - x N‖ ^ 2 ≤
            ‖x N - p‖ ^ 2 + c * inner ℝ (e N) (x (N + 1) - p) := by
          simpa [c] using hf
        have hin : inner ℝ (e N) (x (N + 1) - p) ≤ ‖e N‖ * ‖x (N + 1) - p‖ :=
          real_inner_le_norm _ _
        have heM : c * inner ℝ (e N) (x (N + 1) - p) ≤ c * ‖e N‖ * M := by
          calc
            c * inner ℝ (e N) (x (N + 1) - p) ≤ c * (‖e N‖ * ‖x (N + 1) - p‖) :=
              mul_le_mul_of_nonneg_left hin hc0
            _ ≤ c * (‖e N‖ * M) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hMp N) (norm_nonneg _)) hc0
            _ = c * ‖e N‖ * M := by ring
        nlinarith
    calc
      ∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2 ≤
          (∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2) + ‖x N - p‖ ^ 2 := by
            linarith [sq_nonneg (‖x N - p‖)]
      _ ≤ ‖x 0 - p‖ ^ 2 + ∑ n ∈ Finset.range N, c * ‖e n‖ * M := hfinite N
      _ ≤ ‖x 0 - p‖ ^ 2 + ∑' n, c * ‖e n‖ * M := by
        gcongr
        exact herr_sum.sum_le_tsum _ fun i _ => herr0 i
  have hstep0 : Tendsto (fun n => ‖x (n + 1) - x n‖) atTop (𝓝 0) :=
    tendsto_norm_of_summable_norm_sq_local hstep_sq_sum
  have hp_bot : f p ≠ ⊥ := hf.1 p
  rcases hf.2 with ⟨u, hu⟩
  have hp_lt_top : f p < ⊤ := lt_of_le_of_lt (hp u)
    ((ERealFunction.mem_dom_iff f u).mp hu)
  have hp_top : f p ≠ ⊤ := ne_of_lt hp_lt_top
  have hg_eq (n : ℕ) : g n = e n - lam • (x (n + 1) - x n) :=
    eq_sub_of_add_eq (hres n)
  have hg0 : Tendsto g atTop (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).2
    apply squeeze_zero (fun n => norm_nonneg _)
    · intro n
      calc
        ‖g n‖ = ‖e n - lam • (x (n + 1) - x n)‖ := by rw [hg_eq n]
        _ ≤ ‖e n‖ + ‖lam • (x (n + 1) - x n)‖ := norm_sub_le _ _
        _ = ‖e n‖ + |lam| * ‖x (n + 1) - x n‖ := by
          rw [norm_smul, Real.norm_eq_abs]
    · have he0 : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := he.tendsto_atTop_zero
      have hs0 : Tendsto (fun n => |lam| * ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
        simpa using hstep0.const_mul |lam|
      simpa using he0.add hs0
  have hcluster : ∀ z : H,
      IsSequentialClusterPt (fun n => toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) →
        ∀ w, f z ≤ f w := by
    intro z hz
    rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    have hg_sub : Tendsto (fun k => g (φ k)) atTop (𝓝 0) := hg0.comp hφ.tendsto_atTop
    have hstep_sub : Tendsto (fun k => ‖x (φ k + 1) - x (φ k)‖) atTop (𝓝 0) :=
      hstep0.comp hφ.tendsto_atTop
    have hshiftweak : Tendsto (fun k => toWeakSpace ℝ H (x (φ k + 1))) atTop
        (𝓝 (toWeakSpace ℝ H z)) := by
      apply (weakConvergence_iff_forall_tendsto_inner_right _ _).2
      intro v
      have hbase := (weakConvergence_iff_forall_tendsto_inner_right _ _).1 hφweak v
      have hinc : Tendsto (fun k => inner ℝ (x (φ k + 1) - x (φ k)) v) atTop (𝓝 0) := by
        apply (tendsto_zero_iff_norm_tendsto_zero).2
        apply squeeze_zero (fun k => norm_nonneg _)
        · intro k
          simpa only [Real.norm_eq_abs] using
            (norm_inner_le_norm (𝕜 := ℝ) (x (φ k + 1) - x (φ k)) v)
        · simpa using hstep_sub.mul_const ‖v‖
      have hfun : (fun k => inner ℝ (x (φ k + 1)) v) =
          fun k => inner ℝ (x (φ k)) v + inner ℝ (x (φ k + 1) - x (φ k)) v := by
        funext k
        calc
          inner ℝ (x (φ k + 1)) v =
              inner ℝ (x (φ k) + (x (φ k + 1) - x (φ k))) v := by congr 1; abel
          _ = inner ℝ (x (φ k)) v + inner ℝ (x (φ k + 1) - x (φ k)) v :=
            inner_add_left _ _ _
      rw [hfun]
      simpa using hbase.add hinc
    have hinner0 : Tendsto
        (fun k => inner ℝ (g (φ k)) (p - x (φ k + 1))) atTop (𝓝 0) := by
      apply (tendsto_zero_iff_norm_tendsto_zero).2
      apply squeeze_zero (fun k => norm_nonneg _)
      · intro k
        calc
          ‖inner ℝ (g (φ k)) (p - x (φ k + 1))‖ ≤
              ‖g (φ k)‖ * ‖p - x (φ k + 1)‖ := norm_inner_le_norm _ _
          _ = ‖g (φ k)‖ * ‖x (φ k + 1) - p‖ := by rw [norm_sub_rev]
          _ ≤ ‖g (φ k)‖ * M := mul_le_mul_of_nonneg_left (hMp (φ k)) (norm_nonneg _)
      · have : Tendsto (fun k => ‖g (φ k)‖) atTop (𝓝 0) :=
          (tendsto_zero_iff_norm_tendsto_zero).1 hg_sub
        simpa using this.mul_const M
    intro w
    by_contra hzw
    have hwz : f w < f z := lt_of_not_ge hzw
    have hpz : f p < f z := lt_of_le_of_lt (hp w) hwz
    rcases EReal.exists_rat_btwn_of_lt hpz with ⟨q, hpq, hqz⟩
    let r : ℝ := q
    have hlevel : ∀ᶠ k in atTop, x (φ k + 1) ∈ ERealFunction.lowerLevelSet f r := by
      have hdelta : 0 < r - (f p).toReal := by
        have hfpcoe : f p = ((f p).toReal : EReal) :=
          (EReal.coe_toReal hp_top hp_bot).symm
        have hpqr : f p < (r : EReal) := by simpa [r] using hpq
        rw [hfpcoe] at hpqr
        have : (f p).toReal < r := EReal.coe_lt_coe_iff.mp hpqr
        linarith
      have hinner_neg : Tendsto
          (fun k => -inner ℝ (g (φ k)) (p - x (φ k + 1))) atTop (𝓝 0) := by
        simpa using hinner0.neg
      filter_upwards [hinner_neg.eventually (eventually_lt_nhds hdelta)] with k hk
      rw [ERealFunction.mem_lowerLevelSet_iff]
      have hs := hsupport (φ k)
      have hxtop : f (x (φ k + 1)) ≠ ⊤ := ne_of_lt
        ((ERealFunction.mem_dom_iff f (x (φ k + 1))).mp (hpoint_in_dom (φ k)))
      have hxbot : f (x (φ k + 1)) ≠ ⊥ := hf.1 _
      have hfpcoe : f p = ((f p).toReal : EReal) :=
        (EReal.coe_toReal hp_top hp_bot).symm
      have hfxcoe : f (x (φ k + 1)) = ((f (x (φ k + 1))).toReal : EReal) :=
        (EReal.coe_toReal hxtop hxbot).symm
      rw [hfpcoe, hfxcoe] at hs
      have hsreal : (f (x (φ k + 1))).toReal +
          inner ℝ (g (φ k)) (p - x (φ k + 1)) ≤ (f p).toReal := by
        exact_mod_cast hs
      have : (f (x (φ k + 1))).toReal < r := by linarith [hsreal, hk]
      rw [hfxcoe]
      exact EReal.coe_le_coe_iff.mpr this.le
    have hclosed : IsClosed (ERealFunction.lowerLevelSet f r) :=
      (ERealFunction.lowerSemicontinuous_iff_isClosed_lowerLevelSet f).1 hlsc r
    have hconv : Convex ℝ (ERealFunction.lowerLevelSet f r) :=
      convex_lowerLevelSet_of_epigraph_convex_local f hconvex r
    have hweakclosed : IsClosed ((toWeakSpace ℝ H) '' ERealFunction.lowerLevelSet f r) :=
      (isClosed_iff_weak_image_isClosed_of_convex hconv).1 hclosed
    have hzmem : toWeakSpace ℝ H z ∈ (toWeakSpace ℝ H) '' ERealFunction.lowerLevelSet f r := by
      rw [← hweakclosed.closure_eq]
      apply mem_closure_of_tendsto hshiftweak
      filter_upwards [hlevel] with k hk
      exact ⟨x (φ k + 1), hk, rfl⟩
    rcases hzmem with ⟨y, hy, hyz⟩
    have hyz' : y = z := (toWeakSpace ℝ H).injective hyz
    subst y
    have hzr : f z ≤ (r : EReal) := hy
    exact (not_le_of_gt hqz) hzr
  rcases opial_lemma ⟨p, hp⟩ x (fun z hz => hdist z hz) hcluster with ⟨xbar, hxbar, hweak⟩
  exact ⟨xbar, hxbar, hweak⟩

/-! The Newton residual is the proximal-point error, not zero. -/

/-- A finite convex differentiable function has its gradient in the
extended-real subdifferential of its real embedding. -/
theorem gradient_mem_subdifferential_of_convex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (F : H → EReal)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ y h : H, HasDerivAt (fun r : ℝ => f (y + r • h))
      (inner ℝ (gradient f y) h) 0)
    (hF_real : ∀ y, F y = (f y : EReal)) :
    ∀ y, gradient f y ∈ subdifferential F y := by
  intro x
  rw [ERealFunction.mem_subdifferential_iff]
  intro y
  let g : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hgc : ConvexOn ℝ Set.univ g := by
    have h := hconvex.comp_affineMap (AffineMap.lineMap x y)
    convert h using 1
    · ext t
      simp [g, AffineMap.lineMap_apply, add_comm]
  have hg0 : HasDerivAt g (⟪gradient f x, y - x⟫_ℝ) 0 := by
    simpa [g, AffineMap.lineMap_apply, add_comm] using hderiv x (y - x)
  have hslope : ⟪gradient f x, y - x⟫_ℝ ≤ slope g 0 1 :=
    hgc.le_slope_of_hasDerivAt (by simp) (by simp) zero_lt_one hg0
  have hslope' : ⟪gradient f x, y - x⟫_ℝ ≤ f y - f x := by
    simpa [g, slope, AffineMap.lineMap_apply] using hslope
  rw [hF_real x, hF_real y]
  simp only [CoeTC.coe]
  have hreal : ⟪y - x, gradient f x⟫_ℝ + f x ≤ f y := by
    rw [real_inner_comm]
    linarith
  exact EReal.coe_le_coe_iff.mpr hreal

/-- The Newton residual is exactly the error in the proximal-point inclusion. -/
theorem newton_residual_inexact_proximal_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (F : H → EReal) (x : ℕ → H) (lambda : ℝ)
    (hconvex : ConvexOn ℝ Set.univ f)
    (hderiv : ∀ y h : H, HasDerivAt (fun r : ℝ => f (y + r • h))
      (inner ℝ (gradient f y) h) 0)
    (hF_real : ∀ y, F y = (f y : EReal)) :
    ∀ n, ∃ g : H, g ∈ subdifferential F (x (n + 1)) ∧
      g + lambda • (x (n + 1) - x n) =
        gradient f (x (n + 1)) + lambda • (x (n + 1) - x n) := by
  intro n
  exact ⟨gradient f (x (n + 1)),
    gradient_mem_subdifferential_of_convex f F hconvex hderiv hF_real _, rfl⟩

/-!
The next lemma is the summability bridge used in the proof of Theorem 7.1.
The paper first proves that only finitely many steps are non-full, then proves
`∑ ‖sₖ‖² < ∞`, and finally uses the full-step Taylor estimate
`‖rₖ‖ ≤ (L / 2) ‖sₖ‖²`.  This lemma records exactly that last assembly step;
it does not silently turn the Newton residual into zero.
-/

theorem newton_residual_summable_of_eventually_full_steps
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    (r d : ℕ → H) (step : ℕ → ℝ) (L : ℝ)
    (hfinite : Set.Finite {k | step k < 1})
    (hstep_le_one : ∀ k, step k ≤ 1)
    (hdirections_sq_summable : Summable (fun k => ‖d k‖ ^ 2))
    (hfull_bound : ∀ k, step k = 1 →
      ‖r k‖ ≤ (L / 2) * ‖d k‖ ^ 2) :
    Summable (fun k => ‖r k‖) := by
  obtain ⟨M, hM⟩ := hfinite.exists_le
  have heventually_full : ∀ᶠ k in Filter.atTop, step k = 1 := by
    filter_upwards [eventually_ge_atTop (M + 1)] with k hk
    have hnot : ¬ step k < 1 := by
      intro hlt
      have hkmem : k ∈ {j | step j < 1} := hlt
      have hkle : k ≤ M := hM k hkmem
      omega
    exact le_antisymm (hstep_le_one k) (le_of_not_gt hnot)
  apply Summable.of_norm_bounded_eventually_nat
    (hdirections_sq_summable.mul_left (L / 2))
  filter_upwards [heventually_full] with k hk
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (r k))] using hfull_bound k hk

/-!
This version also packages the descent argument from (96).  The hypothesis
`hnonfull_q_lower` is the numerical lower bound supplied by Proposition 7.3.
Thus the lemma derives, rather than assumes, finiteness of the non-full-step
set and square summability of the directions before applying the preceding
Taylor assembly lemma.
-/

theorem newton_residual_summable_of_descent
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    (r d : ℕ → H) (step value : ℕ → ℝ) (beta lambda L vstar : ℝ)
    (hbeta : 0 < beta) (hlambda : 0 < lambda) (hL : 0 < L)
    (hstep_nonneg : ∀ k, 0 ≤ step k) (hstep_le_one : ∀ k, step k ≤ 1)
    (hdescent : ∀ k, value (k + 1) ≤ value k -
      beta * step k * lambda * ‖d k‖ ^ 2)
    (hlower : ∀ k, vstar ≤ value k)
    (hnonfull_q_lower : ∀ k, step k < 1 →
      9 * beta * lambda ^ 3 / (2 * L ^ 2) ≤
        beta * step k * lambda * ‖d k‖ ^ 2)
    (hfull_bound : ∀ k, step k = 1 →
      ‖r k‖ ≤ (L / 2) * ‖d k‖ ^ 2) :
    Summable (fun k => ‖r k‖) := by
  let q : ℕ → ℝ := fun k => beta * step k * lambda * ‖d k‖ ^ 2
  have hq_nonneg : ∀ k, 0 ≤ q k := by
    intro k
    dsimp [q]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hbeta) (hstep_nonneg k))
      (le_of_lt hlambda)) (sq_nonneg _)
  have htel : ∀ N, (∑ k ∈ Finset.range N, q k) + value N ≤ value 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ]
        have hd := hdescent N
        dsimp [q] at hd ⊢
        nlinarith
  have hq_partial : ∀ N, ∑ k ∈ Finset.range N, q k ≤ value 0 - vstar := by
    intro N
    have htelN := htel N
    have hlowerN := hlower N
    nlinarith
  have hq : Summable q := summable_of_sum_range_le hq_nonneg hq_partial
  let c : ℝ := 9 * beta * lambda ^ 3 / (2 * L ^ 2)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hq0 : Tendsto q atTop (𝓝 0) := hq.tendsto_atTop_zero
  have heventually_small : ∀ᶠ k in atTop, q k < c :=
    hq0.eventually (eventually_lt_nhds hc)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp heventually_small
  have hnonfull_finite : Set.Finite {k | step k < 1} := by
    apply (Set.finite_lt_nat N).subset
    intro k hk
    by_contra hkn
    have hkN : N ≤ k := le_of_not_gt hkn
    have hqsmall := hN k hkN
    have hqbig := hnonfull_q_lower k hk
    linarith
  obtain ⟨M, hM⟩ := hnonfull_finite.exists_le
  have heventually_full : ∀ᶠ k in atTop, step k = 1 := by
    filter_upwards [eventually_ge_atTop (M + 1)] with k hk
    have hnot : ¬ step k < 1 := by
      intro hlt
      have hkle : k ≤ M := hM k hlt
      omega
    exact le_antisymm (hstep_le_one k) (le_of_not_gt hnot)
  have hC : 0 < beta * lambda := mul_pos hbeta hlambda
  have hdir_sq : Summable (fun k => ‖d k‖ ^ 2) := by
    apply Summable.of_norm_bounded_eventually_nat (hq.mul_left (beta * lambda)⁻¹)
    filter_upwards [heventually_full] with k hk
    have hq_eq : q k = beta * lambda * ‖d k‖ ^ 2 := by
      dsimp [q]
      rw [hk]
      ring
    rw [hq_eq]
    have hnonneg : 0 ≤ ‖d k‖ ^ 2 := sq_nonneg _
    dsimp
    change |‖d k‖ ^ 2| ≤
      (beta * lambda)⁻¹ * (beta * lambda * ‖d k‖ ^ 2)
    rw [abs_of_nonneg hnonneg]
    have heq : ‖d k‖ ^ 2 =
        (beta * lambda)⁻¹ * (beta * lambda * ‖d k‖ ^ 2) := by
      field_simp [ne_of_gt hC]
    exact le_of_eq heq
  exact newton_residual_summable_of_eventually_full_steps r d step L
    hnonfull_finite hstep_le_one hdir_sq hfull_bound

end AttouchSvaiter2011
