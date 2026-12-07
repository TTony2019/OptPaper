import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_3
import Foundation.SetValued.Monotone
import Mathlib.Tactic
import Foundation.SetValued.Minty
import Foundation.Hilbert.WeakConvergence

/- Inlined from `TheoremLib.Rockafellar_Monotone_operators_proximal_point_1976.items.def_1`. -/
section
/-! Definitions (1.1)--(1.2) are supplied by Foundation. -/
recall SetValuedOperator.IsMonotone
recall SetValuedOperator.IsMaximalMonotone
recall SetValuedOperator.graph
end

/- Inlined from `TheoremLib.Rockafellar_Monotone_operators_proximal_point_1976.items.ext_prop_1`. -/
section
namespace Rockafellar1976

open Filter SetValuedOperator
open scoped InnerProductSpace Topology Pointwise

private theorem positive_scale_maximal_monotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : SetValuedOperator H H} (hT : T.IsMaximalMonotone)
    {c : ℝ} (hc : 0 < c) : IsMaximalMonotone (fun x : H => c • T x) := by
  let S : SetValuedOperator H H := fun x : H => c • T x
  have hS_mono : IsMonotone S := by
    intro x y u hu v hv
    dsimp [S] at hu hv
    rcases hu with ⟨a, ha, rfl⟩
    rcases hv with ⟨b, hb, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg hc.le (hT.1 a ha b hb)
  refine ⟨hS_mono, ?_⟩
  intro B hB hsub p hp
  rcases p with ⟨x, u⟩
  change u ∈ B x at hp
  let C : SetValuedOperator H H := fun z => c⁻¹ • B z
  have hC_mono : IsMonotone C := by
    intro x y a ha b hb
    dsimp [C] at ha hb
    rcases ha with ⟨u, hu, rfl⟩
    rcases hb with ⟨v, hv, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (hB u hu v hv)
  have hTC : T.graph ⊆ C.graph := by
    intro p hpT
    rcases p with ⟨z, a⟩
    change a ∈ T z at hpT
    change a ∈ C z
    dsimp [C]
    refine ⟨c • a, ?_, ?_⟩
    · exact (SetValuedOperator.mem_graph_iff B z (c • a)).mp
        (hsub ((SetValuedOperator.mem_graph_iff S z (c • a)).mpr ⟨a, hpT, rfl⟩))
    · simp [smul_smul, inv_mul_cancel₀ hc.ne']
  have hCT : C.graph ⊆ T.graph := hT.2 C hC_mono hTC
  change u ∈ S x
  dsimp [S]
  refine ⟨c⁻¹ • u, ?_, ?_⟩
  · exact (SetValuedOperator.mem_graph_iff T x (c⁻¹ • u)).mp
      (hCT ((SetValuedOperator.mem_graph_iff C x (c⁻¹ • u)).mpr (by
        dsimp [C]
        exact ⟨u, hp, rfl⟩)))
  · simp [smul_smul, mul_inv_cancel₀ hc.ne']

private theorem inner_tendsto_zero_of_tendsto_zero_of_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b : ℕ → H}
    (ha : Tendsto a atTop (nhds 0)) (hb : Bornology.IsBounded (Set.range b)) :
    Tendsto (fun n => inner ℝ (a n) (b n)) atTop (nhds 0) := by
  rcases isBounded_iff_forall_norm_le.mp hb with ⟨M, hM⟩
  have ha_norm : Tendsto (fun n => ‖a n‖) atTop (nhds 0) := by simpa using ha.norm
  have hprod : Tendsto (fun n => ‖a n‖ * M) atTop (nhds 0) := by
    simpa using ha_norm.mul_const M
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod
    (fun n => abs_nonneg _) ?_
  intro n
  calc
    |inner ℝ (a n) (b n)| ≤ ‖a n‖ * ‖b n‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a n‖ * M := mul_le_mul_of_nonneg_left (hM _ (Set.mem_range_self n)) (norm_nonneg _)

theorem coercivity_existence_criterion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SetValuedOperator H H)
    (hT : T.IsMaximalMonotone) (ztilde : H) (rho : ℝ) (hrho : 0 ≤ rho)
    (h : ∀ z w, w ∈ T z → rho ≤ ‖z - ztilde‖ → 0 ≤ inner ℝ (z - ztilde) w) :
    ∃ z, 0 ∈ T z := by
  classical
  let c : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hc : ∀ n, 0 < c n := by
    intro n
    dsimp [c]
    positivity
  have hres : ∀ n : ℕ, ∃ x w : H, w ∈ T x ∧ ztilde = x + c n • w := by
    intro n
    rcases minty_surjective_of_maximal_monotone
        (T := fun x : H => c n • T x) (positive_scale_maximal_monotone hT (hc n)) ztilde with
      ⟨x, u, hu, heq⟩
    rcases hu with ⟨w, hw, rfl⟩
    exact ⟨x, w, hw, heq⟩
  choose x w hwT hEq using hres
  have hxsub (n : ℕ) : x n - ztilde = (-c n) • w n := by
    rw [hEq n]
    module
  by_cases hout : ∃ n, rho ≤ ‖x n - ztilde‖
  · rcases hout with ⟨n, hn⟩
    have hcoer := h (x n) (w n) (hwT n) hn
    rw [hxsub n, real_inner_smul_left, real_inner_self_eq_norm_sq] at hcoer
    have hnorm : ‖w n‖ = 0 := by
      have hnonpos : c n * ‖w n‖ ^ 2 ≤ 0 := by linarith
      have hnonneg : 0 ≤ c n * ‖w n‖ ^ 2 :=
        mul_nonneg (hc n).le (sq_nonneg _)
      rcases mul_eq_zero.mp (le_antisymm hnonpos hnonneg) with hc0 | hsquare
      · exact False.elim ((hc n).ne' hc0)
      · exact (sq_eq_zero_iff).mp hsquare
    exact ⟨x n, by simpa [norm_eq_zero.mp hnorm] using hwT n⟩
  · have hinside : ∀ n, ‖x n - ztilde‖ < rho := by
      intro n
      exact lt_of_not_ge (fun hn => hout ⟨n, hn⟩)
    have hxbounded : Bornology.IsBounded (Set.range x) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨rho + ‖ztilde‖, ?_⟩
      rintro _ ⟨n, rfl⟩
      calc
        ‖x n‖ = ‖(x n - ztilde) + ztilde‖ := by congr 1 <;> abel
        _ ≤ ‖x n - ztilde‖ + ‖ztilde‖ := norm_add_le _ _
        _ ≤ rho + ‖ztilde‖ := by gcongr; exact (hinside n).le
    have hw_bound (n : ℕ) : ‖w n‖ ≤ rho / c n := by
      have heq : ztilde - x n = c n • w n := by
        rw [hEq n]
        abel
      have hnorm : ‖ztilde - x n‖ = c n * ‖w n‖ := by
        rw [heq, norm_smul, Real.norm_of_nonneg (hc n).le]
      have hdist : ‖ztilde - x n‖ ≤ rho := by simpa [norm_sub_rev] using (hinside n).le
      rw [hnorm] at hdist
      apply (le_div_iff₀ (hc n)).mpr
      simpa [mul_comm] using hdist
    have hc_tendsto : Tendsto (fun n : ℕ => rho / c n) atTop (nhds 0) := by
      dsimp [c]
      have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 hnat
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hadd
      simpa [div_eq_mul_inv] using hinv.const_mul rho
    have hwzero : Tendsto w atTop (nhds 0) := by
      apply squeeze_zero_norm hw_bound
      simpa using hc_tendsto
    rcases bounded_sequence_has_weakly_convergent_subsequence x hxbounded with
      ⟨xinf, phi, hphi, hxweak⟩
    let xsub : ℕ → H := fun k => x (phi k)
    let wsub : ℕ → H := fun k => w (phi k)
    have hwsub : Tendsto wsub atTop (nhds 0) := by
      exact hwzero.comp hphi.tendsto_atTop
    have hxsub_bounded : Bornology.IsBounded (Set.range xsub) := by
      rw [isBounded_iff_forall_norm_le] at hxbounded ⊢
      rcases hxbounded with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hC _ (Set.mem_range_self (phi k))
    have hrel : ∀ y v, v ∈ T y → 0 ≤ inner ℝ ((0 : H) - v) (xinf - y) := by
      intro y v hv
      have h1 : Tendsto (fun k => inner ℝ (wsub k) (xsub k)) atTop (nhds 0) :=
        inner_tendsto_zero_of_tendsto_zero_of_bounded hwsub hxsub_bounded
      have h2 : Tendsto (fun k => inner ℝ (wsub k) y) atTop (nhds 0) := by
        simpa using hwsub.inner tendsto_const_nhds
      have h3 : Tendsto (fun k => inner ℝ v (xsub k)) atTop (nhds (inner ℝ v xinf)) := by
        have hcont := (weakSpace_continuous_inner_right v).tendsto (toWeakSpace ℝ H xinf)
        simpa [xsub, real_inner_comm] using hcont.comp hxweak
      have hlim : Tendsto (fun k => inner ℝ (wsub k - v) (xsub k - y)) atTop
          (nhds (inner ℝ ((0 : H) - v) (xinf - y))) := by
        have h4 : Tendsto (fun _ : ℕ => inner ℝ v y) atTop (nhds (inner ℝ v y)) :=
          tendsto_const_nhds
        have hsum := ((h1.sub h2).sub h3).add h4
        have hexpand : (fun k => inner ℝ (wsub k - v) (xsub k - y)) =
            (fun k => inner ℝ (wsub k) (xsub k) - inner ℝ (wsub k) y -
              inner ℝ v (xsub k) + inner ℝ v y) := by
          funext k
          simp [inner_sub_left, inner_sub_right]
          ring
        rw [hexpand]
        convert hsum using 1 <;> simp [inner_sub_left, inner_sub_right] <;> ring
      have hnonneg : ∀ k, 0 ≤ inner ℝ (wsub k - v) (xsub k - y) := by
        intro k
        exact hT.1 (wsub k) (by simpa [wsub] using hwT (phi k)) v hv
      exact isClosed_Ici.mem_of_tendsto hlim (Filter.Eventually.of_forall hnonneg)
    exact ⟨xinf, mem_of_monotonically_related_to_graph (T := T) hT hrel⟩

end Rockafellar1976
end

open SetValuedOperator
open scoped InnerProductSpace

private theorem power_uniform_maximal_monotone_range_univ {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hmax : T.IsMaximalMonotone) {γ p : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    (hpow : ∀ ⦃x y u v⦄, x ∈ T.dom → y ∈ T.dom → u ∈ T x → v ∈ T y →
      γ * ‖x - y‖ ^ p ≤ inner ℝ (u - v) (x - y)) : T.range = Set.univ := by
  rcases maximalMonotone_graph_nonempty hmax with ⟨⟨x0, u0⟩, hx0⟩
  rw [SetValuedOperator.mem_graph_iff] at hx0
  apply Set.eq_univ_of_forall
  intro y
  let B : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
    fun x => {w | ∃ u ∈ T x, w = u - y}
  have hBmax : B.IsMaximalMonotone := translate_sub_const_maximal_monotone hmax y
  let ρ : ℝ := (‖u0 - y‖ / γ) ^ (p - 1)⁻¹ + 1
  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hcoer : ∀ z w, w ∈ B z → ρ ≤ ‖z - x0‖ → 0 ≤ inner ℝ (z - x0) w := by
    intro z w hw hlarge
    rcases hw with ⟨u, hu, rfl⟩
    have hzdom : z ∈ T.dom := ⟨u, hu⟩
    have hpow' := hpow hzdom (show x0 ∈ T.dom from ⟨u0, hx0⟩) hu hx0
    have hp1 : 0 < p - 1 := by linarith
    have hR : 0 ≤ ‖u0 - y‖ / γ := div_nonneg (norm_nonneg _) hγ.le
    have hbase : (‖u0 - y‖ / γ) ^ (p - 1)⁻¹ ≤ ‖z - x0‖ := by
      dsimp [ρ] at hlarge
      linarith
    have hq : ‖u0 - y‖ / γ ≤ ‖z - x0‖ ^ (p - 1) := by
      have hpowbase := Real.rpow_le_rpow (Real.rpow_nonneg hR _) hbase hp1.le
      have hbaseeq : ((‖u0 - y‖ / γ) ^ (p - 1)⁻¹) ^ (p - 1) =
          ‖u0 - y‖ / γ := by
        rw [← Real.rpow_mul hR]
        rw [inv_mul_cancel₀ hp1.ne', Real.rpow_one]
      rwa [hbaseeq] at hpowbase
    have hnormpos : 0 < ‖z - x0‖ := by
      have : 0 < ρ := by dsimp [ρ]; positivity
      exact lt_of_lt_of_le this hlarge
    have hpower : γ * (‖z - x0‖ ^ p) ≥ ‖u0 - y‖ * ‖z - x0‖ := by
      rw [show p = (p - 1) + 1 by ring, Real.rpow_add hnormpos]
      norm_num
      have hscaled := mul_le_mul_of_nonneg_left hq hγ.le
      calc
        ‖u0 - y‖ * ‖z - x0‖ = (γ * (‖u0 - y‖ / γ)) * ‖z - x0‖ := by field_simp
        _ ≤ (γ * ‖z - x0‖ ^ (p - 1)) * ‖z - x0‖ :=
          mul_le_mul_of_nonneg_right hscaled (norm_nonneg _)
        _ = γ * (‖z - x0‖ ^ (p - 1) * ‖z - x0‖) := by ring
    have hcs : -(‖u0 - y‖ * ‖z - x0‖) ≤ inner ℝ (u0 - y) (z - x0) :=
      neg_le_of_abs_le (abs_real_inner_le_norm _ _)
    have hsum : inner ℝ (z - x0) (u - y) =
        inner ℝ (u - u0) (z - x0) + inner ℝ (u0 - y) (z - x0) := by
      rw [real_inner_comm, ← sub_add_sub_cancel u u0 y, inner_add_left]
    rw [hsum]
    linarith
  rcases Rockafellar1976.coercivity_existence_criterion B hBmax x0 ρ hρ hcoer with ⟨a, ha⟩
  rw [SetValuedOperator.mem_range_iff]
  rcases ha with ⟨u, hu, hzero⟩
  exact ⟨a, by simpa [sub_eq_zero.mp hzero.symm] using hu⟩

private theorem power_holder_bound {γ p e d : ℝ} (hγ : 0 < γ) (hp : 1 < p)
    (he : 0 ≤ e) (hd : 0 ≤ d) (h : γ * d ^ p ≤ e * d) :
    d ≤ γ ^ (-(p - 1)⁻¹) * e ^ (p - 1)⁻¹ := by
  let q : ℝ := p - 1
  let α : ℝ := q⁻¹
  have hq : 0 < q := by dsimp [q]; linarith
  have hα : 0 ≤ α := inv_nonneg.mpr hq.le
  by_cases hd0 : d = 0
  · rw [hd0]
    exact mul_nonneg (Real.rpow_nonneg hγ.le _) (Real.rpow_nonneg he _)
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hp' : p = q + 1 := by dsimp [q]; ring
  have hcancel : γ * d ^ q ≤ e := by
    apply le_of_mul_le_mul_right (a := d) _ hdpos
    have hprod : d ^ q * d = d ^ (q + 1) := by
      calc
        d ^ q * d = d ^ q * d ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = d ^ (q + 1) := (Real.rpow_add hdpos q 1).symm
    calc
      γ * d ^ q * d = γ * (d ^ q * d) := by ring
      _ = γ * d ^ (q + 1) := by rw [hprod]
      _ = γ * d ^ p := by rw [← hp']
      _ ≤ e * d := h
  have hdiv : d ^ q ≤ γ⁻¹ * e := by
    calc
      d ^ q ≤ e / γ := (le_div_iff₀ hγ).mpr (by simpa [mul_comm] using hcancel)
      _ = γ⁻¹ * e := by field_simp
  have hraised := Real.rpow_le_rpow (Real.rpow_nonneg hd _) hdiv hα
  have hleft : (d ^ q) ^ α = d := by
    rw [← Real.rpow_mul hd]
    dsimp [α]
    rw [mul_inv_cancel₀ hq.ne', Real.rpow_one]
  have hright : (γ⁻¹ * e) ^ α = γ ^ (-α) * e ^ α := by
    rw [Real.mul_rpow (inv_nonneg.mpr hγ.le) he]
    rw [← Real.rpow_neg_eq_inv_rpow]
  rw [hleft, hright] at hraised
  exact hraised

theorem uniformly_monotone_inverse_properties_external {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : IsUniformlyMonotone T) :
    T.inverse.dom = Set.univ ∧ T.inverse.IsAtMostSingleValued ∧
      ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ x y a b, a ∈ T.inverse x → b ∈ T.inverse y →
        ‖a - b‖ ≤ c * ‖x - y‖ ^ α := by
  rcases hT with ⟨hmax, γ, hγ, p, hp, hpow⟩
  have hrange : T.range = Set.univ :=
    power_uniform_maximal_monotone_range_univ T hmax hγ hp hpow
  have hdom : T.inverse.dom = Set.univ := by
    rw [SetValuedOperator.dom_inverse, hrange]
  let α : ℝ := (p - 1)⁻¹
  let c : ℝ := γ ^ (-α)
  have hp1 : 0 < p - 1 := by linarith
  have hα : 0 < α := by dsimp [α]; exact inv_pos.mpr hp1
  have hc : 0 < c := by dsimp [c]; exact Real.rpow_pos_of_pos hγ _
  have hraw : ∀ x y a b, a ∈ T.inverse x → b ∈ T.inverse y →
      γ * ‖a - b‖ ^ p ≤ ‖x - y‖ * ‖a - b‖ := by
    intro x y a b ha hb
    rw [SetValuedOperator.mem_inverse_iff] at ha hb
    have hmono := hpow (show a ∈ T.dom from ⟨x, ha⟩)
      (show b ∈ T.dom from ⟨y, hb⟩) ha hb
    exact hmono.trans (real_inner_le_norm _ _)
  have hholder : ∀ x y a b, a ∈ T.inverse x → b ∈ T.inverse y →
      ‖a - b‖ ≤ c * ‖x - y‖ ^ α := by
    intro x y a b ha hb
    have h := power_holder_bound hγ hp (norm_nonneg _) (norm_nonneg _) (hraw x y a b ha hb)
    simpa [c, α] using h
  have hsingle : T.inverse.IsAtMostSingleValued := by
    intro x a ha b hb
    have h := hholder x x a b ha hb
    have hzero : ‖a - b‖ = 0 := by
      apply le_antisymm
      · simpa [hα.ne'] using h
      · exact norm_nonneg _
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  exact ⟨hdom, hsingle, c, α, hc, hα, hholder⟩
