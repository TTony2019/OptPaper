import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.ext_def_1
import Foundation.SetValued.Monotone
import Foundation.SetValued.MaximalMonotone
import Foundation.Convex.WeakClosed

recall SetValuedOperator.IsMaximalMonotone

/- The supplied citation omits the hypotheses for weak orbit convergence.
   For the zero objective on ℝ² and B(x, y) = (-y, x), the solution from
   (1, 0) is (cos t, -sin t). The origin is a zero of the sum, while the
   first coordinate of this orbit has no limit. The conditions for the
   cited ergodic convergence statement are also absent from the extract. -/

open ERealFunction

/-- The maximality part for a convex subdifferential plus a bounded skew map. -/
theorem subdifferential_add_skew_isMaximalMonotone
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : H → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(H)) (B : H →L[ℝ] H)
    (hskew : ∀ x : H, inner ℝ (B x) x = 0) :
    SetValuedOperator.IsMaximalMonotone
      (fun x ↦ {y | ∃ w ∈ subdifferential φ x, y = w + B x}) := by
  have hA := subdifferential_isMaximalMonotone_of_mem_gammaZero hφ
  have hsub (x y a b : H) :
      inner ℝ ((a + B x) - (b + B y)) (x - y) = inner ℝ (a - b) (x - y) := by
    rw [show (a + B x) - (b + B y) = (a - b) + B (x - y) by rw [B.map_sub]; abel,
      inner_add_left, hskew, add_zero]
  refine ⟨?_, ?_⟩
  · rintro x y _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hsub]
    exact hA.1 a ha b hb
  · rintro T hT hS ⟨x, w⟩ hw
    let A' : SetValuedOperator H H := fun y ↦ {a | a + B y ∈ T y}
    have hmono : A'.IsMonotone := by
      intro y z a ha b hb
      change a + B y ∈ T y at ha
      change b + B z ∈ T z at hb
      simpa only [hsub] using hT (a + B y) ha (b + B z) hb
    have hgraph : (subdifferential φ).graph ⊆ A'.graph := by
      rintro ⟨y, a⟩ ha
      change a + B y ∈ T y
      exact hS (show (y, a + B y) ∈ _ from ⟨a, ha, rfl⟩)
    have hmem : (x, w - B x) ∈ A'.graph := by
      change (w - B x) + B x ∈ T x
      simpa using hw
    exact ⟨w - B x, hA.2 A' hmono hgraph hmem, by abel⟩

open MeasureTheory Filter Set
open scoped Interval

private theorem monotone_orbit_integrated_inequality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMonotone) (x : ℝ → H)
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval x 0 T)
    (hflow : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ a ∈ A (x t), HasDerivAt x (-a) t)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (y w : H) (hw : w ∈ A y) :
    ‖x t - y‖ ^ 2 - ‖x s - y‖ ^ 2 ≤
      -2 * ∫ u in s..t, inner ℝ w (x u - y) := by
  have hacx := (hAC t ht).mono (by
    rw [uIcc_of_le hst, uIcc_of_le ht.le]
    exact Icc_subset_Icc_left hs)
  have hnorm : AbsolutelyContinuousOnInterval (fun u ↦ ‖x u - y‖) s t := by
    apply squeeze_zero _ _ hacx
    · intro E
      exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    · intro E
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using
          dist_norm_norm_le (x (E.2 i).1 - y) (x (E.2 i).2 - y)
  have hdac : AbsolutelyContinuousOnInterval (fun u ↦ ‖x u - y‖ ^ 2) s t := by
    simpa [pow_two] using hnorm.mul hnorm
  have hc : ContinuousOn (fun u ↦ -2 * inner ℝ w (x u - y)) (Icc s t) := by
    rw [← uIcc_of_le hst]
    exact (continuousOn_const.inner (hacx.continuousOn.sub continuousOn_const)).const_mul _
  have hae : ∀ᵐ u ∂volume.restrict (Icc s t),
      deriv (fun r ↦ ‖x r - y‖ ^ 2) u ≤ -2 * inner ℝ w (x u - y) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hf := hflow
    rw [restrict_Ioi_eq_restrict_Ici] at hf
    filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hf] with u hu huI
    obtain ⟨a, ha, hderiv⟩ := hu (mem_Ici.mpr (hs.trans huI.1))
    have hmon := hA a ha w hw
    rw [inner_sub_left] at hmon
    rw [((hderiv.sub_const y).norm_sq).deriv, inner_neg_right]
    have hsym : inner ℝ (x u - y) a = inner ℝ a (x u - y) := real_inner_comm _ _
    linarith only [hmon, hsym]
  have hbound := intervalIntegral.integral_mono_ae_restrict hst hdac.intervalIntegrable_deriv
    (hc.intervalIntegrable_of_Icc hst) hae
  rw [hdac.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hbound
  exact hbound

private theorem monotone_orbit_cesaro_real (g : ℝ → ℝ) (l : ℝ)
    (hg : ∀ t > 0, ContinuousOn g (Icc 0 t)) (hl : Tendsto g atTop (nhds l)) :
    Tendsto (fun t ↦ (∫ u in 0..t, g u) / t) atTop (nhds l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (by positivity)
  let S : ℝ := max 1 N
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  let J : ℝ := ∫ u in 0..S, (g u - l)
  refine ⟨max S (2 * |J| / ε + 1), ?_⟩
  intro t ht
  have hSt := (le_max_left S _).trans ht
  have ht₀ := hS.trans_le hSt
  have hJt := (le_max_right S _).trans ht
  have hI : IntervalIntegrable (fun u ↦ g u - l) volume 0 S :=
    ((hg S hS).sub continuousOn_const).intervalIntegrable_of_Icc hS.le
  have hI' : IntervalIntegrable (fun u ↦ g u - l) volume S t :=
    (((hg t ht₀).mono (Icc_subset_Icc_left hS.le)).sub continuousOn_const).intervalIntegrable_of_Icc hSt
  have heq : (∫ u in 0..t, g u - l) = J + (∫ u in S..t, g u - l) :=
    (intervalIntegral.integral_add_adjacent_intervals hI hI').symm
  have htail : |∫ u in S..t, g u - l| ≤ ε / 2 * (t - S) := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a := S) (b := t)
      (f := fun u ↦ g u - l) (C := ε / 2) (by
        rw [uIoc_of_le hSt]
        intro u hu
        have hn := hN u ((le_max_right 1 N).trans hu.1.le)
        simpa only [Real.dist_eq, Real.norm_eq_abs] using hn.le)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hSt)] using hh
  have hJ : |J| < ε / 2 * t := by
    have hh := (div_le_iff₀ hε).mp (show 2 * |J| / ε ≤ t - 1 by linarith)
    nlinarith
  rw [Real.dist_eq, div_sub' ht₀.ne', abs_div, abs_of_pos ht₀, div_lt_iff₀ ht₀]
  have hdiff : (∫ u in 0..t, g u) - t * l = ∫ u in 0..t, g u - l := by
    rw [intervalIntegral.integral_sub ((hg t ht₀).intervalIntegrable_of_Icc ht₀.le)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp [mul_comm]
  rw [hdiff, heq]
  exact (abs_add_le _ _).trans_lt (by nlinarith [mul_nonneg hε.le hS.le])

/-- Cesàro averages of a given strong trajectory of a maximal monotone operator
with a zero converge weakly to a zero. -/
theorem maximal_monotone_orbit_ergodic_converges
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : SetValuedOperator H H) (hA : A.IsMaximalMonotone) (x : ℝ → H)
    (hAC : ∀ T > 0, AbsolutelyContinuousOnInterval x 0 T)
    (hflow : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ∃ a ∈ A (x t), HasDerivAt x (-a) t)
    (hz : ∃ p : H, 0 ∈ A p) :
    ∃ p : H, 0 ∈ A p ∧ ∀ q : H,
      Tendsto (fun t ↦ inner ℝ (t⁻¹ • (∫ s in 0..t, x s)) q) atTop (nhds (inner ℝ p q)) := by
  obtain ⟨z, hz⟩ := hz
  let b : ℝ → H := fun t ↦ t⁻¹ • ∫ s in 0..t, x s
  have hcont (t : ℝ) (ht : 0 < t) : ContinuousOn x (Icc 0 t) := by
    rw [← uIcc_of_le ht.le]
    exact (hAC t ht).continuousOn
  have hdist_anti (p : H) (hp : 0 ∈ A p) :
      AntitoneOn (fun t ↦ ‖x t - p‖ ^ 2) (Ici 0) := by
    intro s hs t ht hst
    rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht'
    · have hzero : s = 0 := le_antisymm hst hs
      subst s
      rfl
    have h := monotone_orbit_integrated_inequality A hA.1 x hAC hflow s t hs hst ht' p 0 hp
    simp only [inner_zero_left, intervalIntegral.integral_zero, mul_zero] at h
    exact sub_nonpos.mp h
  have hxbound (t : ℝ) (ht : 0 ≤ t) : ‖x t - z‖ ≤ ‖x 0 - z‖ := by
    have h := hdist_anti z hz (Set.mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (Set.mem_Ici.mpr ht) ht
    change ‖x t - z‖ ^ 2 ≤ ‖x 0 - z‖ ^ 2 at h
    nlinarith [norm_nonneg (x t - z), norm_nonneg (x 0 - z)]
  let R := ‖z‖ + ‖x 0 - z‖
  have hb (t : ℝ) (ht : 0 < t) : ‖b t‖ ≤ R := by
    have hxR (s : ℝ) (hs : s ∈ Ι (0 : ℝ) t) : ‖x s‖ ≤ R := by
      rw [uIoc_of_le ht.le] at hs
      have h := norm_sub_le_norm_sub_add_norm_sub (x s) z (0 : H)
      simp only [sub_zero] at h
      exact h.trans (by dsimp [R]; linarith [hxbound s hs.1.le])
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hxR
    rw [sub_zero, abs_of_pos ht] at h
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div, div_le_iff₀ ht]
    exact h
  have hinner (q : H) (t : ℝ) (ht : 0 < t) :
      inner ℝ q (b t) = (∫ s in 0..t, inner ℝ q (x s)) / t := by
    change inner ℝ q (t⁻¹ • ∫ s in 0..t, x s) = _
    have hint : IntervalIntegrable x volume 0 t := (hcont t ht).intervalIntegrable_of_Icc ht.le
    have h := (innerSL ℝ q).intervalIntegral_comp_comm hint
    change (∫ s in 0..t, inner ℝ q (x s)) = inner ℝ q (∫ s in 0..t, x s) at h
    rw [real_inner_smul_right, ← h]
    simp [div_eq_mul_inv, mul_comm]
  have hrel (y w : H) (hw : w ∈ A y) (t : ℝ) (ht : 0 < t) :
      inner ℝ w (b t - y) ≤ ‖x 0 - y‖ ^ 2 / (2 * t) := by
    have h := monotone_orbit_integrated_inequality A hA.1 x hAC hflow 0 t le_rfl ht.le ht y w hw
    simp_rw [inner_sub_right] at h
    rw [intervalIntegral.integral_sub
      ((continuousOn_const.inner (hcont t ht)).intervalIntegrable_of_Icc ht.le)
      intervalIntegrable_const, intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul] at h
    rw [inner_sub_right, hinner w t ht, le_div_iff₀ (by positivity : 0 < 2 * t)]
    have heq : ((∫ s in 0..t, inner ℝ w (x s)) / t - inner ℝ w y) * (2 * t) =
        2 * ((∫ s in 0..t, inner ℝ w (x s)) - t * inner ℝ w y) := by
      field_simp [ht.ne']
    rw [heq]
    linarith [sq_nonneg ‖x t - y‖]
  have hzero (p : H) (hp : ∀ y w, w ∈ A y → inner ℝ w (p - y) ≤ 0) : 0 ∈ A p := by
    let A' : SetValuedOperator H H := fun y ↦ A y ∪ {w | y = p ∧ w = 0}
    have hmono : A'.IsMonotone := by
      intro y v a ha d hd
      rcases ha with ha | ⟨rfl, rfl⟩ <;> rcases hd with hd | ⟨rfl, rfl⟩
      · exact hA.1 a ha d hd
      · rw [sub_zero, ← neg_sub v y, inner_neg_right]
        exact neg_nonneg.mpr (hp y a ha)
      · rw [zero_sub, inner_neg_left]
        exact neg_nonneg.mpr (hp v d hd)
      · simp
    have hsub : A.graph ⊆ A'.graph := by
      rintro ⟨y, w⟩ hw
      exact Or.inl hw
    exact hA.2 A' hmono hsub (show (p, (0 : H)) ∈ A'.graph from Or.inr ⟨rfl, rfl⟩)
  have hsub (τ : ℕ → ℝ) (hτ : ∀ n, 0 < τ n) :
      ∃ p : H, ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (b (τ (σ n)))) atTop (nhds (toWeakSpace ℝ H p)) := by
    obtain ⟨p, -, σ, hσ, hp⟩ :=
      exists_subsequence_tendsto_weakly_mem_of_bounded_isClosed_convex
        (Metric.isBounded_closedBall (x := (0 : H)) (r := R)) Metric.isClosed_closedBall
        (convex_closedBall (0 : H) R) (fun n ↦ b (τ n)) (fun n ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hb (τ n) (hτ n))
    exact ⟨p, σ, hσ, hp⟩
  have hcluster_zero (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) (p : H)
      (hp : Tendsto (fun n ↦ toWeakSpace ℝ H (b (τ n))) atTop (nhds (toWeakSpace ℝ H p))) :
      0 ∈ A p := by
    apply hzero p
    intro y w hw
    have hleft₀ := (weakSpace_continuous_inner_right w).continuousAt.tendsto.comp hp
    have hleft : Tendsto (fun n ↦ inner ℝ w (b (τ n) - y)) atTop
        (nhds (inner ℝ w (p - y))) := by
      simpa only [inner_sub_right, real_inner_comm w] using hleft₀.sub tendsto_const_nhds
    have hinv : Tendsto (fun n ↦ (τ n)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hτ
    have hright : Tendsto (fun n ↦ ‖x 0 - y‖ ^ 2 / (2 * τ n)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm]
        using hinv.const_mul (‖x 0 - y‖ ^ 2 * (2 : ℝ)⁻¹)
    exact le_of_tendsto_of_tendsto hleft hright
      ((hτ.eventually (eventually_gt_atTop (0 : ℝ))).mono fun n hn ↦ hrel y w hw (τ n) hn)
  have hdist_lim (p : H) (hp : 0 ∈ A p) :
      ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - p‖ ^ 2) atTop (nhds l) := by
    let D : ℝ → ℝ := fun t ↦ ‖x (max 0 t) - p‖ ^ 2
    have hDa : Antitone D := fun s t hst ↦ hdist_anti p hp
      (mem_Ici.mpr (le_max_left 0 s)) (mem_Ici.mpr (le_max_left 0 t)) (max_le_max le_rfl hst)
    have hDb : BddBelow (range D) := ⟨0, by rintro _ ⟨t, rfl⟩; exact sq_nonneg _⟩
    exact ⟨_, (tendsto_atTop_ciInf hDa hDb).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by simp [D, max_eq_right ht])⟩
  let τ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hτ₀ : Tendsto τ₀ atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [τ₀]; linarith) tendsto_natCast_atTop_atTop
  have hτ₀pos (n : ℕ) : 0 < τ₀ n := by dsimp [τ₀]; positivity
  obtain ⟨p₀, σ₀, hσ₀, hp₀⟩ := hsub τ₀ hτ₀pos
  have hp₀zero := hcluster_zero (τ₀ ∘ σ₀) (hτ₀.comp hσ₀.tendsto_atTop) p₀ hp₀
  have hunique (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) (p : H)
      (hp : Tendsto (fun n ↦ toWeakSpace ℝ H (b (τ n))) atTop (nhds (toWeakSpace ℝ H p))) :
      p = p₀ := by
    obtain ⟨l, hl⟩ := hdist_lim p (hcluster_zero τ hτ p hp)
    obtain ⟨l₀, hl₀⟩ := hdist_lim p₀ hp₀zero
    let q := p - p₀
    let L := (‖p‖ ^ 2 - ‖p₀‖ ^ 2 - (l - l₀)) / 2
    have hproj : Tendsto (fun t ↦ inner ℝ q (x t)) atTop (nhds L) := by
      have hlim := (tendsto_const_nhds (x := ‖p‖ ^ 2 - ‖p₀‖ ^ 2)).sub (hl.sub hl₀)
      apply (hlim.div_const 2).congr'
      apply Eventually.of_forall
      intro t
      dsimp [q]
      rw [inner_sub_left, norm_sub_sq_real, norm_sub_sq_real]
      rw [real_inner_comm (x t) p, real_inner_comm (x t) p₀]
      ring
    have hmean := monotone_orbit_cesaro_real _ L
      (fun t ht ↦ continuousOn_const.inner (hcont t ht)) hproj
    have havg : Tendsto (fun t ↦ inner ℝ (b t) q) atTop (nhds L) := by
      apply hmean.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← hinner q t ht, real_inner_comm]
    have h₁ := (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hp
    have h₂ := (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hp₀
    have heq : inner ℝ p q = inner ℝ p₀ q :=
      (tendsto_nhds_unique h₁ (havg.comp hτ)).trans
        (tendsto_nhds_unique (havg.comp (hτ₀.comp hσ₀.tendsto_atTop)) h₂)
    have hzero' : inner ℝ q q = 0 := by dsimp [q] at *; rw [inner_sub_left, heq, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero')
  refine ⟨p₀, hp₀zero, ?_⟩
  intro q
  change Tendsto (fun t ↦ inner ℝ (b t) q) atTop (nhds (inner ℝ p₀ q))
  rw [Metric.tendsto_atTop]
  by_contra! hn
  obtain ⟨ε, hε, hbad⟩ := hn
  choose τ hτ hbad' using fun n : ℕ ↦ hbad (τ₀ n)
  have hτlim := tendsto_atTop_mono hτ hτ₀
  obtain ⟨p, σ, hσ, hp⟩ := hsub τ (fun n ↦ (hτ₀pos n).trans_le (hτ n))
  have hpEq := hunique (τ ∘ σ) (hτlim.comp hσ.tendsto_atTop) p hp
  have hpq : Tendsto (fun n ↦ inner ℝ (b (τ (σ n))) q) atTop (nhds (inner ℝ p₀ q)) := by
    rw [← hpEq]
    exact (weakSpace_continuous_inner_right q).continuousAt.tendsto.comp hp
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp hpq) ε hε).exists
  exact (not_lt_of_ge (hbad' (σ n))) hn
