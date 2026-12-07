import Mathlib
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.lem_2
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.thm_7
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_4
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_def_5
import TheoremLib.Attouch_Fadili_Kungurtsev_Hessian_damping_2023.items.ext_lem_1
namespace AttouchFadiliKungurtsevHessianDamping2023

private theorem implicit_opial_for_time_sequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Set H) (hS : S.Nonempty) (x : ℝ → H)
    (hdist : ∀ z ∈ S, ∃ l : ℝ, Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, (∃ u : ℕ → ℝ, Filter.Tendsto u Filter.atTop Filter.atTop ∧
      ∀ v : H, Filter.Tendsto (fun n ↦ inner ℝ (x (u n)) v) Filter.atTop
        (nhds (inner ℝ z v))) → z ∈ S)
    (τ : ℕ → ℝ) (hτ : Filter.Tendsto τ Filter.atTop Filter.atTop) :
    ∃ z ∈ S, Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) := by
  refine opial_lemma hS (fun n ↦ x (τ n)) ?_ ?_
  · intro z hz
    rcases hdist z hz with ⟨l, hl⟩
    exact ⟨l, by simpa [Function.comp_def] using hl.comp hτ⟩
  · intro z hz
    rcases hz.exists_subseq_tendsto with ⟨φ, hφ, hφweak⟩
    let ψ : ℕ → ℝ := τ ∘ φ
    have hψ : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
      simpa [ψ, Function.comp_def] using hτ.comp hφ.tendsto_atTop
    have hψweak : ∀ v : H, Filter.Tendsto (fun n ↦ inner ℝ (x (ψ n)) v)
        Filter.atTop (nhds (inner ℝ z v)) := by
      simpa [ψ, Function.comp_def] using
        (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (τ (φ n))) z).1 hφweak
    exact hcluster z ⟨ψ, hψ, hψweak⟩

private theorem implicit_real_tendsto_atTop_of_all_divergent_sequences {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop →
      Filter.Tendsto (f ∘ t) Filter.atTop (nhds a)) :
    Filter.Tendsto f Filter.atTop (nhds a) := by
  by_contra hf
  rw [Metric.tendsto_atTop] at hf
  push Not at hf
  rcases hf with ⟨ε, hε, hbad⟩
  choose s hs_ge hs_bad using hbad
  let t : ℕ → ℝ := fun n ↦ s n
  have ht : Filter.Tendsto t Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨N, fun n hn ↦ le_trans (le_trans hN (Nat.cast_le.2 hn)) (hs_ge n)⟩
  have hconv := h t ht
  rw [Metric.tendsto_atTop] at hconv
  rcases hconv ε hε with ⟨N, hN⟩
  exact (not_lt_of_ge (hs_bad N)) (by simpa [Function.comp, t] using hN N le_rfl)

private theorem implicit_interleave_tendsto_atTop (t : ℕ → ℝ)
    (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n : ℕ ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  obtain ⟨N, hN⟩ := exists_nat_ge R
  rcases (Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop R))) with ⟨M, hM⟩
  refine ⟨2 * max N M, ?_⟩
  intro k hk
  have hdiv : max N M ≤ k / 2 := by omega
  by_cases he : Even k
  · simp [he]
    exact le_trans hN (Nat.cast_le.2 (le_trans (le_max_left _ _) hdiv))
  · simp [he]
    exact hM _ (le_trans (le_max_right _ _) hdiv)

private theorem implicit_continuous_opial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℝ → H) (S : Set H)
    (hS : S.Nonempty) (hdist : ∀ z ∈ S, ∃ l,
      Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l))
    (hcluster : ∀ z, (∃ tₙ : ℕ → ℝ, Filter.Tendsto tₙ Filter.atTop Filter.atTop ∧
      ∀ y : H, Filter.Tendsto (fun n ↦ inner ℝ (x (tₙ n)) y) Filter.atTop
        (nhds (inner ℝ z y))) → z ∈ S) :
    ∃ z ∈ S, ∀ y, Filter.Tendsto (fun t ↦ inner ℝ (x t) y) Filter.atTop
      (nhds (inner ℝ z y)) := by
  have hnat : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨z, hzS, hz_nat⟩ := implicit_opial_for_time_sequence S hS x hdist hcluster
    (fun n : ℕ ↦ (n : ℝ)) hnat
  have hall : ∀ t : ℕ → ℝ, Filter.Tendsto t Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) Filter.atTop
        (nhds (toWeakSpace ℝ H z)) := by
    intro t ht
    let q : ℕ → ℝ := fun n ↦ if Even n then ((n / 2 : ℕ) : ℝ) else t (n / 2)
    have hq : Filter.Tendsto q Filter.atTop Filter.atTop := by
      simpa [q] using implicit_interleave_tendsto_atTop t ht
    obtain ⟨w, hwS, hqweak⟩ := implicit_opial_for_time_sequence S hS x hdist hcluster q hq
    have hEven : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hOdd : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun N ↦ ⟨N, fun n hn ↦ by omega⟩
    have hq_even : ∀ n : ℕ, q (2 * n) = (n : ℝ) := by
      intro n
      simp only [q, if_pos (even_two_mul n)]
      norm_cast
      omega
    have hq_odd : ∀ n : ℕ, q (2 * n + 1) = t n := by
      intro n
      simp only [q, if_neg (Nat.not_even_two_mul_add_one n)]
      congr 1
      omega
    have hnat_w : Filter.Tendsto (fun n : ℕ ↦ toWeakSpace ℝ H (x (n : ℝ)))
        Filter.atTop (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hEven using 1
      ext n
      simp [Function.comp, hq_even]
    have hzw : z = w := (toWeakSpace ℝ H).injective (tendsto_nhds_unique hz_nat hnat_w)
    have ht_w : Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x (t n))) Filter.atTop
        (nhds (toWeakSpace ℝ H w)) := by
      convert hqweak.comp hOdd using 1
      ext n
      simp [Function.comp, hq_odd]
    simpa [hzw] using ht_w
  refine ⟨z, hzS, ?_⟩
  intro y
  apply implicit_real_tendsto_atTop_of_all_divergent_sequences
  intro t ht
  exact (weakConvergence_iff_forall_tendsto_inner_right (fun n ↦ x (t n)) z).1 (hall t ht) y

private theorem implicit_cluster_mem_minimizers
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (gradf : H → H) (x dx : ℝ → H) (β : ℝ → ℝ)
    (hbelow : BddBelow (Set.range f))
    (hsupport : ∀ u z, f u + inner ℝ (gradf u) (z - u) ≤ f z)
    (hgap : Filter.Tendsto (fun t => f (x t + β t • dx t) - sInf (Set.range f))
      Filter.atTop (nhds 0))
    (hshift : Filter.Tendsto (fun t => β t • dx t) Filter.atTop (nhds 0))
    {z : H} (hz : IsWeakSequentialClusterPoint x z) : z ∈ minimizers f := by
  rcases hz with ⟨τ, hτ, hxτ⟩
  have hsτ : Filter.Tendsto (fun n => β (τ n) • dx (τ n)) Filter.atTop (nhds 0) :=
    hshift.comp hτ
  have hyτ : Filter.Tendsto
      (fun n => toWeakSpace ℝ H (x (τ n) + β (τ n) • dx (τ n))) Filter.atTop
      (nhds (toWeakSpace ℝ H z)) := by
    apply (weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) _ z).2
    intro v
    have hxv := (weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) _ z).1 hxτ v
    have hsv : Filter.Tendsto (fun n => inner ℝ (β (τ n) • dx (τ n)) v) Filter.atTop
        (nhds 0) := by
      simpa using (Filter.Tendsto.inner hsτ tendsto_const_nhds)
    simpa [inner_add_left] using hxv.add hsv
  have hfy : Filter.Tendsto (fun n => f (x (τ n) + β (τ n) • dx (τ n))) Filter.atTop
      (nhds (sInf (Set.range f))) := by
    have hg := hgap.comp hτ
    have hc : Filter.Tendsto (fun _ : ℕ => sInf (Set.range f)) Filter.atTop
        (nhds (sInf (Set.range f))) := tendsto_const_nhds
    convert hg.add hc using 1
    · ext n
      simp [Function.comp]
    · simp
  have hinner : Filter.Tendsto
      (fun n => inner ℝ (gradf z) (x (τ n) + β (τ n) • dx (τ n) - z)) Filter.atTop
      (nhds 0) := by
    have hy := (weakConvergence_iff_forall_tendsto_inner_right (𝓗 := H) _ z).1 hyτ (gradf z)
    have hc : Filter.Tendsto (fun _ : ℕ => inner ℝ z (gradf z)) Filter.atTop
        (nhds (inner ℝ z (gradf z))) := tendsto_const_nhds
    simpa [real_inner_comm, inner_sub_right] using hy.sub hc
  have hle : f z ≤ sInf (Set.range f) := by
    have hleft : Filter.Tendsto
        (fun n => f z + inner ℝ (gradf z) (x (τ n) + β (τ n) • dx (τ n) - z))
        Filter.atTop (nhds (f z)) := by
      simpa using (tendsto_const_nhds.add hinner)
    apply le_of_tendsto_of_tendsto hleft hfy
    filter_upwards with n
    exact hsupport z (x (τ n) + β (τ n) • dx (τ n))
  exact (le_antisymm hle (csInf_le hbelow ⟨z, rfl⟩))

open Filter MeasureTheory Set

private theorem implicit_distance_upper_of_corrected_limit {s c l : ℝ}
    (hs : 0 < s) (hc : 0 < c) (w dw : ℝ → ℝ)
    (hw : ∀ t, HasDerivAt w (dw t) t)
    (hlim : Tendsto (fun t => w t + t * dw t / c) atTop (nhds l)) :
    ∀ u > l, ∀ᶠ t in atTop, w t < u := by
  intro u hu
  obtain ⟨v, hlv, hvu⟩ := exists_between hu
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 v hlv)
  let a := max s T
  -- The integrating factor converts the eventual upper bound into monotonicity.
  let W : ℝ → ℝ := fun t => t ^ c * (w t - v)
  have hW (t : ℝ) (ht : t ∈ Ici a) : HasDerivAt W
      (c * t ^ (c - 1) * (w t + t * dw t / c - v)) t := by
    have ht0 : 0 < t := hs.trans_le ((le_max_left s T).trans ht)
    convert (Real.hasDerivAt_rpow_const (p := c) (Or.inl ht0.ne')).mul
      ((hw t).sub_const v) using 1
    rw [Real.rpow_sub_one ht0.ne']
    field_simp
    ring
  have hanti : AntitoneOn W (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun t ht => (hW t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hW t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Ici a := interior_subset ht
      have ht0 : 0 < t := hs.trans_le ((le_max_left s T).trans ht')
      rw [(hW t ht').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc.le (Real.rpow_nonneg ht0.le _))
        (sub_nonpos.mpr (hT t ((le_max_right s T).trans ht')).le)
  have hdecay : Tendsto (fun t : ℝ => W a / t ^ c) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hc)
  filter_upwards [eventually_ge_atTop a, (tendsto_order.mp hdecay).2 (u - v)
    (sub_pos.mpr hvu)] with t ht hsmall
  have ht0 : 0 < t := hs.trans_le ((le_max_left s T).trans ht)
  have hcomp : w t - v ≤ W a / t ^ c :=
    (le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).2 (by
      simpa only [W, mul_comm] using hanti (mem_Ici.mpr (le_refl a)) ht ht)
  linarith

private theorem implicit_distance_limit {s α : ℝ} (hs : 0 < s) (hα : 1 < α)
    (w dw ddw g : ℝ → ℝ) (hw : ∀ t, HasDerivAt w (dw t) t)
    (hdw : ∀ t, HasDerivAt dw (ddw t) t)
    (hddw : ContinuousOn ddw (Ici s)) (hg : IntegrableOn g (Ici s))
    (hlower : ∃ C, ∀ t ∈ Ici s, C ≤ t * dw t + (α - 1) * w t)
    (hdamp : ∀ t ∈ Ici s, t * ddw t + α * dw t ≤ g t) :
    ∃ l, Tendsto w atTop (nhds l) := by
  -- Subtracting the integral of the majorant makes the corrected distance antitone.
  let k : ℝ → ℝ := fun t => t * dw t + (α - 1) * w t
  let dk : ℝ → ℝ := fun t => t * ddw t + α * dw t
  let G : ℝ → ℝ := fun t => ∫ u in s..t, g u
  have hk (t : ℝ) : HasDerivAt k (dk t) t := by
    convert ((hasDerivAt_id t).mul (hdw t)).add ((hw t).const_mul (α - 1)) using 1
    simp only [dk, id_eq, one_mul]
    ring
  have hdk : ContinuousOn dk (Ici s) :=
    (continuous_id.continuousOn.mul hddw).add
      (continuous_const.mul (continuous_iff_continuousAt.mpr (fun t => (hdw t).continuousAt))).continuousOn
  have hG : Tendsto G atTop (nhds (∫ u in Ioi s, g u)) :=
    intervalIntegral_tendsto_integral_Ioi s (hg.mono_set Ioi_subset_Ici_self) tendsto_id
  have hint (a b : ℝ) (ha : s ≤ a) (hab : a ≤ b) : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hg.mono_set (fun _ ht => ha.trans ht.1.le))
  have hanti : Antitone (fun t => k (max s t) - G (max s t)) := by
    intro x y hxy
    let a := max s x
    let b := max s y
    have ha : s ≤ a := le_max_left _ _
    have hab : a ≤ b := max_le_max_left s hxy
    have hb : s ≤ b := ha.trans hab
    have hdk_int : IntervalIntegrable dk volume a b :=
      (hdk.mono (fun _ ht => ha.trans ht.1)).intervalIntegrable_of_Icc hab
    have hmono := intervalIntegral.integral_mono_on hab hdk_int (hint a b ha hab)
      (fun t ht => hdamp t (ha.trans ht.1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hk t) hdk_int,
      ← intervalIntegral.integral_interval_sub_left (hint s b le_rfl hb) (hint s a le_rfl ha)] at hmono
    change k b - k a ≤ G b - G a at hmono
    change k b - G b ≤ k a - G a
    linarith
  obtain ⟨C, hC⟩ := hlower
  have hkG : ∃ m, Tendsto (fun t => k (max s t) - G (max s t)) atTop (nhds m) := by
    rcases tendsto_atTop_of_antitone hanti with hbot | hfin
    · let M := ∫ u in Ioi s, g u
      have hGupper := (tendsto_order.mp hG).2 (M + 1) (by dsimp [M]; linarith)
      have hbot' := hbot.eventually (eventually_le_atBot (C - (M + 1)))
      have hfalse : ∀ᶠ t : ℝ in atTop, False := by
        filter_upwards [eventually_ge_atTop s, hGupper, hbot'] with t ht hGt hbt
        rw [max_eq_right ht] at hbt
        have := hC t ht
        change C ≤ k t at this
        linarith
      obtain ⟨A, hA⟩ := eventually_atTop.mp hfalse
      exact (hA A le_rfl).elim
    · exact hfin
  obtain ⟨m, hm⟩ := hkG
  have hk_lim : Tendsto k atTop (nhds (m + ∫ u in Ioi s, g u)) := by
    apply (hm.add hG).congr'
    filter_upwards [eventually_ge_atTop s] with t ht
    simp [max_eq_right ht]
  let c := α - 1
  let l := (m + ∫ u in Ioi s, g u) / c
  have hc : 0 < c := sub_pos.mpr hα
  have hlim : Tendsto (fun t => w t + t * dw t / c) atTop (nhds l) := by
    apply (hk_lim.div_const c).congr'
    exact Eventually.of_forall fun t => by
      change (t * dw t + c * w t) / c = w t + t * dw t / c
      field_simp
      ring
  have hlim_neg : Tendsto (fun t => -w t + t * (-dw t) / c) atTop (nhds (-l)) := by
    apply hlim.neg.congr'
    exact Eventually.of_forall fun t => by ring
  refine ⟨l, tendsto_order.mpr ⟨?_, implicit_distance_upper_of_corrected_limit hs hc w dw hw hlim⟩⟩
  intro u hu
  filter_upwards [implicit_distance_upper_of_corrected_limit hs hc (fun t => -w t)
    (fun t => -dw t) (fun t => (hw t).neg) hlim_neg (-u) (neg_lt_neg hu)] with t ht
  exact neg_lt_neg_iff.mp ht

private theorem implicit_integrable_loss_of_prefix (s : ℝ) (loss : ℝ → ℝ)
    (hcont : ContinuousOn loss (Ici s)) (hnonneg : ∀ t ∈ Ici s, 0 ≤ loss t)
    {K : ℝ} (hbound : ∀ T, s ≤ T → (∫ t in s..T, loss t) ≤ K) :
    IntegrableOn loss (Ici s) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (l := atTop) K s
    (b := fun n : ℕ => s + n)
  · intro n
    have hs : s ≤ s + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs)
  · simpa [add_comm] using tendsto_atTop_add_const_right atTop s tendsto_natCast_atTop_atTop
  · filter_upwards [] with n
    have hs : s ≤ s + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg n)
    convert hbound _ hs using 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun t ht => Real.norm_of_nonneg (hnonneg t ht.1)

private theorem implicit_integrable_loss {s : ℝ} (E dE loss q : ℝ → ℝ)
    (hE : ∀ t ∈ Ici s, HasDerivAt E (dE t) t)
    (hE_nonneg : ∀ t ∈ Ici s, 0 ≤ E t)
    (hdE : ContinuousOn dE (Ici s))
    (hloss : ContinuousOn loss (Ici s)) (hloss_nonneg : ∀ t ∈ Ici s, 0 ≤ loss t)
    (hq : ContinuousOn q (Ici s)) (hq_nonneg : ∀ t ∈ Ici s, 0 ≤ q t)
    (hq_int : IntegrableOn q (Ici s))
    (hineq : ∀ t ∈ Ici s, dE t + loss t ≤ (1 + E t) * q t) :
    (∃ M ≥ 0, ∀ t ∈ Ici s, E t ≤ M) ∧ IntegrableOn loss (Ici s) := by
  have hE_cont : ContinuousOn E (Ici s) :=
    fun t ht => (hE t ht).continuousAt.continuousWithinAt
  have hQ (T : ℝ) (hT : s ≤ T) : (∫ t in s..T, q t) ≤ ∫ t in Ici s, q t := by
    rw [intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_set hq_int
      (ae_restrict_of_forall_mem measurableSet_Ici hq_nonneg)
      (Eventually.of_forall fun t ht => ht.1.le)
  have hlog_int (T : ℝ) (hT : s ≤ T) :
      IntervalIntegrable (fun t => dE t / (1 + E t)) volume s T :=
    ((hdE.div (continuous_const.continuousOn.add hE_cont)
      (fun t ht => by change 1 + E t ≠ 0; linarith [hE_nonneg t ht])).mono
      (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT
  have hlog (T : ℝ) (hT : s ≤ T) :
      Real.log (1 + E T) ≤ Real.log (1 + E s) + ∫ t in Ici s, q t := by
    have hmono := intervalIntegral.integral_mono_on hT (hlog_int T hT)
      ((hq.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hT)
      (fun t ht => (div_le_iff₀ (by linarith [hE_nonneg t ht.1])).2
        (by linarith [hineq t ht.1, hloss_nonneg t ht.1]))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (1 + E t))
      (fun t ht => (hE t (uIcc_of_le hT ▸ ht).1).const_add 1 |>.log
        (by linarith [hE_nonneg t (uIcc_of_le hT ▸ ht).1])) (hlog_int T hT)] at hmono
    linarith [hQ T hT]
  let M := Real.exp (Real.log (1 + E s) + ∫ t in Ici s, q t)
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hM (t : ℝ) (ht : t ∈ Ici s) : E t ≤ M := by
    have h := Real.exp_le_exp.mpr (hlog t ht)
    rw [Real.exp_log (by linarith [hE_nonneg t ht] : 0 < 1 + E t)] at h
    exact (le_add_of_nonneg_left zero_le_one).trans h
  refine ⟨⟨M, hM0, hM⟩, ?_⟩
  have hprefix (T : ℝ) (hT : s ≤ T) :
      (∫ t in s..T, loss t) ≤ (1 + M) * (∫ t in Ici s, q t) + E s := by
    have hdi : IntervalIntegrable dE volume s T :=
      (hdE.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hli : IntervalIntegrable loss volume s T :=
      (hloss.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hqi : IntervalIntegrable q volume s T :=
      (hq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT
    have hmono := intervalIntegral.integral_mono_on hT (hdi.add hli)
      (hqi.const_mul (1 + M)) (fun t ht => (hineq t ht.1).trans
        (mul_le_mul_of_nonneg_right (add_le_add_right (hM t ht.1) 1) (hq_nonneg t ht.1)))
    rw [intervalIntegral.integral_add hdi hli, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hE t (uIcc_of_le hT ▸ ht).1) hdi] at hmono
    linarith [hE_nonneg T hT, mul_le_mul_of_nonneg_left (hQ T hT) (by positivity : 0 ≤ 1 + M)]
  exact implicit_integrable_loss_of_prefix s loss hloss hloss_nonneg hprefix

private theorem implicit_forced_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α γ κ L : ℝ) (f : H → ℝ) (gradf : H → H) (β : ℝ → ℝ)
    (e x dx ddx : ℝ → H) (z : H)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hβ : ∀ t > 0, β t = γ + κ / t)
    (hgradf : ∀ u, HasGradientAt f (gradf u) u)
    (hlip : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hsupport : ∀ u v, f u + inner ℝ (gradf u) (v - u) ≤ f v)
    (hz : IsMinOn f univ z)
    (he : ContinuousOn e (Ici t₀))
    (hxd : ∀ t, HasDerivAt x (dx t) t)
    (hdxd : ∀ t, HasDerivAt dx (ddx t) t)
    (htraj : ∀ t ∈ Ici t₀,
      ddx t + (α / t) • dx t + gradf (x t + β t • dx t) + e t = 0)
    (hweight : ∃ A ≥ t₀, IntegrableOn (fun t => (t + L * t ^ 2) * ‖e t‖) (Ici A)) :
    ∃ s ≥ t₀, (∀ t ∈ Ici s, 0 < β t) ∧
      (∃ C, ∀ t ∈ Ici s, f (x t + β t • dx t) - f z ≤ C / t ^ 2) ∧
      BddAbove (range (fun t : Ici s => (t : ℝ) * ‖dx t‖)) ∧
      BddAbove (range (fun t : Ici s => ‖x t - z‖)) ∧
      IntegrableOn (fun t => t * ‖e t‖) (Ici s) ∧
      IntegrableOn (fun t => t ^ 2 * ‖gradf (x t + β t • dx t)‖ ^ 2) (Ici s) ∧
      IntegrableOn (fun t => t * ‖dx t‖ ^ 2) (Ici s) := by
  let b := (α + 1) / 2
  let k := α - 1 - b
  have hb : 2 < b := by dsimp [b]; linarith
  have hk : 0 < k := by dsimp [k, b]; linarith
  let p : ℝ → H := fun t => x t - z
  let v := dx
  let y : ℝ → H := fun t => x t + β t • v t
  let G : ℝ → H := fun t => gradf (y t)
  let gap : ℝ → ℝ := fun t => f (y t) - f z
  let Q : ℝ → H := fun t => b • p t + t • v t
  let D : ℝ → ℝ := fun t => -κ / t + (b - α) * β t
  let E : ℝ → ℝ := fun t => t ^ 2 * gap t + ‖Q t‖ ^ 2 / 2 + b * k * ‖p t‖ ^ 2 / 2
  let F : ℝ → H := fun t => t • Q t + (t ^ 2 * β t) • G t
  let dE : ℝ → ℝ := fun t =>
    2 * t * gap t - b * t * inner ℝ (G t) (y t - z) +
      t * D t * inner ℝ (G t) (v t) -
      t ^ 2 * β t * ‖G t‖ ^ 2 - k * t * ‖v t‖ ^ 2 - inner ℝ (F t) (e t)
  have hgap (t : ℝ) : 0 ≤ gap t := sub_nonneg.mpr (hz (mem_univ (y t)))
  have hsupport' (t : ℝ) : gap t ≤ inner ℝ (G t) (y t - z) := by
    have h := hsupport (y t) z
    rw [← neg_sub (y t) z, inner_neg_right] at h
    dsimp [gap, G]
    linarith
  have hgradz : gradf z = 0 := by
    have hz' : IsLocalMin f z := hz.isLocalMin Filter.univ_mem
    have h := (hgradf z).hasFDerivAt.fderiv.symm.trans hz'.fderiv_eq_zero
    have hzsq : ‖gradf z‖ ^ 2 = 0 := by
      simpa [real_inner_self_eq_norm_sq] using congrArg (fun l : H →L[ℝ] ℝ => l (gradf z)) h
    simpa using hzsq
  have hβd (t : ℝ) (ht : 0 < t) : HasDerivAt β (-κ / t ^ 2) t := by
    have hd := (hasDerivAt_const t κ).div (hasDerivAt_id t) ht.ne'
    apply ((show HasDerivAt (fun u : ℝ => κ / u) (-κ / t ^ 2) t by
      simpa using hd).const_add γ).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with u hu
    exact hβ u hu
  have hEd (t : ℝ) (ht₀t : t ∈ Ici t₀) : HasDerivAt E (dE t) t := by
    have ht := ht₀.trans_le ht₀t
    have hxt := hxd t
    have hvd := hdxd t
    have hp := hxt.sub_const z
    have hode : ddx t = -((α / t) • v t + G t + e t) := by
      apply eq_neg_of_add_eq_zero_left
      simpa only [v, y, G, add_assoc] using htraj t ht₀t
    have hQd : HasDerivAt Q (-(k • v t) - t • G t - t • e t) t := by
      convert (hp.const_smul b).add ((hasDerivAt_id t).smul hvd) using 1
      simp only [hode, id_eq, one_smul, smul_neg, smul_add, smul_smul]
      rw [mul_div_cancel₀ α ht.ne']
      dsimp [k]
      module
    have hyd : HasDerivAt y
        ((1 - κ / t ^ 2 - α / t * β t) • v t - β t • G t - β t • e t) t := by
      convert hxt.add ((hβd t ht).smul hvd) using 1
      simp only [hode, smul_neg, smul_add, smul_smul]
      change _ = v t + _
      module
    have hgapd := ((hgradf (y t)).hasFDerivAt.comp_hasDerivAt t hyd).sub_const (f z)
    have hcalc := (((hasDerivAt_id t).pow 2).mul hgapd).add
      (hQd.norm_sq.div_const 2) |>.add (hp.norm_sq.const_mul (b * k / 2))
    have hyz : y t - z = p t + β t • v t := by dsimp [p, y]; abel
    convert hcalc using 1
    · ext u
      dsimp [E, gap]
      ring
    · dsimp [dE, F, D, Q]
      rw [hyz]
      simp only [inner_add_left, inner_add_right, inner_sub_right,
        inner_neg_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, pow_one]
      rw [real_inner_comm (p t) (G t), real_inner_comm (v t) (G t)]
      change _ = 2 * t * 1 * gap t + t ^ 2 *
        ((1 - κ / t ^ 2 - α / t * β t) * inner ℝ (v t) (G t) -
          β t * inner ℝ (G t) (G t) - β t * inner ℝ (G t) (e t)) + _ +
        b * k / 2 * (2 * inner ℝ (p t) (v t))
      rw [real_inner_self_eq_norm_sq]
      field_simp [ht.ne']
      ring
  -- Once β is bounded below, its gradient term absorbs the mixed term.
  have hinv : Tendsto (fun t : ℝ => κ / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hβlim : Tendsto β atTop (nhds γ) := by
    apply (show Tendsto (fun t => γ + κ / t) atTop (nhds γ) by
      simpa using (tendsto_const_nhds.add hinv)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hβ t ht).symm
  have hDlim : Tendsto (fun t => |D t|) atTop (nhds |(b - α) * γ|) := by
    simpa only [D, neg_div, neg_zero, zero_add] using (hinv.neg.add (hβlim.const_mul (b - α))).abs
  let B := γ + 1
  let J := |(b - α) * γ| + 1
  obtain ⟨A, hA, hwi⟩ := hweight
  have htail : ∀ᶠ t in atTop, A ≤ t ∧ 1 ≤ t ∧ γ / 2 < β t ∧ β t < B ∧
      |D t| < J ∧ J ^ 2 / γ / (k / 2) ≤ t := by
    filter_upwards [eventually_ge_atTop A, eventually_ge_atTop (1 : ℝ),
      (tendsto_order.mp hβlim).1 (γ / 2) (by linarith),
      (tendsto_order.mp hβlim).2 B (by dsimp [B]; linarith),
      (tendsto_order.mp hDlim).2 J (by dsimp [J]; linarith),
      eventually_ge_atTop (J ^ 2 / γ / (k / 2))] with t htA ht1 hβlo hβhi hD htJ
    exact ⟨htA, ht1, hβlo, hβhi, hD, htJ⟩
  obtain ⟨s, hs⟩ := eventually_atTop.mp htail
  have hsA := (hs s le_rfl).1
  have hst₀ := hA.trans hsA
  have htpos (t : ℝ) (ht : t ∈ Ici s) : 0 < t := ht₀.trans_le (hst₀.trans ht)
  let loss : ℝ → ℝ := fun t => γ / 4 * (t ^ 2 * ‖G t‖ ^ 2) + k / 2 * (t * ‖v t‖ ^ 2)
  have hE0 (t : ℝ) (_ht : t ∈ Ici s) : 0 ≤ E t := by
    have := hgap t
    have : 0 ≤ b * k := mul_nonneg (by linarith) hk.le
    dsimp [E]
    positivity
  have hdecay (t : ℝ) (ht : t ∈ Ici s) : dE t + loss t ≤ -inner ℝ (F t) (e t) := by
    obtain ⟨_, _, hβlo, _, hD, htJ⟩ := hs t ht
    have ht0 := htpos t ht
    have hfirst := mul_le_mul_of_nonneg_left (hsupport' t)
      (show 0 ≤ b * t from mul_nonneg (by linarith) ht0.le)
    have hgap' := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) ht0.le) (hgap t)
    have hβ' := mul_le_mul_of_nonneg_right hβlo.le
      (show 0 ≤ t ^ 2 * ‖G t‖ ^ 2 by positivity)
    have hcross : t * D t * inner ℝ (G t) (v t) ≤ J * (t * ‖G t‖) * ‖v t‖ := by
      calc
        _ ≤ t * |D t * inner ℝ (G t) (v t)| := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
        _ ≤ t * (J * (‖G t‖ * ‖v t‖)) := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hD.le (abs_real_inner_le_norm _ _) (abs_nonneg _)
              ((abs_nonneg _).trans hD.le)) ht0.le
        _ = _ := by ring
    have hYoung : J * (t * ‖G t‖) * ‖v t‖ ≤
        γ / 4 * (t ^ 2 * ‖G t‖ ^ 2) + (J ^ 2 / γ) * ‖v t‖ ^ 2 := by
      apply le_of_mul_le_mul_left (a := γ) _ hγ
      have hsq := sq_nonneg (γ / 2 * (t * ‖G t‖) - J * ‖v t‖)
      field_simp
      nlinarith only [hsq]
    have hvcoeff := (div_le_iff₀ (by positivity : 0 < k / 2)).1 htJ
    have hvbound := mul_le_mul_of_nonneg_right hvcoeff (sq_nonneg ‖v t‖)
    dsimp [dE, loss]
    linarith only [hfirst, hgap', hβ', hcross.trans hYoung, hvbound]
  have hparts (t : ℝ) :
      t ^ 2 * gap t ≤ E t ∧ ‖Q t‖ ^ 2 ≤ 2 * E t ∧
        b * k * ‖p t‖ ^ 2 ≤ 2 * E t := by
    have hg := mul_nonneg (sq_nonneg t) (hgap t)
    have hp := mul_nonneg (mul_nonneg (by linarith : 0 ≤ b) hk.le) (sq_nonneg ‖p t‖)
    have hq := sq_nonneg ‖Q t‖
    dsimp [E]
    exact ⟨by linarith, by linarith, by linarith⟩
  let R := 1 + 2 / (b * k)
  let V := 2 + b * R
  have hbk : 0 < b * k := mul_pos (by linarith) hk
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hQbound (t : ℝ) (ht : t ∈ Ici s) : ‖Q t‖ ≤ 2 * (1 + E t) := by
    nlinarith only [(hparts t).2.1, sq_nonneg (‖Q t‖ - 1)]
  have hpbound (t : ℝ) (ht : t ∈ Ici s) : ‖p t‖ ≤ R * (1 + E t) := by
    have hsq : ‖p t‖ ^ 2 ≤ 2 / (b * k) * E t := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hbk).2 (by simpa [mul_comm] using (hparts t).2.2)
    have h0 := hE0 t ht
    have hcoef := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hbk.le
    dsimp [R]
    nlinarith only [hsq, sq_nonneg (‖p t‖ - 1), h0, hcoef]
  have hvbound (t : ℝ) (ht : t ∈ Ici s) : t * ‖v t‖ ≤ V * (1 + E t) := by
    have hvQ : t • v t = Q t - b • p t := by dsimp [Q]; abel
    calc
      t * ‖v t‖ = ‖t • v t‖ := by rw [norm_smul, Real.norm_of_nonneg (htpos t ht).le]
      _ ≤ ‖Q t‖ + b * ‖p t‖ := by
        rw [hvQ]
        simpa only [norm_smul, Real.norm_of_nonneg (show 0 ≤ b by linarith)] using
          norm_sub_le (Q t) (b • p t)
      _ ≤ 2 * (1 + E t) + b * (R * (1 + E t)) :=
        add_le_add (hQbound t ht) (mul_le_mul_of_nonneg_left (hpbound t ht) (by linarith))
      _ = _ := by dsimp [V]; ring
  let W := R + B * V
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hGbound (t : ℝ) (ht : t ∈ Ici s) : ‖G t‖ ≤ L * (W * (1 + E t)) := by
    have ht1 := (hs t ht).2.1
    have hβ0 : 0 ≤ β t := by have := (hs t ht).2.2.1; linarith
    have hβB := (hs t ht).2.2.2.1.le
    have hv := (le_mul_of_one_le_left (norm_nonneg (v t)) ht1).trans (hvbound t ht)
    have hyz : y t - z = p t + β t • v t := by dsimp [p, y]; abel
    have hn : ‖y t - z‖ ≤ W * (1 + E t) := calc
      ‖y t - z‖ ≤ ‖p t‖ + β t * ‖v t‖ := by
        rw [hyz]
        simpa only [norm_smul, Real.norm_of_nonneg hβ0] using norm_add_le (p t) (β t • v t)
      _ ≤ R * (1 + E t) + B * (V * (1 + E t)) :=
        add_le_add (hpbound t ht)
          (mul_le_mul hβB hv (norm_nonneg _) hB)
      _ = _ := by dsimp [W]; ring
    exact (by simpa [G, hgradz] using hlip (y t) z : ‖G t‖ ≤ L * ‖y t - z‖).trans
      (mul_le_mul_of_nonneg_left hn hL)
  let K := 2 + B * W
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let q : ℝ → ℝ := fun t => K * ((t + L * t ^ 2) * ‖e t‖)
  have hforce (t : ℝ) (ht : t ∈ Ici s) :
      -inner ℝ (F t) (e t) ≤ (1 + E t) * q t := by
    have ht0 := (htpos t ht).le
    have hβ0 : 0 ≤ β t := by have := (hs t ht).2.2.1; linarith
    have hβB := (hs t ht).2.2.2.1.le
    have hE' : 0 ≤ 1 + E t := by linarith [hE0 t ht]
    have hFbound : ‖F t‖ ≤ K * ((1 + E t) * (t + L * t ^ 2)) := calc
      ‖F t‖ ≤ t * ‖Q t‖ + (t ^ 2 * β t) * ‖G t‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0,
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hβ0)]
      _ ≤ t * (2 * (1 + E t)) + (t ^ 2 * B) * (L * (W * (1 + E t))) :=
        add_le_add (mul_le_mul_of_nonneg_left (hQbound t ht) ht0)
          (mul_le_mul (mul_le_mul_of_nonneg_left hβB (sq_nonneg _)) (hGbound t ht)
            (norm_nonneg _) (mul_nonneg (sq_nonneg _) hB))
      _ = (1 + E t) * (2 * t + (B * W) * (L * t ^ 2)) := by ring
       _ ≤ (1 + E t) * (K * (t + L * t ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hE'
        dsimp [K]
        nlinarith only [mul_nonneg (show 0 ≤ B * W by positivity) ht0,
          mul_nonneg hL (sq_nonneg t)]
       _ = _ := by ring
    calc
      _ ≤ |inner ℝ (F t) (e t)| := neg_le_abs _
      _ ≤ ‖F t‖ * ‖e t‖ := abs_real_inner_le_norm _ _
      _ ≤ K * ((1 + E t) * (t + L * t ^ 2)) * ‖e t‖ :=
        mul_le_mul_of_nonneg_right hFbound (norm_nonneg _)
      _ = _ := by dsimp [q]; ring
  have hx : Continuous x :=
    continuous_iff_continuousAt.2 fun t => (hxd t).continuousAt
  have hv : Continuous v :=
    continuous_iff_continuousAt.2 fun t => (hdxd t).continuousAt
  have hβc : ContinuousOn β (Ici s) := fun t ht => (hβd t (htpos t ht)).continuousAt.continuousWithinAt
  have hy : ContinuousOn y (Ici s) := hx.continuousOn.add (hβc.smul hv.continuousOn)
  have hG : ContinuousOn G (Ici s) := by
    have hc : Continuous gradf :=
      (show LipschitzWith ⟨L, hL⟩ gradf from
        LipschitzWith.of_dist_le_mul fun u v => by simpa [dist_eq_norm] using hlip u v).continuous
    exact hc.comp_continuousOn hy
  have hf : Continuous f := continuous_iff_continuousAt.2 fun u => (hgradf u).continuousAt
  have hgc : ContinuousOn gap (Ici s) := (hf.comp_continuousOn hy).sub continuous_const.continuousOn
  have hpc : ContinuousOn p (Ici s) := (hx.sub continuous_const).continuousOn
  have hQc : ContinuousOn Q (Ici s) :=
    (continuous_const.continuousOn.smul hpc).add (continuous_id.continuousOn.smul hv.continuousOn)
  have hFc : ContinuousOn F (Ici s) :=
    (continuous_id.continuousOn.smul hQc).add ((continuous_id.continuousOn.pow 2 |>.mul hβc).smul hG)
  have hec := he.mono (show Ici s ⊆ Ici t₀ from Ici_subset_Ici.mpr hst₀)
  have hDc : ContinuousOn D (Ici s) :=
    (continuous_const.continuousOn.div continuous_id.continuousOn
      (fun t ht => (htpos t ht).ne')).add (continuous_const.continuousOn.mul hβc)
  have hgterm : ContinuousOn (fun t => t ^ 2 * ‖G t‖ ^ 2) (Ici s) :=
    (continuous_id.continuousOn.pow 2).mul (hG.norm.pow 2)
  have hvterm : ContinuousOn (fun t => t * ‖v t‖ ^ 2) (Ici s) :=
    continuous_id.continuousOn.mul (hv.norm.pow 2).continuousOn
  have hdEc : ContinuousOn dE (Ici s) := by
    have hgap_term : ContinuousOn (fun t => 2 * t * gap t) (Ici s) :=
      (continuous_const.continuousOn.mul continuous_id.continuousOn).mul hgc
    have hsupport_term : ContinuousOn (fun t => b * t * inner ℝ (G t) (y t - z)) (Ici s) :=
      (continuous_const.continuousOn.mul continuous_id.continuousOn).mul
        (hG.inner (hy.sub continuous_const.continuousOn))
    have hcross_term := (continuous_id.continuousOn.mul hDc).mul (hG.inner hv.continuousOn)
    have hgrad_term := ((continuous_id.continuousOn.pow 2).mul hβc).mul (hG.norm.pow 2)
    have hvel_term := (continuous_const (y := k)).continuousOn.mul hvterm
    have hvel_term' : ContinuousOn (fun t => k * t * ‖v t‖ ^ 2) (Ici s) := by
      simpa only [mul_assoc] using hvel_term
    exact ((((hgap_term.sub hsupport_term).add hcross_term).sub hgrad_term).sub
      hvel_term').sub (hFc.inner hec)
  have hlc : ContinuousOn loss (Ici s) :=
    (continuous_const.continuousOn.mul hgterm).add (continuous_const.continuousOn.mul hvterm)
  have hl0 (t : ℝ) (ht : t ∈ Ici s) : 0 ≤ loss t := by
    have := htpos t ht
    dsimp [loss]
    positivity
  have hqc : ContinuousOn q (Ici s) := by
    refine continuous_const.continuousOn.mul ?_
    exact (continuous_id.continuousOn.add (continuous_const.continuousOn.mul
      (continuous_id.continuousOn.pow 2))).mul hec.norm
  have hq0 (t : ℝ) (ht : t ∈ Ici s) : 0 ≤ q t := by
    have := htpos t ht
    dsimp [q]
    positivity
  have hwi' := hwi.mono_set (Ici_subset_Ici.mpr hsA)
  obtain ⟨⟨M, hM0, hM⟩, hloss⟩ := implicit_integrable_loss E dE loss q
    (fun t ht => hEd t (hst₀.trans ht)) hE0 hdEc hlc hl0 hqc hq0 (hwi'.const_mul K)
    (fun t ht => (hdecay t ht).trans (hforce t ht))
  refine ⟨s, hst₀, fun t ht => by have := (hs t ht).2.2.1; linarith, ⟨M, ?_⟩,
    ⟨V * (1 + M), ?_⟩, ⟨R * (1 + M), ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    exact (le_div_iff₀ (pow_pos (htpos t ht) 2)).2
      (by rw [mul_comm]; exact (hparts t).1.trans (hM t ht))
  · rintro _ ⟨t, rfl⟩
    exact (hvbound t t.property).trans (mul_le_mul_of_nonneg_left (by linarith [hM t t.property]) hV)
  · rintro _ ⟨t, rfl⟩
    exact (hpbound t t.property).trans (mul_le_mul_of_nonneg_left (by linarith [hM t t.property]) hR)
  · refine hwi'.mono' ((continuous_id.continuousOn.mul hec.norm).aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ici s) measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (htpos t ht).le (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
  · refine (hloss.const_mul (4 / γ)).mono' (hgterm.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ici s) measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (show 0 ≤ t ^ 2 * ‖G t‖ ^ 2 by positivity), div_mul_eq_mul_div]
    dsimp [loss]
    apply (le_div_iff₀ hγ).2
    have := mul_nonneg hk.le (mul_nonneg (htpos t ht).le (sq_nonneg ‖v t‖))
    nlinarith only [this]
  · refine (hloss.const_mul (2 / k)).mono' (hvterm.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ici s) measurableSet_Ici] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (htpos t ht).le (sq_nonneg _)), div_mul_eq_mul_div]
    apply (le_div_iff₀ hk).2
    dsimp [loss]
    have := mul_nonneg hγ.le (mul_nonneg (sq_nonneg t) (sq_nonneg ‖G t‖))
    nlinarith only [this]

/-- Theorem 3.5: weak convergence of the implicit trajectory to a minimizer. -/
theorem theorem_3_5 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ α γ κ L b : ℝ) (f : H → ℝ) (gradf : H → H)
    (a β : ℝ → ℝ) (e x dx ddx : ℝ → H) (xstar : H)
    (ht₀ : 0 < t₀) (hα : 3 < α) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hβ : ∀ t > 0, β t = γ + κ / t)
    (ha : ∀ t ∈ Ici t₀, a t = t ^ 2 *
      ((1 - (b * γ) / t - (b * κ) / t ^ 2) /
        (1 - (α * γ) / t - (κ * (α + 1)) / t ^ 2)))
    (hgradf : ∀ z, HasGradientAt f (gradf z) z)
    (hmin : IsMinOn f univ xstar)
    (hx_deriv : ∀ t, HasDerivAt x (dx t) t)
    (hdx_deriv : ∀ t, HasDerivAt dx (ddx t) t)
    (htrajectory : ∀ t ∈ Ici t₀,
      ddx t + (α / t) • dx t + gradf (x t + β t • dx t) + e t = 0)
    (hgrad_lipschitz : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (he_continuous : ContinuousOn e (Ici t₀))
    (hsupport : ∀ u z, f u + inner ℝ (gradf u) (z - u) ≤ f z)
    (hme_integrable : IntegrableOn
      (fun t => max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2)) • e t) (Ici t₀)) :
    ∃ z ∈ minimizers f, Tendsto (fun t => toWeakSpace ℝ H (x t)) atTop
      (nhds (toWeakSpace ℝ H z)) := by
  have hbounded_below : BddBelow (range f) := ⟨f xstar, by
    rintro _ ⟨z, rfl⟩
    exact hmin (mem_univ z)⟩
  have hmin_val : f xstar = sInf (range f) :=
    le_antisymm (le_csInf ⟨f xstar, ⟨xstar, rfl⟩⟩ (by
      rintro _ ⟨z, rfl⟩
      exact hmin (mem_univ z))) (csInf_le hbounded_below ⟨xstar, rfl⟩)
  have hxstar : xstar ∈ minimizers f := hmin_val
  have hinv (c : ℝ) : Tendsto (fun t : ℝ => c / t) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsq : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := by
    simpa [pow_two] using Tendsto.atTop_mul_atTop₀ tendsto_id tendsto_id
  have hinvsq (c : ℝ) : Tendsto (fun t : ℝ => c / t ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hβlim : Tendsto β atTop (nhds γ) := by
    apply (show Tendsto (fun t => γ + κ / t) atTop (nhds γ) by
      simpa using (tendsto_const_nhds.add (hinv κ))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hβ t ht).symm
  have hscaled (u v : ℝ) : Tendsto (fun t : ℝ => 1 - u / t - v / t ^ 2) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub (hinv u)).sub (hinvsq v)
  have halim : Tendsto (fun t => a t / t ^ 2) atTop (nhds 1) := by
    apply (by
      simpa using (hscaled (b * γ) (b * κ)).div (hscaled (α * γ) (κ * (α + 1))) one_ne_zero :
      Tendsto (fun t : ℝ => (1 - (b * γ) / t - (b * κ) / t ^ 2) /
        (1 - (α * γ) / t - (κ * (α + 1)) / t ^ 2)) atTop (nhds 1)).congr'
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [ha t ht, mul_comm (t ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero _ (ht₀.trans_le ht).ne')]
  have htail : ∀ᶠ t in atTop, t₀ ≤ t ∧ 1 / 2 < a t / t ^ 2 ∧ γ / 2 < β t := by
    filter_upwards [eventually_ge_atTop t₀, (tendsto_order.mp halim).1 (1 / 2) (by norm_num),
      (tendsto_order.mp hβlim).1 (γ / 2) (by linarith)] with t ht hta htb
    exact ⟨ht, hta, htb⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp htail
  have ht₀A := (hA A le_rfl).1
  have heA := he_continuous.mono (Ici_subset_Ici.mpr ht₀A)
  have hweight : ∃ A ≥ t₀, IntegrableOn (fun t => (t + L * t ^ 2) * ‖e t‖) (Ici A) := by
    let m : ℝ → ℝ := fun t => max t (max (L * |a t * β t|) (L * |a t| * β t ^ 2))
    refine ⟨A, ht₀A, ((hme_integrable.mono_set (Ici_subset_Ici.mpr ht₀A)).norm.const_mul
      (1 + 4 / γ)).mono' ?_ ?_⟩
    · exact ((continuous_id.continuousOn.add (continuous_const.continuousOn.mul
        (continuous_id.continuousOn.pow 2))).mul heA.norm).aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ici A) measurableSet_Ici] with t ht
      obtain ⟨ht', hat, hbt⟩ := hA t ht
      have ht0 := ht₀.trans_le ht'
      have ht_sq : 0 < t ^ 2 := pow_pos ht0 2
      have hapos := (lt_div_iff₀ ht_sq).1 hat
      have ha_pos : 0 < a t := (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) ht_sq).trans hapos
      have hbpos : 0 < β t := by linarith
      have hmt : t ≤ m t := le_max_left _ _
      have hma : L * |a t * β t| ≤ m t := (le_max_left _ _).trans (le_max_right _ _)
      rw [abs_of_pos (mul_pos ha_pos hbpos)] at hma
      have hml : L * t ^ 2 ≤ 4 / γ * m t := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hγ).2
        have hprod := mul_le_mul hapos.le hbt.le (by positivity) ha_pos.le
        have := mul_le_mul_of_nonneg_left hprod hL
        nlinarith only [this, hma]
      change ‖(t + L * t ^ 2) * ‖e t‖‖ ≤ (1 + 4 / γ) * ‖m t • e t‖
      rw [Real.norm_of_nonneg (by positivity), norm_smul, Real.norm_of_nonneg (ht0.le.trans hmt)]
      calc
        _ ≤ (m t + 4 / γ * m t) * ‖e t‖ :=
          mul_le_mul_of_nonneg_right (add_le_add hmt hml) (norm_nonneg _)
        _ = _ := by ring
  obtain ⟨s, hs₀, hβ_pos, ⟨Cgap, hgap_bound⟩, hscaledVel_bdd, hdist_bdd, hte, hgrad_int,
    hdx_sq_int⟩ := implicit_forced_energy t₀ α γ κ L f gradf β e x dx ddx xstar ht₀ hα hγ hL
      hβ hgradf hgrad_lipschitz hsupport hmin he_continuous hx_deriv hdx_deriv htrajectory hweight
  have hs_pos := ht₀.trans_le hs₀
  have hgap_nonneg : ∀ t, 0 ≤ f (x t + β t • dx t) - sInf (Set.range f) := by
    intro t
    exact sub_nonneg.mpr (csInf_le hbounded_below ⟨x t + β t • dx t, rfl⟩)
  have hgap_zero : Filter.Tendsto
      (fun t => f (x t + β t • dx t) - sInf (Set.range f)) Filter.atTop (nhds 0) := by
    apply squeeze_zero'
    · exact Filter.Eventually.of_forall hgap_nonneg
    · filter_upwards [eventually_ge_atTop s] with t ht
      simpa only [hmin_val] using hgap_bound t ht
    · exact tendsto_const_nhds.div_atTop hsq
  have hdx_zero : Filter.Tendsto dx Filter.atTop (nhds 0) := by
    obtain ⟨Cdx, hCdx⟩ := hscaledVel_bdd
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun t : ℝ => Cdx / t)
    · exact Filter.Eventually.of_forall fun t => norm_nonneg (dx t)
    · filter_upwards [eventually_ge_atTop s] with t ht
      exact (le_div_iff₀ (hs_pos.trans_le ht)).2
        (by rw [mul_comm]; exact hCdx ⟨⟨t, ht⟩, rfl⟩)
    · exact tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hshift : Filter.Tendsto (fun t => β t • dx t) Filter.atTop (nhds 0) := by
    simpa using hβlim.smul hdx_zero
  have hcluster : ∀ z, (∃ tₙ : ℕ → ℝ, Filter.Tendsto tₙ Filter.atTop Filter.atTop ∧
      ∀ y : H, Filter.Tendsto (fun n ↦ inner ℝ (x (tₙ n)) y) Filter.atTop
        (nhds (inner ℝ z y))) → z ∈ minimizers f := by
    intro z hz
    apply implicit_cluster_mem_minimizers f gradf x dx β hbounded_below hsupport hgap_zero hshift
    exact ⟨hz.choose, hz.choose_spec.1, (weakConvergence_iff_forall_tendsto_inner_right _ z).2
      hz.choose_spec.2⟩
  have hdist : ∀ z ∈ minimizers f, ∃ l,
      Filter.Tendsto (fun t ↦ ‖x t - z‖) Filter.atTop (nhds l) := by
    intro z hz
    let y : ℝ → H := fun t => x t + β t • dx t
    let w : ℝ → ℝ := fun t => ‖x t - z‖ ^ 2 / 2
    let dw : ℝ → ℝ := fun t => inner ℝ (dx t) (x t - z)
    let ddw : ℝ → ℝ := fun t => inner ℝ (ddx t) (x t - z) + ‖dx t‖ ^ 2
    obtain ⟨R, hR⟩ := hdist_bdd
    obtain ⟨V, hV⟩ := hscaledVel_bdd
    let C := |R| + ‖xstar - z‖
    let B := γ + |κ| / s
    let g : ℝ → ℝ := fun t =>
      C * (t * ‖e t‖) + B * (t ^ 2 * ‖gradf (y t)‖ ^ 2) +
        (1 + B / s) * (t * ‖dx t‖ ^ 2)
    have hC (t : ℝ) (ht : t ∈ Ici s) : ‖x t - z‖ ≤ C := calc
      ‖x t - z‖ ≤ ‖x t - xstar‖ + ‖xstar - z‖ := by
        simpa only [dist_eq_norm] using dist_triangle (x t) xstar z
      _ ≤ C := add_le_add ((hR ⟨⟨t, ht⟩, rfl⟩).trans (le_abs_self R)) le_rfl
    have hx : Continuous x :=
      continuous_iff_continuousAt.mpr fun t => (hx_deriv t).continuousAt
    have hdx : Continuous dx :=
      continuous_iff_continuousAt.mpr fun t => (hdx_deriv t).continuousAt
    have hdiv (c : ℝ) : ContinuousOn (fun t : ℝ => c / t) (Ici s) :=
      continuous_const.continuousOn.div continuous_id.continuousOn
        (fun t ht => (hs_pos.trans_le ht).ne')
    have hβc : ContinuousOn β (Ici s) := by
      refine ((continuous_const (y := γ)).continuousOn.add (hdiv κ)).congr ?_
      exact fun t ht => hβ t (hs_pos.trans_le ht)
    have hgrad : Continuous gradf := by
      exact (show LipschitzWith ⟨L, hL⟩ gradf from
        LipschitzWith.of_dist_le_mul fun u v => by simpa [dist_eq_norm] using hgrad_lipschitz u v).continuous
    have hy : ContinuousOn y (Ici s) := hx.continuousOn.add (hβc.smul hdx.continuousOn)
    have hode (t : ℝ) (ht : t ∈ Ici s) :
        ddx t = -((α / t) • dx t + gradf (y t) + e t) := by
      have heq := htrajectory t (hs₀.trans ht)
      change ddx t + (α / t) • dx t + gradf (y t) + e t = 0 at heq
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_assoc] using heq
    have hddx : ContinuousOn ddx (Ici s) := by
      refine (((((hdiv α).smul hdx.continuousOn).add
        (hgrad.comp_continuousOn hy)).add
          (he_continuous.mono (Ici_subset_Ici.mpr hs₀))).neg).congr ?_
      exact fun t ht => hode t ht
    have hw (t : ℝ) : HasDerivAt w (dw t) t := by
      have h := (((hx_deriv t).sub_const z).norm_sq).div_const 2
      simpa [w, dw, real_inner_comm] using h
    have hdw (t : ℝ) : HasDerivAt dw (ddw t) t := by
      have h := (hdx_deriv t).inner ℝ ((hx_deriv t).sub_const z)
      simpa [dw, ddw, real_inner_self_eq_norm_sq, add_comm] using h
    have hddw : ContinuousOn ddw (Ici s) :=
      (hddx.inner (hx.sub continuous_const).continuousOn).add (hdx.norm.pow 2).continuousOn
    have hg : IntegrableOn g (Ici s) :=
      ((hte.const_mul C).add (hgrad_int.const_mul B)).add (hdx_sq_int.const_mul (1 + B / s))
    have hlower : ∃ K, ∀ t ∈ Ici s, K ≤ t * dw t + (α - 1) * w t := by
      refine ⟨-(V * C), ?_⟩
      intro t ht
      have ht0 := hs_pos.trans_le ht
      have htV : t * ‖dx t‖ ≤ V := hV ⟨⟨t, ht⟩, rfl⟩
      have hprod := mul_le_mul htV (hC t ht) (norm_nonneg _) ((mul_nonneg ht0.le (norm_nonneg _)).trans htV)
      have habs := abs_real_inner_le_norm (dx t) (x t - z)
      have hinner : -(V * C) ≤ t * dw t := by
        have hle := mul_le_mul_of_nonneg_left ((neg_abs_le (dw t)).trans' (neg_le_neg habs)) ht0.le
        rw [mul_neg, ← mul_assoc] at hle
        linarith
      exact hinner.trans (le_add_of_nonneg_right (mul_nonneg (by linarith) (by dsimp [w]; positivity)))
    have hdamp : ∀ t ∈ Ici s, t * ddw t + α * dw t ≤ g t := by
      intro t ht
      have ht0 : 0 < t := hs_pos.trans_le ht
      have hβB : β t ≤ B := by
        rw [hβ t ht0]
        exact add_le_add (le_refl γ) ((div_le_div_of_nonneg_right (le_abs_self κ) ht0.le).trans
          (div_le_div_of_nonneg_left (abs_nonneg κ) hs_pos ht))
      have hB : 0 ≤ B := (hβ_pos t ht).le.trans hβB
      have hzmin : f z = sInf (range f) := hz
      have hsupport' := hsupport (y t) z
      rw [← neg_sub (y t) z, inner_neg_right, hzmin] at hsupport'
      have hgrad_nonneg : 0 ≤ inner ℝ (gradf (y t)) (y t - z) := by
        linarith [hgap_nonneg t]
      have hshift_eq : y t - z = (x t - z) + β t • dx t := by
        dsimp [y]
        abel
      have hidentity : t * ddw t + α * dw t =
          t * (‖dx t‖ ^ 2 - inner ℝ (gradf (y t)) (y t - z) -
            inner ℝ (e t) (x t - z) + β t * inner ℝ (gradf (y t)) (dx t)) := by
        dsimp [dw, ddw]
        rw [hode t ht, inner_neg_left, inner_add_left, inner_add_left, real_inner_smul_left,
          hshift_eq, inner_add_right, real_inner_smul_right]
        field_simp
        ring
      have herr : -inner ℝ (e t) (x t - z) ≤ C * ‖e t‖ := calc
        -inner ℝ (e t) (x t - z) ≤ |inner ℝ (e t) (x t - z)| := neg_le_abs _
        _ ≤ ‖e t‖ * ‖x t - z‖ := abs_real_inner_le_norm _ _
        _ ≤ C * ‖e t‖ := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
      have hcross : β t * inner ℝ (gradf (y t)) (dx t) ≤
          B * (‖gradf (y t)‖ * ‖dx t‖) := by
        exact (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hβ_pos t ht).le).trans
          (mul_le_mul_of_nonneg_right hβB (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hyoung : t * (‖gradf (y t)‖ * ‖dx t‖) ≤
          t ^ 2 * ‖gradf (y t)‖ ^ 2 + (t * ‖dx t‖ ^ 2) / s := by
        have hvel : ‖dx t‖ ^ 2 ≤ (t * ‖dx t‖ ^ 2) / s :=
          (le_div_iff₀ hs_pos).2 (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht (sq_nonneg _))
        nlinarith [sq_nonneg (t * ‖gradf (y t)‖ - ‖dx t‖),
          sq_nonneg (t * ‖gradf (y t)‖), sq_nonneg ‖dx t‖]
      rw [hidentity]
      have hfirst := mul_le_mul_of_nonneg_left
        (show ‖dx t‖ ^ 2 - inner ℝ (gradf (y t)) (y t - z) - inner ℝ (e t) (x t - z) +
            β t * inner ℝ (gradf (y t)) (dx t) ≤
            ‖dx t‖ ^ 2 + C * ‖e t‖ + B * (‖gradf (y t)‖ * ‖dx t‖) by linarith) ht0.le
      calc
        _ ≤ t * (‖dx t‖ ^ 2 + C * ‖e t‖ + B * (‖gradf (y t)‖ * ‖dx t‖)) := hfirst
        _ = t * ‖dx t‖ ^ 2 + C * (t * ‖e t‖) + B * (t * (‖gradf (y t)‖ * ‖dx t‖)) := by ring
        _ ≤ t * ‖dx t‖ ^ 2 + C * (t * ‖e t‖) +
            B * (t ^ 2 * ‖gradf (y t)‖ ^ 2 + (t * ‖dx t‖ ^ 2) / s) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hyoung hB)
        _ = g t := by dsimp [g]; ring
    obtain ⟨l, hl⟩ := implicit_distance_limit hs_pos (by linarith) w dw ddw g hw hdw hddw hg hlower hdamp
    refine ⟨Real.sqrt (2 * l), ?_⟩
    apply ((Real.continuous_sqrt.tendsto (2 * l)).comp (hl.const_mul 2)).congr'
    exact Eventually.of_forall fun t => by
      change Real.sqrt (2 * (‖x t - z‖ ^ 2 / 2)) = ‖x t - z‖
      rw [show 2 * (‖x t - z‖ ^ 2 / 2) = ‖x t - z‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨z, hz, hweak⟩ :=
    implicit_continuous_opial x (minimizers f) ⟨xstar, hxstar⟩ hdist hcluster
  refine ⟨z, hz, (weakConvergence_iff_forall_tendsto_inner_right x z).2 hweak⟩
end AttouchFadiliKungurtsevHessianDamping2023
