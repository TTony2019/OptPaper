import Mathlib
import Foundation.Hilbert.WeakConvergence
import Foundation.SetValued.MaximalMonotone
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_lem_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_thm_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_1
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_10

namespace Guler1991

open Filter
open scoped Pointwise

private theorem proximal_of_resolvent_cor5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hp : ERealFunction.IsProper f)
    (hc : ConvexFunction ℝ f) {ρ : ℝ} (hρ : 0 < ρ) {u z : H}
    (hz : z ∈ SetValuedOperator.resolvent (ρ • subdifferential f hp hc) u) :
    IsProximalPoint f ρ u z := by
  obtain ⟨a, ha, he⟩ := (SetValuedOperator.mem_resolvent_smul_iff _ _ _ _).mp hz
  have hs : ρ • a = u - z := by rw [← he, add_sub_cancel_left]
  refine ⟨hρ, hp.1, fun w => ?_⟩
  have hquad : ‖z - u‖ ^ 2 / (2 * ρ) ≤ inner ℝ a (w - z) + ‖w - u‖ ^ 2 / (2 * ρ) := by
    rw [norm_sub_rev z u, ← hs, show w - u = (w - z) - ρ • a by rw [hs]; abel,
      norm_sub_sq_real, real_inner_smul_right, real_inner_comm (w - z) a]
    apply (div_le_iff₀ (mul_pos (by norm_num) hρ)).2
    rw [add_mul, div_mul_cancel₀ _ (mul_pos (by norm_num) hρ).ne']
    nlinarith [sq_nonneg ‖w - z‖]
  calc
    _ ≤ (f z + (inner ℝ a (w - z) : EReal)) + ((‖w - u‖ ^ 2 / (2 * ρ) : ℝ) : EReal) := by
      rw [add_assoc, ← EReal.coe_add]
      exact add_le_add_right (EReal.coe_le_coe hquad) _
    _ ≤ _ := add_le_add_left (ha w) _

private theorem subgradient_domain_le_effective_cor5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hp : ERealFunction.IsProper f)
    (hc : ConvexFunction ℝ f) :
    (subdifferential f hp hc).dom ⊆ ERealFunction.effectiveDom f := by
  intro z hz
  obtain ⟨a, ha⟩ := (SetValuedOperator.mem_dom_iff _ _).mp hz
  obtain ⟨w, hw⟩ := hp.2
  have hs := ha w
  change f z + (inner ℝ a (w - z) : EReal) ≤ f w at hs
  refine (ERealFunction.mem_effectiveDom_iff f z).2 ⟨fun h => ?_, hp.1 z⟩
  rw [h, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact (not_le_of_gt ((ERealFunction.mem_dom_iff f w).mp hw)) hs

private theorem closure_subgradient_domain_cor5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hp : ERealFunction.IsProper f) (hc : ConvexFunction ℝ f) (hl : LowerSemicontinuous f)
    {p : H} (hmin : f p = sInf (Set.range f)) :
    closure (ERealFunction.effectiveDom f) = closure (subdifferential f hp hc).dom := by
  let A := subdifferential f hp hc
  have hm := subdifferential_isMaximalMonotone hp hc hl
  have hle (z : H) : f p ≤ f z := hmin.le.trans (sInf_le ⟨z, rfl⟩)
  apply le_antisymm _ (closure_mono (subgradient_domain_le_effective_cor5 hp hc))
  apply closure_minimal _ isClosed_closure
  intro x hx
  have hx_top : f x ≠ ⊤ := ((ERealFunction.mem_effectiveDom_iff f x).mp hx).1
  have hp_top : f p ≠ ⊤ := ne_top_of_le_ne_top hx_top (hle x)
  have hδ : 0 ≤ (f x).toReal - (f p).toReal :=
    sub_nonneg.mpr (EReal.toReal_le_toReal (hle x) (hp.1 p) hx_top)
  apply Metric.mem_closure_iff.2
  intro ε hε
  let δ := (f x).toReal - (f p).toReal
  let ρ := ε ^ 2 / (2 * (δ + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let z := resolvent A hm ρ hρ x
  have hz := A.resolventMap_mem hm ρ hρ x
  obtain ⟨a, ha, _⟩ := (SetValuedOperator.mem_resolvent_smul_iff _ _ _ _).mp hz
  have hzd : z ∈ A.dom := (SetValuedOperator.mem_dom_iff _ _).2 ⟨a, ha⟩
  refine ⟨z, hzd, ?_⟩
  have hs := (proximal_of_resolvent_cor5 hp hc hρ hz).2.2 x
  change f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤ _ at hs
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, EReal.coe_zero,
    add_zero] at hs
  have hh := (add_le_add_left (hle z) ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal)).trans hs
  rw [← EReal.coe_toReal hp_top (hp.1 p), ← EReal.coe_toReal hx_top (hp.1 x),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hh
  have hsq : ‖z - x‖ ^ 2 ≤ 2 * ρ * δ := by
    have h := (div_le_iff₀ (mul_pos (by norm_num) hρ)).mp (show
      ‖z - x‖ ^ 2 / (2 * ρ) ≤ δ by dsimp [δ]; linarith)
    nlinarith only [h]
  have hstrict : 2 * ρ * δ < ε ^ 2 := by
    dsimp [ρ]
    have hden : 0 < δ + 1 := by positivity
    calc
      _ = ε ^ 2 * δ / (δ + 1) := by field_simp
      _ < _ := (div_lt_iff₀ hden).2 (by nlinarith [sq_pos_of_pos hε])
  rw [dist_comm, dist_eq_norm]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).1 (hsq.trans_lt hstrict)

/-- The resolvent product over the empty paper interval is the initial point. -/
private theorem proximalProduct_zero {H : Type*} (J : ℕ → H → H) (x : H) :
    proximalProduct J 1 0 x = x := by
  simp [proximalProduct]

/-- Extending the product interval by one index applies precisely that resolvent. -/
private theorem proximalProduct_succ {H : Type*} (J : ℕ → H → H) (k : ℕ) (x : H) :
    proximalProduct J 1 (k + 1) x = J (k + 1) (proximalProduct J 1 k x) := by
  simp [proximalProduct, List.range_succ]

private theorem proximalProduct_step_cor5 {H : Type*} (J : ℕ → H → H)
    (a b : ℕ) (x : H) :
    proximalProduct J (a + 1) (b + 1) x =
      if a ≤ b then J (b + 1) (proximalProduct J (a + 1) b x)
      else proximalProduct J (a + 1) b x := by
  unfold proximalProduct
  rw [List.range_succ, List.foldl_append]
  simp

private theorem proximalProduct_tail_zero_cor5 {H : Type*} (J : ℕ → H → H)
    (a b : ℕ) (h : b ≤ a) (x : H) : proximalProduct J (a + 1) b x = x := by
  induction b with
  | zero => simp [proximalProduct]
  | succ b ih =>
      rw [proximalProduct_step_cor5, if_neg (by omega)]
      exact ih (by omega)

private theorem proximalTime_clock_cor5 {ρ : ℕ → ℝ}
    (hpos : ∀ k, 0 < ρ (k + 1)) (hσ : Tendsto (proximalTime ρ) atTop atTop) :
    ∃ n : NNReal → ℕ, n 0 = 0 ∧
      (∀ t : NNReal, 0 < t → proximalTime ρ (n t - 1) < t ∧ t ≤ proximalTime ρ (n t)) ∧
      Monotone n ∧ Tendsto n atTop atTop ∧
      n = fun t : NNReal => Nat.find (hσ.eventually_ge_atTop (t : ℝ)).exists := by
  let n (t : NNReal) := Nat.find (hσ.eventually_ge_atTop (t : ℝ)).exists
  have hspec (t : NNReal) : (t : ℝ) ≤ proximalTime ρ (n t) :=
    Nat.find_spec (hσ.eventually_ge_atTop (t : ℝ)).exists
  have hzero : n 0 = 0 := by
    apply Nat.eq_zero_of_le_zero (Nat.find_min' _ ?_)
    simp [proximalTime]
  have hmono : Monotone n := fun s t hst =>
    Nat.find_min' _ ((NNReal.coe_le_coe.mpr hst).trans (hspec t))
  have hσmono : Monotone (proximalTime ρ) := (strictMono_nat_of_lt_succ fun k => by
    simp only [proximalTime, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hpos k)).monotone
  refine ⟨n, hzero, fun t ht => ⟨?_, hspec t⟩, hmono, ?_, rfl⟩
  · have hnt : n t ≠ 0 := by
      intro he
      have hh := hspec t
      rw [he, show proximalTime ρ 0 = 0 by simp [proximalTime]] at hh
      exact (NNReal.coe_pos.mpr ht).not_ge hh
    exact lt_of_not_ge (Nat.find_min _ (by omega : n t - 1 < n t))
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (Real.toNNReal (proximalTime ρ k + 1))] with t ht
    have ht' : proximalTime ρ k + 1 ≤ (t : ℝ) :=
      (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ht)
    by_contra! hn
    linarith [hspec t, hσmono hn.le]

private theorem proximal_weak_limit_cor5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hp : ERealFunction.IsProper f) (hc : ConvexFunction ℝ f) (hl : LowerSemicontinuous f)
    {p : H} (hmin : f p = sInf (Set.range f)) {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (ht : Tendsto (proximalTime ρ) atTop atTop) :
    ∃ z, f z = sInf (Set.range f) ∧
      Tendsto (fun n => toWeakSpace ℝ H (P.x n)) atTop (nhds (toWeakSpace ℝ H z)) := by
  let A := subdifferential f hp hc
  have hm := subdifferential_isMaximalMonotone hp hc hl
  have hzero (x : H) : (0 : H) ∈ A x ↔ f x = sInf (Set.range f) := by
    change (∀ w, f x + (inner ℝ (0 : H) (w - x) : EReal) ≤ f w) ↔ _
    simp only [inner_zero_left, EReal.coe_zero, add_zero]
    exact ⟨fun h => le_antisymm (le_sInf (by rintro _ ⟨w, rfl⟩; exact h w))
      (sInf_le ⟨x, rfl⟩), fun h w => h.le.trans (sInf_le ⟨w, rfl⟩)⟩
  have hdist (w : H) (hw : w ∈ minimizers f) :
      Antitone (fun n => ‖P.x n - w‖) := by
    apply antitone_nat_of_succ_le
    intro n
    have hres := proximalResidual_eq_yosidaApproximation hp hc hl P n
    have hfix : w = resolvent A hm (ρ (n + 1)) (P.positive n) w :=
      (eq_resolvent_iff A hm _ (P.positive n) _ _).2
        ⟨0, (hzero w).2 hw, by simp⟩
    rw [hres.1]
    nth_rw 1 [hfix]
    exact A.resolvent_selection_nonexpansive_single hm.1 (P.positive n)
      (A.resolventMap hm _ (P.positive n)) (A.resolventMap_mem hm _ (P.positive n)) _ _
  have hdistLim (w : H) (hw : w ∈ minimizers f) :
      ∃ l, Tendsto (fun n => ‖P.x n - w‖) atTop (nhds l) :=
    ⟨_, tendsto_atTop_ciInf (hdist w hw) ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩⟩
  have hbound (w : H) (hw : w ∈ minimizers f) (n : ℕ) :
      ‖P.x n - w‖ ≤ ‖P.x 0 - w‖ := hdist w hw (Nat.zero_le n)
  let r (n : ℕ) : H := if hn : 0 < n then proximalResidual P ⟨n, hn⟩ else 0
  have hmem (n : ℕ) (hn : 0 < n) : r n ∈ A (P.x n) := by
    have hs := P.step (n - 1)
    rw [Nat.sub_add_cancel hn] at hs
    simpa only [r, dif_pos hn, proximalResidual] using
      (proximalPoint_subdifferential_resolvent hp hc hs).1
  have hrbound (n : ℕ) (hn : 0 < n) : ‖r n‖ ≤ ‖p - P.x 0‖ / proximalTime ρ n := by
    have hres (k : ℕ+) : proximalResidual P k ∈ A (P.x k) := by
      simpa only [r, dif_pos k.pos] using hmem k k.pos
    have hpzero := (hzero p).2 hmin
    simpa using (proximal_residual_estimate f A hp hl hc rfl ρ P.x r _ P rfl
      (fun k => dif_pos (Nat.succ_pos k)) (fun _ => rfl) hres p 0
      ((SetValuedOperator.mem_dom_iff A p).2 ⟨0, hpzero⟩) ⟨hpzero, by simp⟩ n hn).2
  have hr0 : Tendsto r atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp ht).const_mul ‖p - P.x 0‖
    simp only [mul_zero] at h
    apply squeeze_zero_norm' _ h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simpa only [div_eq_mul_inv] using hrbound n hn
  have hcluster (w : H)
      (hw : IsSequentialClusterPt (fun n => toWeakSpace ℝ H (P.x n)) (toWeakSpace ℝ H w)) :
      w ∈ minimizers f := by
    obtain ⟨φ, hφ, hw⟩ := hw
    apply (hzero w).1
    have hs := (tendsto_add_atTop_nat 1)
    exact maximal_monotone_graph_weak_strong_closed A hm (fun m => P.x (φ (m + 1)))
      (fun m => r (φ (m + 1))) w 0 (hw.comp hs)
      (hr0.comp (hφ.tendsto_atTop.comp hs))
      (fun m => hmem _ ((hφ (Nat.lt_succ_self m)).trans_le' (Nat.zero_le _)))
  have hbdd : Bornology.IsBounded (Set.range P.x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖P.x 0 - p‖ + ‖p‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    calc
      ‖P.x n‖ = ‖P.x n - p + p‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (hbound p hmin n) _)
  obtain ⟨z, hz⟩ := (weaklyConvergent_iff_bounded_and_atMostOne_weakSequentialClusterPoint P.x).2
    ⟨hbdd, fun _ _ hy hz => weak_cluster_point_eq_of_convergent_distances hdistLim hcluster hy hz⟩
  exact ⟨z, hcluster z ⟨id, strictMono_id, hz⟩, hz⟩

private theorem trajectory_from_products_cor5 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hp : ERealFunction.IsProper f)
    (hc : ConvexFunction ℝ f) (ρ : ℕ → ℝ) (hpos : ∀ i, 0 < ρ (i + 1))
    (J : ℕ → H → H)
    (hJ : ∀ i z, 0 < i → J i z ∈ SetValuedOperator.resolvent (ρ i • subdifferential f hp hc) z)
    (a : ℕ) (x : H) :
    ∃ P : ProximalPointTrajectory f (fun i => ρ (a + i)),
      ∀ k, P.x k = proximalProduct J (a + 1) (a + k) x := by
  let X (k : ℕ) := proximalProduct J (a + 1) (a + k) x
  have hsucc (k : ℕ) : X (k + 1) = J (a + (k + 1)) (X k) := by
    simp only [X, ← Nat.add_assoc, proximalProduct_step_cor5, if_pos (Nat.le_add_right a k)]
  have hstep (k : ℕ) : IsProximalPoint f (ρ (a + (k + 1))) (X k) (X (k + 1)) := by
    rw [hsucc]
    exact proximal_of_resolvent_cor5 hp hc (hpos (a + k)) (hJ _ _ (by omega))
  refine ⟨⟨X, fun k => hpos (a + k), hstep, ?_⟩, fun _ => rfl⟩
  intro k z hz
  apply ((proximalPoint_subdifferential_resolvent hp hc (hstep k)).2 z).1
  refine ⟨_, (proximalPoint_subdifferential_resolvent hp hc hz).1, ?_⟩
  have hρ : ρ (a + (k + 1)) ≠ 0 := (hpos (a + k)).ne'
  rw [smul_smul, mul_inv_cancel₀ hρ, one_smul]
  abel

private theorem offset_error_bound_cor5 (E : NNReal → NNReal → ℝ) (T : NNReal)
    (hT : 0 < T) (K : ℝ) (hK : 0 ≤ K)
    (hsplit : ∀ a b c, E a (b + c) ≤ E a b + E (a + b) c)
    (hlocal : ∀ a b, b ≤ T + a → E a b ≤ K / Real.sqrt (↑(T + a) : ℝ)) :
    ∀ a b, E a b ≤ 4 * K / Real.sqrt (↑(T + a) : ℝ) := by
  have hbounded (m : ℕ) : ∀ a b : NNReal, b ≤ (m : NNReal) * (T + a) →
      E a b ≤ 4 * K / Real.sqrt (↑(T + a) : ℝ) := by
    induction m with
    | zero =>
      intro a b hb
      have h : b ≤ T + a := (by simpa using hb : b ≤ 0).trans bot_le
      exact (hlocal a b h).trans
        (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    | succ m ih =>
      intro a b hb
      let r := T + a
      have hr : (0 : ℝ) < r := NNReal.coe_pos.mpr (hT.trans_le le_self_add)
      by_cases h : b ≤ r
      · exact (hlocal a b h).trans
          (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      · have hrb : r ≤ b := le_of_not_ge h
        have hadd : r + (b - r) = b := add_tsub_cancel_of_le hrb
        have hdouble : T + (a + r) = r + r := (add_assoc T a r).symm
        have hrest : b - r ≤ (m : NNReal) * (T + (a + r)) := by
          have hb' : (b : ℝ) ≤ ((m : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hb
          rw [hdouble, ← NNReal.coe_le_coe, NNReal.coe_sub hrb]
          push_cast
          nlinarith only [hb', mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hr.le]
        have hroot : 4 * Real.sqrt (r : ℝ) ≤ 3 * Real.sqrt (↑(r + r) : ℝ) := by
          change 4 * Real.sqrt (r : ℝ) ≤ 3 * Real.sqrt ((r : ℝ) + r)
          have h₁ := Real.sq_sqrt hr.le
          have h₂ := Real.sq_sqrt (add_nonneg hr.le hr.le)
          by_contra! hc
          have hsum : 0 ≤ 4 * Real.sqrt (r : ℝ) + 3 * Real.sqrt ((r : ℝ) + r) := by positivity
          nlinarith only [h₁, h₂, hr, mul_nonneg (sub_nonneg.mpr hc.le) hsum]
        have hratio : 4 * K / Real.sqrt (↑(r + r) : ℝ) ≤ 3 * K / Real.sqrt (r : ℝ) := by
          apply (div_le_div_iff₀ (Real.sqrt_pos.2 (by push_cast; positivity))
            (Real.sqrt_pos.2 hr)).2
          simpa only [mul_right_comm _ K] using mul_le_mul_of_nonneg_right hroot hK
        have htail := ih (a + r) (b - r) hrest
        rw [hdouble] at htail
        calc
          E a b ≤ E a r + E (a + r) (b - r) := by
            simpa only [hadd] using hsplit a r (b - r)
          _ ≤ K / Real.sqrt (r : ℝ) + 3 * K / Real.sqrt (r : ℝ) :=
            add_le_add (hlocal a r le_rfl) (htail.trans hratio)
          _ = 4 * K / Real.sqrt (r : ℝ) := by ring
  intro a b
  have hp : (0 : ℝ) < ↑(T + a) := NNReal.coe_pos.mpr (hT.trans_le le_self_add)
  obtain ⟨m, hm⟩ := exists_nat_gt ((b : ℝ) / ↑(T + a))
  exact hbounded m a b (by exact_mod_cast ((div_lt_iff₀ hp).mp hm).le)

private theorem offset_semigroup_approximation_cor5 {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hp : ERealFunction.IsProper f) (hc : ConvexFunction ℝ f)
    (hl : LowerSemicontinuous f) {p : H} (hmin : f p = sInf (Set.range f))
    (ρ : ℕ → ℝ) (hpos : ∀ i, 0 < ρ (i + 1)) (L : ℝ) (hL : 0 ≤ L)
    (hρL : ∀ i, ρ (i + 1) ≤ L)
    (A : SetValuedOperator H H) (hA : A = subdifferential f hp hc)
    (C : Set H) (hC : C = closure A.dom) (U : ContractiveEvolutionSystem C)
    (S : ContractiveSemigroup C) (hS : IsGeneratedMildSemigroup A S)
    (J : ℕ → H → H) (n : NNReal → ℕ)
    (hnzero : n 0 = 0) (hnmono : Monotone n)
    (hntime : ∀ t : NNReal, 0 < t → proximalTime ρ (n t - 1) < t ∧ t ≤ proximalTime ρ (n t))
    (hJ : ∀ i z, 0 < i → J i z ∈ SetValuedOperator.resolvent (ρ i • A) z)
    (hU : ∀ t s (z : C), s ≤ t → (U.toFun t s z : H) = proximalProduct J (n s + 1) (n t) z)
    (x : C) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : NNReal) (y : A.dom), (y : H) = (S.toFun T x : H) ∧
      ∀ t : NNReal, dist (U.toFun t 0 ⟨y, hC ▸ subset_closure y.property⟩ : H)
        (S.toFun (T + t) x : H) < ε := by
  subst C
  have hzero : (0 : H) ∈ A p := by
    rw [hA]
    intro w
    change f p + (inner ℝ (0 : H) (w - p) : EReal) ≤ f w
    simpa only [inner_zero_left, EReal.coe_zero, add_zero] using
      hmin.le.trans (sInf_le ⟨w, rfl⟩)
  have hpdom : p ∈ A.dom := (SetValuedOperator.mem_dom_iff A p).2 ⟨0, hzero⟩
  have hleast : IsLeastNormElement A p 0 := ⟨hzero, by simp⟩
  let D := ‖p - (x : H)‖
  let K := 2 * (L + 1) * D
  have hK : 0 ≤ K := by dsimp [K, D]; positivity
  let R := max (L + 1) ((4 * K / ε + 1) ^ 2)
  have hR : 0 < R := (show 0 < L + 1 by linarith).trans_le (le_max_left _ _)
  let T : NNReal := ⟨R, hR.le⟩
  have hT : 0 < T := NNReal.coe_pos.2 hR
  have hTL : L ≤ (T : ℝ) := by
    change L ≤ R
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hdecay (s : NNReal) (hs : 0 < s) :
      ∃ v, IsLeastNormElement A (S.toFun s x : H) v ∧ ‖v‖ ≤ D / (s : ℝ) := by
    obtain ⟨v, hv, _, hrate⟩ :=
      proximal_to_semigroup_error_vanishes f A hp hl hc hA S hS s hs x p 0 x.property hpdom hleast
    exact ⟨v, hv, by simpa only [norm_zero, zero_add] using hrate⟩
  have hclock (s : NNReal) :
      (s : ℝ) ≤ proximalTime ρ (n s) ∧ proximalTime ρ (n s) ≤ (s : ℝ) + L := by
    by_cases hs : 0 < s
    · obtain ⟨hprev, hnext⟩ := hntime s hs
      have hn : 0 < n s := by
        by_contra! h
        have hz : n s = 0 := by omega
        exact (NNReal.coe_pos.mpr hs).not_ge (by simpa [hz, proximalTime] using hnext)
      have heq : n s - 1 + 1 = n s := by omega
      have hstep : proximalTime ρ (n s - 1 + 1) =
          proximalTime ρ (n s - 1) + ρ (n s - 1 + 1) := by
        simp only [proximalTime, Finset.sum_range_succ]
      have hle := hρL (n s - 1)
      rw [heq] at hstep hle
      exact ⟨hnext, by linarith⟩
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
      simp [hs0, hnzero, proximalTime, hL]
  let E (a b : NNReal) :=
    ‖(U.toFun (a + b) a (S.toFun (T + a) x) : H) - S.toFun (T + a + b) x‖
  have hsplit (a b c : NNReal) : E a (b + c) ≤ E a b + E (a + b) c := by
    dsimp [E]
    rw [← add_assoc a b c, ← add_assoc (T + a) b c, ← add_assoc T a b]
    rw [← U.composition a (a + b) (a + b + c) _ le_self_add le_self_add]
    calc
      _ ≤ ‖(U.toFun (a + b + c) (a + b) (U.toFun (a + b) a (S.toFun (T + a) x)) : H) -
              U.toFun (a + b + c) (a + b) (S.toFun (T + a + b) x)‖ +
            ‖(U.toFun (a + b + c) (a + b) (S.toFun (T + a + b) x) : H) -
              S.toFun (T + a + b + c) x‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (U.toFun (a + b + c) (a + b) (U.toFun (a + b) a (S.toFun (T + a) x)) : H)
          (U.toFun (a + b + c) (a + b) (S.toFun (T + a + b) x) : H)
          (S.toFun (T + a + b + c) x : H)
      _ ≤ _ := add_le_add (U.contractive _ _ _ _ le_self_add) le_rfl
  have hlocal (a b : NNReal) (hb : b ≤ T + a) :
      E a b ≤ K / Real.sqrt (↑(T + a) : ℝ) := by
    let r := T + a
    have hr : 0 < r := hT.trans_le le_self_add
    have hr' : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
    have hrL : L ≤ (r : ℝ) := hTL.trans (NNReal.coe_le_coe.mpr le_self_add)
    let z := S.toFun r x
    obtain ⟨v, hv, hrate⟩ := hdecay r hr
    have hz : (z : H) ∈ A.dom := (SetValuedOperator.mem_dom_iff A _).2 ⟨v, hv.1⟩
    have hab : n a ≤ n (a + b) := hnmono le_self_add
    let k := n (a + b) - n a
    have hk : n a + k = n (a + b) := Nat.add_sub_of_le hab
    obtain ⟨P, hP⟩ := trajectory_from_products_cor5 hp hc ρ hpos J
      (by simpa only [hA] using hJ) (n a) z
    have hx0 : (z : H) = P.x 0 := by
      simpa only [Nat.add_zero, proximalProduct_interval_id] using (hP 0).symm
    let σ := proximalTime (fun i => ρ (n a + i))
    have hshift (j : ℕ) : σ j = intervalTime ρ (n a) (n a + j) := by
      induction j with
      | zero => simp [σ, proximalTime, intervalTime]
      | succ j ih =>
        have hstep (ρ' : ℕ → ℝ) (i : ℕ) :
            proximalTime ρ' (i + 1) = proximalTime ρ' i + ρ' (i + 1) := by
          simp only [proximalTime, Finset.sum_range_succ]
        change proximalTime (fun i => ρ (n a + i)) (j + 1) = _
        rw [hstep, ← show σ j = proximalTime (fun i => ρ (n a + i)) j from rfl, ih]
        rw [← Nat.add_assoc]
        simp only [intervalTime, hstep]
        ring
    have hσ : σ k = intervalTime ρ (n a) (n (a + b)) := by rw [hshift, hk]
    have hσ0 : 0 ≤ σ k := hσ ▸ intervalTime_nonneg ρ hpos hab
    have hmesh : mesh (fun i => ρ (n a + i)) k ≤ L := by
      unfold mesh
      split_ifs
      · apply Finset.sup'_le
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have heq : n a + j - 1 + 1 = n a + j := by omega
        simpa only [heq] using hρL (n a + j - 1)
      · exact hL
    have herr : |σ k - (b : ℝ)| ≤ L := by
      rw [hσ, intervalTime]
      have hlo := (hclock (a + b)).1
      have hhi := (hclock (a + b)).2
      push_cast at hlo hhi
      exact abs_le.2 ⟨by linarith [(hclock a).2], by linarith [(hclock a).1]⟩
    have hσle : σ k ≤ (r : ℝ) + L := by
      linarith [(abs_le.mp herr).2, NNReal.coe_le_coe.mpr hb]
    have hsquare : (σ k - (b : ℝ)) ^ 2 ≤ L ^ 2 := by
      obtain ⟨hlow, hupp⟩ := abs_le.mp herr
      nlinarith [mul_nonneg (sub_nonneg.mpr hupp) (show 0 ≤ L + (σ k - (b : ℝ)) by linarith)]
    have hroot : Real.sqrt ((σ k - (b : ℝ)) ^ 2 + mesh (fun i => ρ (n a + i)) k * σ k) ≤
        2 * (L + 1) * Real.sqrt (r : ℝ) := by
      have hsq : (σ k - (b : ℝ)) ^ 2 + mesh (fun i => ρ (n a + i)) k * σ k ≤
          (2 * (L + 1)) ^ 2 * (r : ℝ) := by
        calc
          _ ≤ L ^ 2 + L * ((r : ℝ) + L) := add_le_add hsquare
            ((mul_le_mul_of_nonneg_right hmesh hσ0).trans
              (mul_le_mul_of_nonneg_left hσle hL))
          _ ≤ 3 * L * (r : ℝ) := by
            nlinarith [mul_nonneg hL (sub_nonneg.mpr hrL)]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg L]) hr'.le
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hpro := (proximal_semigroup_estimates A f _ hp hl hc hA P S hS
      P.x σ k k le_rfl b 0 (mesh _ k) z v rfl hx0 (fun _ => rfl) rfl hz hv).1
    rw [hP, hk, ← hU _ _ z le_self_add] at hpro
    have hsemigroup : S.toFun b z = S.toFun (T + a + b) x := by
      change S.toFun b (S.toFun (T + a) x) = _
      calc
        _ = S.toFun (b + (T + a)) x := (S.map_add b (T + a) x).symm
        _ = _ := by rw [add_comm b (T + a)]
    have hmul := mul_le_mul hroot hrate (norm_nonneg v) (by positivity :
      0 ≤ 2 * (L + 1) * Real.sqrt (r : ℝ))
    change E a b ≤ K / Real.sqrt (r : ℝ)
    dsimp only [E]
    rw [← hsemigroup]
    refine hpro.trans (hmul.trans_eq ?_)
    dsimp [K]
    have hcancel : Real.sqrt (r : ℝ) / (r : ℝ) = (Real.sqrt (r : ℝ))⁻¹ := by
      apply (div_eq_iff hr'.ne').2
      calc
        _ = (Real.sqrt (r : ℝ))⁻¹ * Real.sqrt (r : ℝ) ^ 2 := by
          rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hr').ne', one_mul]
        _ = _ := by rw [Real.sq_sqrt hr'.le]
    calc
      _ = 2 * (L + 1) * D * (Real.sqrt (r : ℝ) / (r : ℝ)) := by ring
      _ = _ := by rw [hcancel, div_eq_mul_inv]
  obtain ⟨v, hv, _⟩ := hdecay T hT
  let y : A.dom := ⟨S.toFun T x, (SetValuedOperator.mem_dom_iff A _).2 ⟨v, hv.1⟩⟩
  refine ⟨T, y, rfl, fun t => ?_⟩
  have happrox := offset_error_bound_cor5 E T hT K hK hsplit hlocal 0 t
  rw [add_zero] at happrox
  have hrpos : 0 < 4 * K / ε + 1 := by positivity
  have hrsqrt : 4 * K / ε + 1 ≤ Real.sqrt (T : ℝ) := by
    convert Real.sqrt_le_sqrt (le_max_right (L + 1) ((4 * K / ε + 1) ^ 2)) using 1
    exact (Real.sqrt_sq hrpos.le).symm
  have hbound : 4 * K / Real.sqrt (T : ℝ) < ε := by
    apply (div_lt_iff₀ (hrpos.trans_le hrsqrt)).2
    have hlt : 4 * K / ε < Real.sqrt (T : ℝ) := (lt_add_one _).trans_le hrsqrt
    simpa only [mul_comm] using (div_lt_iff₀ hε).1 hlt
  have heq : dist (U.toFun t 0 ⟨y, subset_closure y.property⟩ : H) (S.toFun (T + t) x : H) =
      E 0 t := by simp [E, dist_eq_norm, y]
  exact heq ▸ happrox.trans_lt hbound

/-- Corrected Corollary 5.1, with `l²` represented by Lean's `lp` space.
The printed statement omits divergence of the accumulated proximal times.
Theorem 5.1 requires this hypothesis, and Remark 2.1 gives strong convergence
when the cumulative time is finite. -/
theorem proximal_point_weak_not_strong_example : ∃ (f : lp (fun _ : ℕ ↦ ℝ) 2 → EReal),
    ERealFunction.IsProper f ∧ LowerSemicontinuous f ∧ ConvexFunction ℝ f ∧
    ∀ (rho : ℕ → ℝ), (∀ k, 0 < rho (k+1)) → BddAbove (Set.range rho) →
    Filter.Tendsto (proximalTime rho) Filter.atTop Filter.atTop →
    ∃ (x xstar : lp (fun _ : ℕ ↦ ℝ) 2) (trajectory : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
    x ∈ ERealFunction.effectiveDom f ∧ trajectory 0 = x ∧
    (∀ k, IsProximalPoint f (rho (k + 1)) (trajectory k) (trajectory (k + 1))) ∧
    Filter.Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (trajectory n)) Filter.atTop
      (nhds (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xstar)) ∧
      ¬ Filter.Tendsto trajectory Filter.atTop (nhds xstar) ∧ f xstar = sInf (Set.range f) := by
  rcases baillon_weak_not_strong_example with
    ⟨f, x₀, xstar, A, S, hproper, hclosed, hconvex, hA, hS, hx₀, hmin, hweakS, hnotstrongS⟩
  refine ⟨f, hproper, hclosed, hconvex, ?_⟩
  intro rho hpositive hbounded hσ
  rcases hbounded with ⟨Λ, hΛrange⟩
  let Λ' : ℝ := max Λ 0
  have hΛ_nonneg : 0 ≤ Λ' := le_max_right _ _
  have hΛ : ∀ k, rho (k + 1) ≤ Λ' := by
    intro k
    exact le_trans (hΛrange ⟨k + 1, rfl⟩) (le_max_left _ _)
  subst A
  let A := subdifferential f hproper hconvex
  let C := closure (ERealFunction.effectiveDom f)
  have hC : C = closure A.dom := closure_subgradient_domain_cor5 hproper hconvex hclosed hmin
  have hmax := subdifferential_isMaximalMonotone hproper hconvex hclosed
  obtain ⟨n, hnzero, hntime, hnmono, hntendsto, hndef⟩ := proximalTime_clock_cor5 hpositive hσ
  let J : ℕ → _ → _
    | 0 => id
    | k + 1 => A.resolventMap hmax (rho (k + 1)) (hpositive k)
  have hJ (i : ℕ) (z : _) (hi : 0 < i) : J i z ∈ SetValuedOperator.resolvent (rho i • A) z := by
    cases i with
    | zero => omega
    | succ k => exact A.resolventMap_mem hmax _ (hpositive k) z
  let U₀ := proximalEvolution f hproper hconvex hclosed rho hpositive hσ
  have hU₀ (t s : NNReal) (z : _) :
      (U₀.toFun t s ⟨z, Set.mem_univ _⟩ : _) = proximalProduct J (n s + 1) (n t) z := by
    rw [hndef]
    rfl
  have hprod (a b : ℕ) (z : C) : proximalProduct J (a + 1) b z ∈ C := by
    by_cases hab : b ≤ a
    · rw [proximalProduct_tail_zero_cor5 J a b hab]
      exact z.property
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      rw [proximalProduct_step_cor5, if_pos (by omega)]
      obtain ⟨v, hv, _⟩ := (SetValuedOperator.mem_resolvent_smul_iff _ _ _ _).mp
        (hJ (k + 1) (proximalProduct J (a + 1) k z) (Nat.succ_pos k))
      exact subset_closure (subgradient_domain_le_effective_cor5 hproper hconvex
        ((SetValuedOperator.mem_dom_iff _ _).2 ⟨v, hv⟩))
  let U : ContractiveEvolutionSystem C :=
    { convex := by
        apply Convex.closure
        intro x hx y hy a b ha hb hab
        obtain ⟨r, hr⟩ := (ERealFunction.mem_effectiveDom_iff_exists_real f x).mp hx
        obtain ⟨q, hq⟩ := (ERealFunction.mem_effectiveDom_iff_exists_real f y).mp hy
        have hineq := hconvex x y a b ha hb hab
        rw [hr, hq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hineq
        exact (ERealFunction.mem_effectiveDom_iff _ _).2
          ⟨ne_top_of_le_ne_top (EReal.coe_ne_top _) hineq, hproper.1 _⟩
      toFun := fun t s z => ⟨proximalProduct J (n s + 1) (n t) z, hprod _ _ z⟩
      identity := by
        intro t z
        apply Subtype.ext
        exact proximalProduct_tail_zero_cor5 J _ _ le_rfl z
      composition := by
        intro r s t z hrs hst
        apply Subtype.ext
        simpa only [hU₀] using congrArg Subtype.val (U₀.composition r s t
          ⟨(z : _), Set.mem_univ _⟩ hrs hst)
      contractive := by
        intro s t x y hst
        simpa only [hU₀] using U₀.contractive s t
          ⟨(x : _), Set.mem_univ _⟩ ⟨(y : _), Set.mem_univ _⟩ hst }
  have hUS := proximal_evolution_is_asymptotic_semigroup f hproper hclosed hconvex xstar hmin
    rho hpositive Λ' hΛ_nonneg hΛ hσ A rfl C hC U S hS J n hnzero hntime hJ
    (fun _ _ _ _ => rfl)
  have hpassty := (passty_equivalence A hmax C hC U S hS hUS).1
  by_contra hnone
  have hσ0 : Tendsto (proximalTime (fun i => rho (0 + i))) atTop atTop := by simpa using hσ
  let xB : C := ⟨x₀, hx₀⟩
  let sOrbit (t : NNReal) : lp (fun _ : ℕ ↦ ℝ) 2 := S.toFun t xB
  have hsCauchy : CauchySeq sOrbit := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    have hδ : 0 < ε / 3 := by positivity
    obtain ⟨T, y, _, happ⟩ := offset_semigroup_approximation_cor5 hproper hconvex hclosed hmin
      rho hpositive Λ' hΛ_nonneg hΛ A rfl C hC U S hS J n hnzero hnmono hntime hJ
      (fun _ _ _ _ => rfl) xB (ε / 3) hδ
    let yC : C := ⟨y, hC ▸ subset_closure y.property⟩
    obtain ⟨P, hP⟩ := trajectory_from_products_cor5 hproper hconvex rho hpositive J hJ 0 y
    have hstart : P.x 0 = (y : _) := by simpa [proximalProduct_zero] using hP 0
    obtain ⟨z, hzmin, hzweak⟩ := proximal_weak_limit_cor5 hproper hconvex hclosed hmin P hσ0
    have hzstrong : Tendsto P.x atTop (nhds z) := by
      by_contra hnstrong
      exact hnone ⟨y, z, P.x, subgradient_domain_le_effective_cor5 hproper hconvex y.property,
        hstart, (fun k => by simpa only [Nat.zero_add] using P.step k), hzweak, hnstrong, hzmin⟩
    have htraj (t : NNReal) : (U.toFun t 0 yC : _) = P.x (n t) := by
      change proximalProduct J (n 0 + 1) (n t) y = P.x (n t)
      simpa only [hnzero, Nat.zero_add] using (hP (n t)).symm
    have hUStrong : Tendsto (fun t : NNReal => (U.toFun t 0 yC).val) atTop (nhds z) :=
      (hzstrong.comp hntendsto).congr (fun t => (htraj t).symm)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hUStrong.cauchy_map (ε / 3) hδ
    refine ⟨T + N, fun a ha b hb => ?_⟩
    have haT : T ≤ a := le_self_add.trans ha
    have hbT : T ≤ b := le_self_add.trans hb
    have hNa : N ≤ a - T := (le_tsub_iff_left haT).2 ha
    have hNb : N ≤ b - T := (le_tsub_iff_left hbT).2 hb
    have hua := happ (a - T)
    have hub := happ (b - T)
    rw [add_tsub_cancel_of_le haT] at hua
    rw [add_tsub_cancel_of_le hbT] at hub
    apply lt_of_le_of_lt
      (dist_triangle4 (sOrbit a) (U.toFun (a - T) 0 yC : _)
        (U.toFun (b - T) 0 yC : _) (sOrbit b))
    rw [dist_comm (sOrbit a)]
    linarith [hN (a - T) hNa (b - T) hNb]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hsCauchy
  have hzwe := (toWeakSpaceCLM ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).continuous.continuousAt.tendsto.comp hz
  have heq := (toWeakSpace ℝ _).injective (tendsto_nhds_unique hzwe hweakS)
  exact hnotstrongS (heq ▸ hz)
end Guler1991
