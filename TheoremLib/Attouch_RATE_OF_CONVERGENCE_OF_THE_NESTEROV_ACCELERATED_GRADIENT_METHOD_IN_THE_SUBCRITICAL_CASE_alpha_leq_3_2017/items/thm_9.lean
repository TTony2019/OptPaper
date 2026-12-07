import Mathlib
import Foundation.Topology.Sequences
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.ext_thm_3
import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_THE_NESTEROV_ACCELERATED_GRADIENT_METHOD_IN_THE_SUBCRITICAL_CASE_alpha_leq_3_2017.items.prop_5

private theorem critical_ifb_extrapolation_gap_tendsto_zero {P : StructuredMinimizationProblem ℝ}
    (it : IFB ℝ P 3 s)
    (hinc : Filter.Tendsto (fun k : ℕ => it.x (k + 1) - it.x k)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k : ℕ+ => it.y k - it.x k) Filter.atTop (nhds 0) := by
  have hcoeff_atTop : Filter.Tendsto (fun k : ℕ+ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hcoeff : Filter.Tendsto (fun k : ℕ+ => 1 - (3 : ℝ) / (k : ℝ))
      Filter.atTop (nhds 1) := by
    convert tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop hcoeff_atTop) using 1 <;> norm_num
  have hshift : Filter.Tendsto (fun k : ℕ+ => it.x k - it.x (k - 1))
      Filter.atTop (nhds 0) := by
    have hpred : Filter.Tendsto (fun k : ℕ+ => (k : ℕ) - 1)
        Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 fun n => ?_
      refine Filter.eventually_atTop.2 ⟨⟨n + 1, by omega⟩, fun k hk => ?_⟩
      have hk' : n + 1 ≤ (k : ℕ) := by simpa using hk
      omega
    have h := hinc.comp hpred
    convert h using 1
    ext k
    simp only [Function.comp_apply]
    have hkpos : 1 ≤ (k : ℕ) := k.pos
    rw [Nat.sub_add_cancel hkpos]
  have hmul := hcoeff.mul hshift
  convert hmul using 1 <;> simp [it.extrapolation, smul_eq_mul]

/-- The first index at or after `m` at which the sequence reaches a threshold. -/
private theorem critical_nat_first_ge (u : ℕ → ℝ) (m : ℕ) (c : ℝ)
    (hexists : ∃ n, m ≤ n ∧ c ≤ u n) :
    ∃ q, m ≤ q ∧ c ≤ u q ∧ ∀ j, m ≤ j → j < q → u j < c := by
  let q : ℕ := Nat.find hexists
  have hq : m ≤ q ∧ c ≤ u q := Nat.find_spec hexists
  refine ⟨q, hq.1, hq.2, ?_⟩
  intro j hmj hjq
  have hnot : ¬ (m ≤ j ∧ c ≤ u j) := by
    intro hj
    have := Nat.find_min' hexists hj
    exact (not_le_of_gt hjq) this
  exact lt_of_not_ge (fun hc => hnot ⟨hmj, hc⟩)

/-- Order-dual first-hit form used for a descent from the upper endpoint. -/
private theorem critical_nat_first_le (u : ℕ → ℝ) (m : ℕ) (c : ℝ)
    (hexists : ∃ n, m ≤ n ∧ u n ≤ c) :
    ∃ q, m ≤ q ∧ u q ≤ c ∧ ∀ j, m ≤ j → j < q → c < u j := by
  let q : ℕ := Nat.find hexists
  have hq : m ≤ q ∧ u q ≤ c := Nat.find_spec hexists
  refine ⟨q, hq.1, hq.2, ?_⟩
  intro j hmj hjq
  have hnot : ¬ (m ≤ j ∧ u j ≤ c) := by
    intro hj
    have := Nat.find_min' hexists hj
    exact (not_le_of_gt hjq) this
  exact lt_of_not_ge (fun hc => hnot ⟨hmj, hc⟩)

/-- A bounded real sequence with a unique sequential cluster point converges.
This packages the compact-carrier argument used by the endpoint cases. -/
private theorem critical_unique_cluster_tendsto (x : ℕ → ℝ)
    (hbounded : Bornology.IsBounded (Set.range x)) (z : ℝ)
    (hunique : ∀ q : ℝ, IsSequentialClusterPt x q → q = z) :
    Filter.Tendsto x Filter.atTop (nhds z) := by
  rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨R, hR⟩
  have hmem : ∀ n : ℕ, x n ∈ Set.Icc (-R) R := by
    intro n
    have hnorm : ‖x n‖ ≤ R := hR (x n) ⟨n, rfl⟩
    rw [Real.norm_eq_abs] at hnorm
    exact abs_le.mp hnorm
  exact tendsto_of_unique_sequential_cluster_point isCompact_Icc.isSeqCompact hmem hunique

/-- The liminf and limsup of a bounded real sequence are respectively its
least and greatest sequential cluster points. -/
private theorem critical_cluster_extrema (x : ℕ → ℝ)
    (hbounded : Bornology.IsBounded (Set.range x)) :
    ∃ a b : ℝ, IsSequentialClusterPt x a ∧ IsSequentialClusterPt x b ∧
      ∀ z : ℝ, IsSequentialClusterPt x z → a ≤ z ∧ z ≤ b := by
  rcases isBounded_iff_forall_norm_le.mp hbounded with ⟨R, hR⟩
  have hupper : BddAbove (Set.range x) := by
    refine ⟨R, ?_⟩
    rintro z ⟨n, rfl⟩
    have hz : |x n| ≤ R := by simpa [Real.norm_eq_abs] using hR (x n) ⟨n, rfl⟩
    exact (abs_le.mp hz).2
  have hlower : BddBelow (Set.range x) := by
    refine ⟨-R, ?_⟩
    rintro z ⟨n, rfl⟩
    have hz : |x n| ≤ R := by simpa [Real.norm_eq_abs] using hR (x n) ⟨n, rfl⟩
    exact (abs_le.mp hz).1
  have hupper' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop x :=
    hupper.isBoundedUnder_of_range
  have hlower' : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop x :=
    hlower.isBoundedUnder_of_range
  let a : ℝ := Filter.liminf x Filter.atTop
  let b : ℝ := Filter.limsup x Filter.atTop
  have haMap : MapClusterPt a Filter.atTop x := by
    dsimp [a]
    exact MapClusterPt.liminf (hc := hupper'.isCoboundedUnder_ge) (hb := hlower')
  have hbMap : MapClusterPt b Filter.atTop x := by
    dsimp [b]
    exact MapClusterPt.limsup (hc := hlower'.isCoboundedUnder_le) (hb := hupper')
  rcases haMap.tendsto_subseq with ⟨φ, hφ, hφt⟩
  rcases hbMap.tendsto_subseq with ⟨ψ, hψ, hψt⟩
  refine ⟨a, b, ⟨φ, hφ, hφt⟩, ⟨ψ, hψ, hψt⟩, ?_⟩
  intro z hz
  have hzMap := hz.mapClusterPt
  exact ⟨MapClusterPt.liminf_le hzMap hlower', MapClusterPt.le_limsup hzMap hupper'⟩

/-- A cluster point of the primal sequence is also a cluster point of the
positive-index extrapolated sequence when their difference vanishes. -/
theorem critical_y_cluster_of_x_cluster {P : StructuredMinimizationProblem ℝ}
    (it : IFB ℝ P 3 s)
    (hxy : Filter.Tendsto (fun k : ℕ+ => it.y k - it.x k)
      Filter.atTop (nhds 0)) {z : ℝ}
    (hz : IsSequentialClusterPt it.x z) :
    IsSequentialClusterPt (fun n : ℕ => it.y ⟨n + 1, by omega⟩) z := by
  rcases hz.exists_subseq_tendsto with ⟨φ, hφmono, hφt⟩
  let ψ : ℕ → ℕ+ := fun n => ⟨φ (n + 1), by
    have hφpos : φ 0 < φ (n + 1) := hφmono (by omega)
    omega⟩
  have hψ_atTop : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 fun N => ?_
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    change N ≤ φ (n + 1)
    calc
      N ≤ n + 1 := by omega
      _ ≤ φ (n + 1) := hφmono.id_le _
  have hxψ : Filter.Tendsto (fun n : ℕ => it.x (ψ n)) Filter.atTop (nhds z) := by
    simpa [ψ, Function.comp_def] using hφt.comp (Filter.tendsto_add_atTop_nat 1)
  have hgapψ : Filter.Tendsto (fun n : ℕ => it.y (ψ n) - it.x (ψ n))
      Filter.atTop (nhds 0) := hxy.comp hψ_atTop
  let χ : ℕ → ℕ := fun n => φ (n + 1) - 1
  have hχmono : StrictMono χ := by
    intro m n hmn
    dsimp [χ]
    have hφlt : φ (m + 1) < φ (n + 1) := hφmono (by omega)
    have hφpos : 0 < φ (m + 1) := by
      have hφlt0 : φ 0 < φ (m + 1) := hφmono (Nat.zero_lt_succ m)
      exact lt_of_le_of_lt (Nat.zero_le _) hφlt0
    exact Nat.sub_lt_sub_right hφpos hφlt
  refine ⟨χ, hχmono, ?_⟩
  have hsum := hxψ.add hgapψ
  have heq : (fun n : ℕ => it.y ⟨χ n + 1, by
      dsimp [χ]
      have hφlt0 : φ 0 < φ (n + 1) := hφmono (Nat.zero_lt_succ n)
      omega⟩) =
      (fun n : ℕ => it.y (ψ n)) := by
    ext n
    congr 1
    dsimp [χ, ψ]
    apply Subtype.ext
    apply Nat.sub_add_cancel
    have hφpos : 0 < φ (n + 1) := by
      have hφlt0 : φ 0 < φ (n + 1) := hφmono (Nat.zero_lt_succ n)
      exact lt_of_le_of_lt (Nat.zero_le _) hφlt0
    omega
  change Filter.Tendsto (fun n : ℕ => it.y ⟨χ n + 1, by
      dsimp [χ]
      have hφlt0 : φ 0 < φ (n + 1) := hφmono (Nat.zero_lt_succ n)
      omega⟩)
    Filter.atTop (nhds z)
  rw [heq]
  simpa using hsum


private theorem critical_lowerSemicontinuous_add_ereal {X : Type*} [TopologicalSpace X]
    {f g : X → EReal} (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x => f x + g x) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro x
  calc
    f x + g x ≤ Filter.liminf f (nhds x) + Filter.liminf g (nhds x) :=
      add_le_add (hf.le_liminf x) (hg.le_liminf x)
    _ ≤ Filter.liminf (fun y => f y + g y) (nhds x) := by
      simpa using
        (EReal.le_liminf_add : Filter.liminf f (nhds x) + Filter.liminf g (nhds x) ≤
          Filter.liminf (f + g) (nhds x))

/-- The objective is lower semicontinuous when the smooth term has a gradient everywhere. -/
private theorem critical_objective_lowerSemicontinuous (P : StructuredMinimizationProblem ℝ)
    (hgrad : ∀ y : ℝ, HasGradientAt P.Phi (P.gradPhi y) y) :
    LowerSemicontinuous P.objective := by
  have hPhi_cont : Continuous P.Phi := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (hgrad y).continuousAt
  have hPhi_lsc : LowerSemicontinuous (fun y : ℝ => (P.Phi y : EReal)) :=
    (continuous_coe_real_ereal.comp hPhi_cont).lowerSemicontinuous
  simpa [StructuredMinimizationProblem.objective] using
    critical_lowerSemicontinuous_add_ereal hPhi_lsc P.Psi_lowerSemicontinuous

/-- A nonnegative quantity cannot decrease by a fixed positive amount indefinitely. -/
private theorem critical_no_infinite_positive_decrease (V : ℕ → ℝ)
    (hV : ∀ n, 0 ≤ V n) (gamma : ℝ) (hgamma : 0 < gamma)
    (next : ∀ p, ∃ t, p < t ∧ V t ≤ V p - gamma) : False := by
  have hiterate : ∀ n p : ℕ, ∃ q : ℕ, p ≤ q ∧
      V q ≤ V p - (n : ℝ) * gamma := by
    intro n
    induction n with
    | zero =>
        intro p
        refine ⟨p, le_rfl, ?_⟩
        norm_num
    | succ n ih =>
        intro p
        rcases ih p with ⟨q, hpq, hq⟩
        rcases next q with ⟨t, hqt, ht⟩
        refine ⟨t, hpq.trans hqt.le, ?_⟩
        push_cast
        linarith
  rcases exists_nat_gt (V 0 / gamma) with ⟨M, hM⟩
  rcases hiterate M 0 with ⟨q, _, hq⟩
  have hstrict : V 0 < (M : ℝ) * gamma := (div_lt_iff₀ hgamma).mp hM
  have hneg : V 0 - (M : ℝ) * gamma < 0 := by linarith
  linarith [hV q]

/-- The interval between two distinct minimizers consists of minimizers. -/
private theorem critical_minimizer_interval (P : StructuredMinimizationProblem ℝ)
    (hyp : IFBHypothesis ℝ P 3 s) {a b : ℝ} (ha : a ∈ hyp.minimizers)
    (hb : b ∈ hyp.minimizers) (hab : a < b) {z : ℝ} (hz : z ∈ Set.Icc a b) :
    z ∈ hyp.minimizers := by
  have hPsiFinite {u : ℝ} (hu : u ∈ hyp.minimizers) : P.Psi u ≠ ⊤ := by
    obtain ⟨v, hv⟩ := P.Psi_proper.2
    have hv' := ((ERealFunction.mem_dom_iff P.Psi v).mp hv).ne
    have hvfin : P.objective v ≠ ⊤ := EReal.add_ne_top (EReal.coe_ne_top _) hv'
    intro htop
    have he := (hyp.minimizer_spec u).mp hu
    simp [StructuredMinimizationProblem.objective, htop] at he
    exact hvfin (top_unique (he ▸ hyp.objective_inf_le v))
  let t := (z - a) / (b - a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) (by linarith)
  have ht' : t ≤ 1 := (div_le_iff₀ (sub_pos.mpr hab)).mpr (by linarith [hz.2])
  have hzEq : (1 - t) * a + t * b = z := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr hab.ne']
    <;> ring
  have hPhi := P.Phi_convex.2 (Set.mem_univ a) (Set.mem_univ b)
    (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
  rw [smul_eq_mul, smul_eq_mul, hzEq] at hPhi
  simp only [smul_eq_mul] at hPhi
  have hPsi := P.Psi_convex a b t ht ht'
  rw [smul_eq_mul, smul_eq_mul, hzEq, ← EReal.coe_toReal (hPsiFinite ha) (P.Psi_proper.1 a),
    ← EReal.coe_toReal (hPsiFinite hb) (P.Psi_proper.1 b), ← EReal.coe_one,
    ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hPsi
  have haObj := (hyp.minimizer_spec a).mp ha
  have hbObj := (hyp.minimizer_spec b).mp hb
  have hObjCoes (u : ℝ) (hu : u ∈ hyp.minimizers) :
      ((P.Phi u + (P.Psi u).toReal : ℝ) : EReal) = hyp.objective_inf := by
    rw [EReal.coe_add, EReal.coe_toReal (hPsiFinite hu) (P.Psi_proper.1 u)]
    exact (hyp.minimizer_spec u).mp hu
  have heq : P.Phi b + (P.Psi b).toReal = P.Phi a + (P.Psi a).toReal :=
    EReal.coe_injective ((hObjCoes b hb).trans (hObjCoes a ha).symm)
  apply (hyp.minimizer_spec z).mpr
  refine le_antisymm ?_ (hyp.objective_inf_le z)
  rw [← hObjCoes a ha, StructuredMinimizationProblem.objective]
  refine (add_le_add (EReal.coe_le_coe_iff.mpr hPhi) hPsi).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  calc
    _ = (1 - t) * (P.Phi a + (P.Psi a).toReal) +
          t * (P.Phi b + (P.Psi b).toReal) := by ring
    _ ≤ _ := le_of_eq (by rw [heq] <;> ring)

/-- A bounded trajectory with vanishing increments cannot have two distinct
cluster points in a minimizing interval when both centered energies decrease. -/
private theorem critical_distinct_clusters_impossible (x : ℕ → ℝ) (s : ℝ)
    (gap : ℕ → ℝ) {a b : ℝ} (hab : a < b)
    (ha : IsSequentialClusterPt x a) (hb : IsSequentialClusterPt x b)
    (hinc : Filter.Tendsto (fun k : ℕ => x k - x (k - 1)) Filter.atTop (nhds 0))
    (hgap : ∀ k ≥ 2, 0 ≤ gap k) (hzero : ∀ k, x k ∈ Set.Icc a b → gap k = 0)
    (hs : 0 < s)
    (hmono : ∀ z ∈ ({a, b} : Set ℝ), ∀ k ≥ 2,
      criticalIFBTailEnergy s x z gap (k + 1) ≤ criticalIFBTailEnergy s x z gap k) :
    False := by
  let c := (2 * a + b) / 3
  let d := (a + 2 * b) / 3
  let δ := (b - a) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hac : a < c := by dsimp [c]; linarith
  have hdb : d < b := by dsimp [d]; linarith
  have hsmall := (Metric.tendsto_atTop.mp hinc) δ hδ
  obtain ⟨N, hN⟩ := hsmall
  have hbelow (m : ℕ) : ∃ k, m ≤ k ∧ x k < c := by
    obtain ⟨φ, hφ, hlim⟩ := ha.exists_subseq_tendsto
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hac))
    exact ⟨φ (max m n), (le_max_left _ _).trans (hφ.id_le _), hn _ (le_max_right _ _)⟩
  have habove (m : ℕ) : ∃ k, m ≤ k ∧ d < x k := by
    obtain ⟨φ, hφ, hlim⟩ := hb.exists_subseq_tendsto
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hdb))
    exact ⟨φ (max m n), (le_max_left _ _).trans (hφ.id_le _), hn _ (le_max_right _ _)⟩
  let W (k : ℕ) := x k + ((k : ℝ) - 3) / 2 * (x k - x (k - 1))
  have hincrease (p : ℕ) : ∃ n ≥ max N (p + 3), x n ∈ Set.Icc a b ∧ d ≤ W n := by
    obtain ⟨m, hm, hmc⟩ := hbelow (max N (p + 3))
    obtain ⟨l, hl, hld⟩ := habove m
    obtain ⟨n, hmn, hdn, hbefore⟩ := critical_nat_first_ge x m d ⟨l, hl, hld.le⟩
    have hlt : m < n := by
      by_contra! he
      have : n = m := le_antisymm he hmn
      subst n
      dsimp [c, d] at *
      linarith
    have hn := hm.trans hmn
    have hprev := hbefore (n - 1) (by omega) (by omega)
    have hstep := hN n (show N ≤ n by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hstep
    have hcoeff : 0 ≤ ((n : ℝ) - 3) / 2 := by
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
      linarith
    refine ⟨n, hn, ⟨?_, ?_⟩, ?_⟩
    · dsimp [d] at hdn
      linarith
    · dsimp [d, δ] at hprev hstep
      linarith [hstep.2]
    · exact hdn.trans (le_add_of_nonneg_right (mul_nonneg hcoeff (by linarith)))
  have hdecrease (p : ℕ) : ∃ m ≥ max N (p + 3), x m ∈ Set.Icc a b ∧ W m ≤ c := by
    obtain ⟨l, hl, hld⟩ := habove (max N (p + 3))
    obtain ⟨j, hj, hjc⟩ := hbelow l
    obtain ⟨m, hlm, hmc, hbefore⟩ := critical_nat_first_le x l c ⟨j, hj, hjc.le⟩
    have hlt : l < m := by
      by_contra! he
      have : m = l := le_antisymm he hlm
      subst m
      dsimp [c, d] at *
      linarith
    have hm := hl.trans hlm
    have hprev := hbefore (m - 1) (by omega) (by omega)
    have hstep := hN m (show N ≤ m by omega)
    rw [Real.dist_eq, sub_zero, abs_lt] at hstep
    have hcoeff : 0 ≤ ((m : ℝ) - 3) / 2 := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
      linarith
    refine ⟨m, hm, ⟨?_, ?_⟩, ?_⟩
    · dsimp [c, δ] at hprev hstep
      linarith [hstep.1]
    · dsimp [c] at hmc
      linarith
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hcoeff (by linarith))).trans hmc
  let E := criticalIFBTailEnergy s x
  have hle (z : ℝ) (hz : z ∈ ({a, b} : Set ℝ)) {n m : ℕ}
      (hn : 2 ≤ n) (hnm : n ≤ m) : E z gap m ≤ E z gap n :=
    Nat.le_induction le_rfl (fun k hk ih => (hmono z hz k (hn.trans hk)).trans ih) m hnm
  have hEa : a ∈ ({a, b} : Set ℝ) := by simp
  have hEb : b ∈ ({a, b} : Set ℝ) := by simp
  have hsq (z : ℝ) (k : ℕ) (hk : x k ∈ Set.Icc a b) :
      E z gap k = 2 * (W k - z) ^ 2 := by
    simp [E, criticalIFBTailEnergy, hzero k hk, W, Real.norm_eq_abs, sq_abs, smul_eq_mul]
    ring
  have hnonneg (z : ℝ) (k : ℕ) (hk : 2 ≤ k) : 0 ≤ E z gap k := by
    dsimp [E, criticalIFBTailEnergy]
    have := hgap k hk
    positivity
  let V (p : ℕ) := E a gap (p + 2) + E b gap (p + 2)
  refine critical_no_infinite_positive_decrease V
    (fun p => add_nonneg (hnonneg a _ (by omega)) (hnonneg b _ (by omega)))
    (4 * (b - a) * δ) (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) hδ) ?_
  intro p
  obtain ⟨n, hn, hxn, hWn⟩ := hincrease p
  have hpn : p + 2 ≤ n := by omega
  obtain ⟨m, hm, hxm, hWm⟩ := hdecrease n
  have hnm : n ≤ m := by omega
  have haFall := hle a hEa (show 2 ≤ n by omega) hnm
  have hbFall := hle b hEb (show 2 ≤ n by omega) hnm
  have hdiff : 4 * (b - a) * δ ≤
      (E a gap n - E a gap m) - (E b gap n - E b gap m) := by
    rw [hsq a m hxm, hsq a n hxn, hsq b m hxm, hsq b n hxn]
    have hwidth : δ ≤ W n - W m := by dsimp [c, d, δ] at *; linarith
    nlinarith [mul_nonneg (show 0 ≤ b - a by linarith) (sub_nonneg.mpr hwidth)]
  have haPrev := hle a hEa (show 2 ≤ p + 2 by omega) hpn
  have hbPrev := hle b hEb (show 2 ≤ p + 2 by omega) hpn
  refine ⟨m - 2, by omega, ?_⟩
  dsimp [V]
  rw [Nat.sub_add_cancel (show 2 ≤ m by omega)]
  linarith

/-- Theorem 4.2: convergence of critical IFB iterates in dimension one. -/
theorem critical_ifb_converges_on_real_line (s : ℝ)
    (P : StructuredMinimizationProblem ℝ) (hyp : IFBHypothesis ℝ P 3 s)
    (it : IFB ℝ P 3 s) :
    ∃ z ∈ hyp.minimizers, Filter.Tendsto it.x Filter.atTop (nhds z) := by
  obtain ⟨z, hz⟩ := hyp.minimizers_nonempty
  let gap (k : ℕ) := (P.objective (it.x k) - hyp.objective_inf).toReal
  have hupdate := fun k => isMinOn_univ_iff.mp (ERealFunction.mem_argmin_iff.mp (it.update k))
  have henergy (w : ℝ) (hw : w ∈ hyp.minimizers) :=
    critical_discrete_energy_monotonicity ℝ P s hyp it.x it.y it.extrapolation hupdate w hw
  obtain ⟨hfinite, _, C, _, hC⟩ := henergy z hz
  obtain ⟨hxbounded, hvbounded⟩ := critical_ifb_bounded_iterates ℝ P hyp it
  have hbot (u : ℝ) : P.objective u ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, P.Psi_proper.1 u⟩
  have hminTop : hyp.objective_inf ≠ ⊤ :=
    fun he => hfinite 2 le_rfl (top_unique (he ▸ hyp.objective_inf_le (it.x 2)))
  have hminBot : hyp.objective_inf ≠ ⊥ := fun he =>
    hbot z (((hyp.minimizer_spec z).mp hz).trans he)
  have hgap (k : ℕ) (hk : 2 ≤ k) : 0 ≤ gap k := by
    apply EReal.toReal_nonneg
    exact (EReal.sub_nonneg (Or.inl (hfinite k hk)) (Or.inl (hbot _))).mpr
      (hyp.objective_inf_le _)
  have hinv : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hgaplim : Filter.Tendsto gap Filter.atTop (nhds 0) := by
    have hmajor : Filter.Tendsto (fun k : ℕ => C * (k : ℝ)⁻¹ ^ 2)
        Filter.atTop (nhds 0) := by simpa using (hinv.pow 2).const_mul C
    refine squeeze_zero' ?_ ?_ hmajor
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk using hgap k hk
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk using hC k hk
  have hobjlim : Filter.Tendsto (fun k : ℕ => P.objective (it.x k))
      Filter.atTop (nhds hyp.objective_inf) := by
    have hreal := hgaplim.add (tendsto_const_nhds (x := hyp.objective_inf.toReal))
    have hcoe := (continuous_coe_real_ereal.tendsto _).comp hreal
    rw [zero_add, EReal.coe_toReal hminTop hminBot] at hcoe
    apply hcoe.congr'
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    dsimp [Function.comp_def, gap]
    rw [EReal.toReal_sub (hfinite k hk) (hbot _) hminTop hminBot, ← EReal.coe_add, sub_add_cancel,
      EReal.coe_toReal (hfinite k hk) (hbot _)]
  have hcluster_min (q : ℝ) (hq : IsSequentialClusterPt it.x q) : q ∈ hyp.minimizers := by
    obtain ⟨φ, hφ, hφlim⟩ := hq.exists_subseq_tendsto
    have hlsc := critical_objective_lowerSemicontinuous P P.gradPhi_isGradient
    have hle := (lowerSemicontinuous_iff_forall_seq_tendsto_le_liminf P.objective).mp hlsc hφlim
    have hlim := (hobjlim.comp hφ.tendsto_atTop).liminf_eq
    exact (hyp.minimizer_spec q).mpr (le_antisymm (hle.trans_eq hlim) (hyp.objective_inf_le q))
  have hinc : Filter.Tendsto (fun k : ℕ => it.x k - it.x (k - 1)) Filter.atTop (nhds 0) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hvbounded
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (g := fun k : ℕ => B / (k : ℝ))
      (Filter.Eventually.of_forall (fun k => abs_nonneg _)) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with k hk
      have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
      have hscaled : |(k : ℝ) * (it.x k - it.x (k - 1))| ≤ B := by
        simpa [Real.norm_eq_abs, smul_eq_mul] using hB _ ⟨k, rfl⟩
      rw [abs_mul, abs_of_pos hkR] at hscaled
      exact (le_div_iff₀ hkR).mpr (by simpa [mul_comm] using hscaled)
    · simpa [div_eq_mul_inv] using hinv.const_mul B
  obtain ⟨a, b, ha, hb, hbnds⟩ := critical_cluster_extrema it.x hxbounded
  have haMin := hcluster_min a ha
  have hbMin := hcluster_min b hb
  have hab := (hbnds a ha).2
  rcases hab.eq_or_lt with he | hlt
  · exact ⟨a, haMin, critical_unique_cluster_tendsto it.x hxbounded a (fun q hq =>
      le_antisymm (he ▸ (hbnds q hq).2) (hbnds q hq).1)⟩
  · exfalso
    refine critical_distinct_clusters_impossible it.x s gap hlt ha hb hinc hgap ?_
      hyp.step_pos ?_
    · intro k hk
      have hmin := critical_minimizer_interval P hyp haMin hbMin hlt hk
      simp [gap, (hyp.minimizer_spec _).mp hmin, EReal.sub_self hminTop hminBot]
    · intro w hw
      have hw' : w ∈ hyp.minimizers := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact haMin
        · exact hbMin
      exact (henergy w hw').2.1
