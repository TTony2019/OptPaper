import Mathlib
import Foundation.SetValued.MaximalMonotone
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_6

namespace Guler1991

open Filter

private theorem positiveEulerProximalTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    {A : SetValuedOperator H H} (hA : A = subdifferential f hproper hconvex)
    (hmax : A.IsMaximalMonotone) (h : Set.Ioi (0 : ℝ)) (x : H) :
    ∃ P : ProximalPointTrajectory f (fun _ => (h : ℝ)), P.x = eulerNode hmax h x := by
  let X := eulerNode hmax h x
  have hsucc n : X (n + 1) = positiveResolvent A hmax h h.property (X n) := by
    simp only [X, eulerNode, Function.iterate_succ_apply']
  have hstep n : IsProximalPoint f (h : ℝ) (X n) (X (n + 1)) := by
    obtain ⟨a, ha, he⟩ := positiveResolvent_euler A hmax h h.property (X n)
    rw [← hsucc n] at ha he
    have hs : (h : ℝ) • a = X n - X (n + 1) := by
      rw [he, add_sub_cancel_left]
    rw [hA] at ha
    refine ⟨h.property, hproper.1, fun w => ?_⟩
    have hquad : ‖X (n + 1) - X n‖ ^ 2 / (2 * (h : ℝ)) ≤
        inner ℝ a (w - X (n + 1)) + ‖w - X n‖ ^ 2 / (2 * (h : ℝ)) := by
      rw [norm_sub_rev (X (n + 1)) (X n), ← hs,
        show w - X n = (w - X (n + 1)) - (h : ℝ) • a by rw [hs]; abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm (w - X (n + 1)) a]
      apply (div_le_iff₀ (mul_pos (by norm_num) h.property)).2
      rw [add_mul, div_mul_cancel₀ _ ((mul_pos (by norm_num) h.property).ne')]
      nlinarith [sq_nonneg ‖w - X (n + 1)‖]
    calc
      _ ≤ (f (X (n + 1)) + (inner ℝ a (w - X (n + 1)) : EReal)) +
          ((‖w - X n‖ ^ 2 / (2 * (h : ℝ)) : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add]
        exact add_le_add_right (EReal.coe_le_coe hquad) _
      _ ≤ _ := add_le_add_left (ha w) _
  refine ⟨⟨X, fun _ => h.property, hstep, ?_⟩, rfl⟩
  intro n z hz
  have hzres := (proximalPoint_subdifferential_resolvent hproper hconvex hz).1
  have hzrel : ∃ a ∈ subdifferential f hproper hconvex z, X n = z + (h : ℝ) • a := by
    refine ⟨_, hzres, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ h.property.ne', one_smul]
    abel
  exact ((proximalPoint_subdifferential_resolvent hproper hconvex (hstep n)).2 z).mp hzrel

private theorem eulerAffine_eq_node_at_grid {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : SetValuedOperator H H}
    (hA : A.IsMaximalMonotone) (h : Set.Ioi (0 : ℝ)) (x : H)
    (t : NNReal) (n : ℕ) (ht : (t : ℝ) / (h : ℝ) = (n : ℝ)) :
    eulerAffine hA h x t = eulerNode hA h x n := by
  unfold eulerAffine
  change AffineMap.lineMap (eulerNode hA h x ⌊(t : ℝ) / (h : ℝ)⌋₊)
    (eulerNode hA h x (⌊(t : ℝ) / (h : ℝ)⌋₊ + 1))
    ((t : ℝ) / (h : ℝ) - (⌊(t : ℝ) / (h : ℝ)⌋₊ : ℕ)) = _
  simp [ht]

private theorem tendsto_positiveEulerSteps (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun m : ℕ => (⟨c / ((m : ℝ) + 1), div_pos hc (by positivity)⟩ : Set.Ioi (0 : ℝ)))
      Filter.atTop (Filter.comap (fun h : Set.Ioi (0 : ℝ) => (h : ℝ))
        (nhdsWithin 0 (Set.Ioi 0))) := by
  rw [Filter.tendsto_comap_iff]
  change Filter.Tendsto (fun m : ℕ => c / ((m : ℝ) + 1)) Filter.atTop
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))
  have hden : Filter.Tendsto (fun m : ℕ => (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hlim : Filter.Tendsto (fun m : ℕ => c / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hden).const_mul c
  exact tendsto_nhdsWithin_iff.mpr ⟨hlim, Filter.Eventually.of_forall fun m => div_pos hc (by positivity)⟩

private theorem constant_proximalTime (r : ℝ) (n : ℕ) :
    proximalTime (fun _ => r) n = (n : ℝ) * r := by
  simp [proximalTime, nsmul_eq_mul]

private theorem weakResidual_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r : ℕ → H} {v : H} {B : ℕ → ℝ} {b : ℝ}
    (hweak : Tendsto (fun m => toWeakSpace ℝ H (r m)) atTop (nhds (toWeakSpace ℝ H v)))
    (hB : Tendsto B atTop (nhds b)) (hb : 0 ≤ b) (hr : ∀ m, ‖r m‖ ≤ B m) :
    ‖v‖ ≤ b := by
  have hi := (weakConvergence_iff_forall_tendsto_inner_right r v).mp hweak v
  have hle : ‖v‖ ^ 2 ≤ b * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq]
    apply le_of_tendsto_of_tendsto hi (hB.mul_const ‖v‖)
    exact Eventually.of_forall fun m =>
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hr m) (norm_nonneg _))
  by_cases hv : ‖v‖ = 0
  · rwa [hv]
  · by_contra! h
    have hlt := mul_lt_mul_of_pos_right h (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))
    exact (not_lt_of_ge hle) (by simpa only [pow_two] using hlt)

private theorem weakResidual_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : SetValuedOperator H H} (hmax : A.IsMaximalMonotone)
    {X r : ℕ → H} {x v : H} {C : ℝ}
    (hx : Tendsto X atTop (nhds x))
    (hweak : Tendsto (fun m => toWeakSpace ℝ H (r m)) atTop (nhds (toWeakSpace ℝ H v)))
    (hr : ∀ m, r m ∈ A (X m)) (hbound : ∀ m, ‖r m‖ ≤ C) : v ∈ A x := by
  apply mem_of_monotonically_related_to_graph hmax
  intro z b hb
  have hconst : Tendsto (fun m => inner ℝ (r m - b) (x - z)) atTop
      (nhds (inner ℝ (v - b) (x - z))) := by
    have hi := (weakConvergence_iff_forall_tendsto_inner_right r v).mp hweak (x - z)
    simpa only [inner_sub_left] using hi.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => inner ℝ b (x - z)) atTop
        (nhds (inner ℝ b (x - z))))
  have hbound' : Tendsto (fun m => (C + ‖b‖) * ‖X m - x‖) atTop (nhds 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hx.sub (tendsto_const_nhds (x := x))).norm.const_mul (C + ‖b‖))
  have hsmall : Tendsto (fun m => inner ℝ (r m - b) (X m - x)) atTop (nhds 0) := by
    apply squeeze_zero_norm' _ hbound'
    exact Eventually.of_forall fun m => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add_left (hbound m) _)) (norm_nonneg _))
  have hlimit : Tendsto (fun m => inner ℝ (r m - b) (X m - z)) atTop
      (nhds (inner ℝ (v - b) (x - z))) := by
    convert hsmall.add hconst using 1
    · funext m
      rw [← inner_add_right, sub_add_sub_cancel]
    · simp
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (0 : ℝ))) hlimit
    (Eventually.of_forall fun m => hmax.1 _ (hr m) b hb)

theorem proximal_to_semigroup_error_vanishes {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (A : SetValuedOperator H H) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (S : ContractiveSemigroup (closure A.dom)) (hS : IsGeneratedMildSemigroup A S)
    (t : NNReal) (ht : 0 < t) (x u a0u : H)
    (hx : x ∈ closure A.dom) (hu : u ∈ A.dom) (hau : IsLeastNormElement A u a0u) :
    ∃ a0, IsLeastNormElement A (S.toFun t ⟨x, hx⟩ : H) a0 ∧
      ‖a0‖ ≤ ‖(S.toFun t ⟨x, hx⟩ : H) - x‖ / t ∧
      ‖a0‖ ≤ ‖a0u‖ + ‖u - x‖ / t := by
  classical
  obtain ⟨hmax, hgen⟩ := hS
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  let h (m : ℕ) : Set.Ioi (0 : ℝ) := ⟨(t : ℝ) / ((m : ℝ) + 1), div_pos ht' (by positivity)⟩
  choose P hP using positiveEulerProximalTrajectory hproper hconvex hA hmax (x := x)
  let X (m : ℕ) := (P (h m)).x (m + 1)
  let r (m : ℕ) := proximalResidual (P (h m)) ⟨m + 1, Nat.succ_pos _⟩
  let z : H := S.toFun t ⟨x, hx⟩
  have hX : Tendsto X atTop (nhds z) := by
    have hAffine := (((hgen ⟨x, hx⟩).1.1 t).tendsto_at ⟨zero_le t, le_rfl⟩).comp
      (tendsto_positiveEulerSteps (t : ℝ) ht')
    convert hAffine using 1
    ext m
    have hgrid : (t : ℝ) / (h m : ℝ) = (↑(m + 1) : ℝ) := by
      simp only [h, Nat.cast_succ]
      field_simp
    exact (congrFun (hP (h m)) _).trans
      (eulerAffine_eq_node_at_grid hmax (h m) x t (m + 1) hgrid).symm
  have hres (m : ℕ) (k : ℕ+) : proximalResidual (P (h m)) k ∈
      subdifferential f hproper hconvex ((P (h m)).x k) := by
    have hk : (k : ℕ) - 1 + 1 = k := Nat.sub_add_cancel k.pos
    have hstep := (P (h m)).step ((k : ℕ) - 1)
    rw [hk] at hstep
    exact (proximalPoint_subdifferential_resolvent hproper hconvex hstep).1
  let B (m : ℕ) : ℝ := ‖X m - x‖ / (t : ℝ)
  let C : ℝ := ‖a0u‖ + ‖u - x‖ / (t : ℝ)
  have hdisc (m : ℕ) : ‖r m‖ ≤ B m ∧ ‖r m‖ ≤ C := by
    let y (n : ℕ) : H :=
      if hn : 0 < n then proximalResidual (P (h m)) ⟨n, hn⟩ else 0
    have hy (k : ℕ) : y (k + 1) = proximalResidual (P (h m)) ⟨k + 1, Nat.succ_pos _⟩ := by
      simp [y]
    have htime : proximalTime (fun _ => (h m : ℝ)) (m + 1) = (t : ℝ) := by
      rw [constant_proximalTime]
      simp only [h, Nat.cast_succ]
      field_simp
    have hinit : (P (h m)).x 0 = x := by rw [hP]; simp [eulerNode]
    have he := proximal_residual_estimate f A hproper hclosed hconvex hA _
      (P (h m)).x y _ (P (h m)) rfl hy (fun _ => rfl) (hres m)
      u a0u hu hau (m + 1) (Nat.succ_pos _)
    simpa only [hy, hinit, htime, r, B, X, C] using he
  have hbounded : Bornology.IsBounded (Set.range r) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact (hdisc m).2
  obtain ⟨v, φ, hφ, hweak⟩ := bounded_sequence_has_weakly_convergent_subsequence r hbounded
  have hv : v ∈ A z := by
    apply weakResidual_mem hmax (hX.comp hφ.tendsto_atTop) hweak
    · intro m
      rw [hA]
      exact hres (φ m) ⟨φ m + 1, Nat.succ_pos _⟩
    · exact fun m => (hdisc (φ m)).2
  obtain ⟨a0, ha0, _⟩ := existsUnique_leastNormElement A hmax ⟨v, hv⟩
  have hB : Tendsto B atTop (nhds (‖z - x‖ / (t : ℝ))) :=
    ((hX.sub tendsto_const_nhds).norm).div_const _
  have hvB := weakResidual_norm_le hweak (hB.comp hφ.tendsto_atTop)
    (by positivity) (fun m => (hdisc (φ m)).1)
  have hvC := weakResidual_norm_le hweak (tendsto_const_nhds (x := C))
    (by dsimp [C]; positivity) (fun m => (hdisc (φ m)).2)
  exact ⟨a0, ha0, (ha0.2 v hv).trans hvB, (ha0.2 v hv).trans hvC⟩

end Guler1991
