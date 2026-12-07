import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_5
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_7

namespace Guler1991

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

private structure BackwardEulerApproximationPackage {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (f : H → EReal) (x : H)
    (S : ContractiveSemigroup (closure A.dom)) (hx : x ∈ A.dom) (tau : NNReal) where
  rho : ℕ → ℕ → ℝ
  P : ∀ r, ProximalPointTrajectory f (rho r)
  sigma : ℕ → ℕ → ℝ
  l : ℕ → ℕ
  N : ℕ → ℕ
  residual_mem : ∀ r n (hn : 0 < n), proximalResidual (P r) ⟨n, hn⟩ ∈ A ((P r).x n)
  time_eq : ∀ r n, sigma r n = proximalTime (rho r) n
  le_N : ∀ r, l r ≤ N r
  initial : ∀ r, (P r).x 0 = x
  mesh_tendsto : Filter.Tendsto (fun r => mesh (rho r) (N r))
    Filter.atTop (nhds 0)
  time_tendsto : Filter.Tendsto (fun r => sigma r (l r))
    Filter.atTop (nhds (tau : ℝ))
  endpoint_tendsto : Filter.Tendsto (fun r => (P r).x (l r))
    Filter.atTop
      (nhds (S.toFun tau ⟨x, subset_closure hx⟩ : H))

private noncomputable def backwardEulerPackage {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : SetValuedOperator H H} {f : H → EReal}
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex)
    (S : ContractiveSemigroup (closure A.dom)) (hS : IsGeneratedMildSemigroup A S)
    (x : H) (hx : x ∈ A.dom) (t : NNReal) : BackwardEulerApproximationPackage A f x S hx t := by
  classical
  let hmax := Classical.choose hS
  have hgen := Classical.choose_spec hS
  let c : ℝ := if t = 0 then 1 else t
  have hc : 0 < c := by
    dsimp [c]
    split_ifs with ht
    · norm_num
    · exact_mod_cast (pos_iff_ne_zero.mpr ht)
  let h (m : ℕ) : Set.Ioi (0 : ℝ) := ⟨c / ((m : ℝ) + 1), div_pos hc (by positivity)⟩
  let l (m : ℕ) := if t = 0 then 0 else m + 1
  have hgrid (m : ℕ) : (t : ℝ) / (h m : ℝ) = (l m : ℝ) := by
    by_cases ht : t = 0
    · simp [ht, l]
    · have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      simp only [h, c, l, if_neg ht, Nat.cast_succ]
      field_simp
  let P (r : Set.Ioi (0 : ℝ)) :=
    Classical.choose (positiveEulerProximalTrajectory hproper hconvex hA hmax r x)
  have hP (r : Set.Ioi (0 : ℝ)) : (P r).x = eulerNode hmax r x :=
    Classical.choose_spec (positiveEulerProximalTrajectory hproper hconvex hA hmax r x)
  have htime (m : ℕ) : proximalTime (fun _ => (h m : ℝ)) (l m) = (t : ℝ) := by
    rw [constant_proximalTime, ← hgrid m, div_mul_cancel₀ _ (h m).property.ne']
  have hstepLim : Filter.Tendsto h Filter.atTop
      (Filter.comap (fun r : Set.Ioi (0 : ℝ) => (r : ℝ)) (nhdsWithin 0 (Set.Ioi 0))) :=
    tendsto_positiveEulerSteps c hc
  have hrealLim : Filter.Tendsto (fun m => (h m : ℝ)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds).comp hstepLim
  refine
    { rho := fun m _ => h m
      P := fun m => P (h m)
      sigma := fun m => proximalTime (fun _ => (h m : ℝ))
      l := l
      N := l
      residual_mem := ?_
      time_eq := fun _ _ => rfl
      le_N := fun _ => le_rfl
      initial := ?_
      mesh_tendsto := ?_
      time_tendsto := ?_
      endpoint_tendsto := ?_ }
  · intro m n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hA]
    simpa [proximalResidual] using
      (proximalPoint_subdifferential_resolvent hproper hconvex ((P (h m)).step k)).1
  · intro m
    rw [hP]
    simp [eulerNode]
  · by_cases ht : t = 0
    · simpa [l, ht, mesh] using (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0))
    · convert hrealLim using 1
      ext m
      simp [l, ht, mesh, Finset.sup'_const]
  · simpa only [htime] using (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℕ => (t : ℝ)) Filter.atTop (nhds (t : ℝ)))
  · let xC : closure A.dom := ⟨x, subset_closure hx⟩
    have hAffine := (((hgen xC).1.1 t).tendsto_at ⟨zero_le t, le_rfl⟩).comp hstepLim
    convert hAffine using 1
    ext m
    exact (congrFun (hP (h m)) _).trans
      (eulerAffine_eq_node_at_grid hmax (h m) x t (l m) (hgrid m)).symm

theorem proximal_semigroup_estimates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (A : SetValuedOperator H H) (f : H → EReal) (rho : ℕ → ℝ)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex) (P : ProximalPointTrajectory f rho)
    (S : ContractiveSemigroup (closure A.dom)) (hS : IsGeneratedMildSemigroup A S)
    (xk : ℕ → H) (sigma : ℕ → ℝ) (N k : ℕ) (hk : k ≤ N)
    (t s : NNReal) (d : ℝ) (x a0x : H) (hx : xk = P.x) (hx0 : x = P.x 0)
    (hsigma : ∀ n, sigma n = proximalTime rho n) (hd : d = mesh rho N)
    (hu : x ∈ A.dom) (ha0x : IsLeastNormElement A x a0x) :
    ‖xk k - (S.toFun t ⟨x, subset_closure hu⟩ : H)‖ ≤
        Real.sqrt ((sigma k - t) ^ 2 + d * sigma k) * ‖a0x‖ ∧
      ‖(S.toFun t ⟨x, subset_closure hu⟩ : H) - S.toFun s ⟨x, subset_closure hu⟩‖ ≤
        |(t : ℝ) - s| * ‖a0x‖ := by
  let QT := backwardEulerPackage hproper hconvex hA S hS x hu t
  let QS := backwardEulerPackage hproper hconvex hA S hS x hu s
  have hAmono : A.IsMonotone := (Classical.choose hS).1
  have hPmem (n : ℕ) (hn : 0 < n) : proximalResidual P ⟨n, hn⟩ ∈ A (P.x n) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hA]
    simpa [proximalResidual] using
      (proximalPoint_subdifferential_resolvent hproper hconvex (P.step k)).1
  have hKT (r : ℕ) :
      ‖P.x k - (QT.P r).x (QT.l r)‖ ≤
        Real.sqrt ((sigma k - QT.sigma r (QT.l r)) ^ 2 + d * sigma k +
          mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r)) * ‖a0x‖ := by
    have h := kobayashi_estimate A f rho (QT.rho r) hproper hclosed hconvex hA hAmono P (QT.P r)
      hPmem (QT.residual_mem r) P.x ((QT.P r).x) sigma (QT.sigma r) rfl rfl hsigma
      (QT.time_eq r) k (QT.l r) N (QT.N r) hk (QT.le_N r) x a0x hu ha0x d
      (mesh (QT.rho r) (QT.N r)) (hd.trans (by rfl)) (by rfl)
    simpa [hx0.symm, QT.initial r] using h
  have hKS (r : ℕ) :
      ‖(QT.P r).x (QT.l r) - (QS.P r).x (QS.l r)‖ ≤
        Real.sqrt ((QT.sigma r (QT.l r) - QS.sigma r (QS.l r)) ^ 2 +
          mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r) +
          mesh (QS.rho r) (QS.N r) * QS.sigma r (QS.l r)) * ‖a0x‖ := by
    have h := kobayashi_estimate A f (QT.rho r) (QS.rho r) hproper hclosed hconvex hA hAmono
      (QT.P r) (QS.P r) (QT.residual_mem r) (QS.residual_mem r) ((QT.P r).x) ((QS.P r).x)
      (QT.sigma r) (QS.sigma r) rfl rfl (QT.time_eq r) (QS.time_eq r) (QT.l r) (QS.l r)
      (QT.N r) (QS.N r) (QT.le_N r) (QS.le_N r) x a0x hu ha0x
      (mesh (QT.rho r) (QT.N r)) (mesh (QS.rho r) (QS.N r)) (by rfl) (by rfl)
    simpa [QT.initial r, QS.initial r] using h
  let L : Filter ℕ := Filter.atTop
  have hleftT : Filter.Tendsto (fun r => ‖P.x k - (QT.P r).x (QT.l r)‖) L
      (nhds ‖P.x k - (S.toFun t ⟨x, subset_closure hu⟩ : H)‖) := by
    simpa only [L, Function.comp_apply] using
      (((continuous_norm.comp (continuous_const.sub continuous_id)).tendsto _).comp QT.endpoint_tendsto)
  have htimeT : Filter.Tendsto (fun r => QT.sigma r (QT.l r)) L (nhds (t : ℝ)) := by
    simpa only [L] using QT.time_tendsto
  have hmeshT : Filter.Tendsto (fun r => mesh (QT.rho r) (QT.N r)) L (nhds 0) := by
    simpa only [L] using QT.mesh_tendsto
  have hradT : Filter.Tendsto (fun r => (sigma k - QT.sigma r (QT.l r)) ^ 2 + d * sigma k +
      mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r)) L
      (nhds ((sigma k - t) ^ 2 + d * sigma k)) := by
    have hsubT : Filter.Tendsto (fun r => sigma k - QT.sigma r (QT.l r)) L
        (nhds (sigma k - (t : ℝ))) := tendsto_const_nhds.sub htimeT
    have hsqT := hsubT.pow 2
    have hmeshTimeT := hmeshT.mul htimeT
    simpa only [zero_mul, add_zero] using (hsqT.add tendsto_const_nhds).add hmeshTimeT
  have hrightT : Filter.Tendsto (fun r =>
      Real.sqrt ((sigma k - QT.sigma r (QT.l r)) ^ 2 + d * sigma k +
        mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r)) * ‖a0x‖) L
      (nhds (Real.sqrt ((sigma k - t) ^ 2 + d * sigma k) * ‖a0x‖)) := by
    exact (((Real.continuous_sqrt.comp continuous_id).mul
      (continuous_const : Continuous (fun _ : ℝ => ‖a0x‖))).tendsto _).comp hradT
  have hfirst : ‖P.x k - (S.toFun t ⟨x, subset_closure hu⟩ : H)‖ ≤
      Real.sqrt ((sigma k - t) ^ 2 + d * sigma k) * ‖a0x‖ :=
    le_of_tendsto_of_tendsto hleftT hrightT (Filter.Eventually.of_forall hKT)
  have hleftS : Filter.Tendsto (fun r => ‖(QT.P r).x (QT.l r) - (QS.P r).x (QS.l r)‖) L
      (nhds ‖(S.toFun t ⟨x, subset_closure hu⟩ : H) - S.toFun s ⟨x, subset_closure hu⟩‖) := by
    simpa only [L, Function.comp_apply] using
      ((continuous_norm.comp (continuous_fst.sub continuous_snd)).tendsto _).comp
        (QT.endpoint_tendsto.prodMk_nhds QS.endpoint_tendsto)
  have htimeS : Filter.Tendsto (fun r => QS.sigma r (QS.l r)) L (nhds (s : ℝ)) := by
    simpa only [L] using QS.time_tendsto
  have hmeshS : Filter.Tendsto (fun r => mesh (QS.rho r) (QS.N r)) L (nhds 0) := by
    simpa only [L] using QS.mesh_tendsto
  have hradS : Filter.Tendsto (fun r => (QT.sigma r (QT.l r) - QS.sigma r (QS.l r)) ^ 2 +
      mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r) + mesh (QS.rho r) (QS.N r) * QS.sigma r (QS.l r)) L
      (nhds (((t : ℝ) - (s : ℝ)) ^ 2)) := by
    have hsubS := htimeT.sub htimeS
    have hsqS := hsubS.pow 2
    have hQTprod := hmeshT.mul htimeT
    have hQSprod := hmeshS.mul htimeS
    simpa only [zero_mul, add_zero] using (hsqS.add hQTprod).add hQSprod
  have hrightS : Filter.Tendsto (fun r =>
      Real.sqrt ((QT.sigma r (QT.l r) - QS.sigma r (QS.l r)) ^ 2 +
        mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r) + mesh (QS.rho r) (QS.N r) * QS.sigma r (QS.l r)) * ‖a0x‖) L
      (nhds (|((t : ℝ) - (s : ℝ))| * ‖a0x‖)) := by
    have hrawS : Filter.Tendsto (fun r =>
        Real.sqrt ((QT.sigma r (QT.l r) - QS.sigma r (QS.l r)) ^ 2 +
          mesh (QT.rho r) (QT.N r) * QT.sigma r (QT.l r) +
          mesh (QS.rho r) (QS.N r) * QS.sigma r (QS.l r)) * ‖a0x‖) L
        (nhds (Real.sqrt (((t : ℝ) - (s : ℝ)) ^ 2) * ‖a0x‖)) :=
      (((Real.continuous_sqrt.comp continuous_id).mul
        (continuous_const : Continuous (fun _ : ℝ => ‖a0x‖))).tendsto _).comp hradS
    simpa only [Real.sqrt_sq_eq_abs] using hrawS
  constructor
  · simpa [hx] using hfirst
  · exact le_of_tendsto_of_tendsto hleftS hrightS (Filter.Eventually.of_forall hKS)

end Guler1991
