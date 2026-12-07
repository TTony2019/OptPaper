import Foundation.SetValued.Resolvent
import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_9
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_10
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.lem_7

import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.cor_2
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.cor_4
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.thm_2

open scoped Pointwise

namespace Guler1991

private theorem foldl_guard_prefix {H : Type*} (J : ℕ → H → H) (p : ℕ) :
    ∀ (l : List ℕ) (z : H),
      (∀ i ∈ l, i < p) →
        l.foldl (fun y i ↦ if p ≤ i then J i y else y) z = z := by
  intro l z hl
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, if_neg (Nat.not_le_of_gt (hl i (by simp)))]
    apply ih
    intro j hj
    exact hl j (by simp [hj])

/-- The product over the paper interval `(a, b]` is empty when `a = b`. -/
theorem proximalProduct_interval_id {H : Type*} (J : ℕ → H → H) (a : ℕ) (x : H) :
    proximalProduct J (a + 1) a x = x := by
  unfold proximalProduct
  apply foldl_guard_prefix
  intro i hi
  exact List.mem_range.mp hi

/-- Concatenation of the finite proximal products on adjacent paper intervals. -/
private theorem proximalProduct_interval_succ {H : Type*} (J : ℕ → H → H)
    (a c : ℕ) (z : H) (hac : a ≤ c + 1) :
    proximalProduct J a (c + 1) z = J (c + 1) (proximalProduct J a c z) := by
  unfold proximalProduct
  rw [show c + 1 + 1 = Nat.succ (c + 1) by omega, List.range_succ,
    List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, if_pos hac]

private theorem proximalProduct_interval_comp {H : Type*} (J : ℕ → H → H)
    (a b c : ℕ) (z : H) (hab : a ≤ b) (hbc : b ≤ c) :
    proximalProduct J (a + 1) c z =
      proximalProduct J (b + 1) c (proximalProduct J (a + 1) b z) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      rw [proximalProduct_interval_id]
  | succ c hbc ih =>
      have hac : a + 1 ≤ c + 1 := by omega
      have hbc' : b + 1 ≤ c + 1 := by omega
      rw [proximalProduct_interval_succ J (a + 1) c z hac,
        proximalProduct_interval_succ J (b + 1) c _ hbc', ih]

/-- Elapsed proximal time on the ordered index interval `(a, b]`. -/
def intervalTime (rho : ℕ → ℝ) (a b : ℕ) : ℝ :=
  proximalTime rho b - proximalTime rho a

theorem intervalTime_id (rho : ℕ → ℝ) (a : ℕ) : intervalTime rho a a = 0 := by
  simp [intervalTime]

theorem intervalTime_add (rho : ℕ → ℝ) (a b c : ℕ) :
    intervalTime rho a c = intervalTime rho b c + intervalTime rho a b := by
  simp only [intervalTime]
  ring

/-- Positivity of a forward interval clock for positive proximal steps. -/
theorem intervalTime_nonneg (rho : ℕ → ℝ) (hpositive : ∀ j, 0 < rho (j + 1))
    {a b : ℕ} (hab : a ≤ b) : 0 ≤ intervalTime rho a b := by
  unfold intervalTime proximalTime
  rw [← Finset.sum_Ico_eq_sub (fun k => rho (k + 1)) hab]
  apply Finset.sum_nonneg
  intro k _
  exact (hpositive k).le

/-- A resolvent selection at a positive parameter of a monotone operator is
nonexpansive.  This is kept local because only the interval-product estimate
below uses the selection directly. -/
private theorem resolvent_selection_nonexpansive_of_monotone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : SetValuedOperator H H) (hmono : A.IsMonotone) {r : ℝ} (hr : 0 < r)
    (J : H → H) (hJ : ∀ x, J x ∈ ((r : ℝ) • A).resolvent x) (x y : H) :
    ‖J x - J y‖ ≤ ‖x - y‖ := by
  have hx := hJ x
  have hy := hJ y
  rw [SetValuedOperator.mem_resolvent_smul_iff] at hx hy
  dsimp [SetValuedOperator.identityAddScaled] at hx hy
  rcases hx with ⟨u, hu, hxeq⟩
  rcases hy with ⟨v, hv, hyeq⟩
  have hdiff : x - y = (J x - J y) + r • (u - v) := by
    calc
      x - y = (J x + r • u) - (J y + r • v) := by rw [hxeq, hyeq]
      _ = (J x - J y) + r • (u - v) := by rw [smul_sub]; abel
  have hfirm : ‖J x - J y‖ ^ 2 ≤ inner ℝ (J x - J y) (x - y) := by
    rw [hdiff, inner_add_right, real_inner_smul_right]
    have hmon : 0 ≤ inner ℝ (J x - J y) (u - v) := by
      simpa only [real_inner_comm] using hmono u hu v hv
    have hself : inner ℝ (J x - J y) (J x - J y) = ‖J x - J y‖ ^ 2 := by
      simp
    rw [hself]
    nlinarith [mul_nonneg hr.le hmon]
  have hcauchy : inner ℝ (J x - J y) (x - y) ≤ ‖J x - J y‖ * ‖x - y‖ :=
    real_inner_le_norm _ _
  have hsquare : ‖J x - J y‖ ^ 2 ≤ ‖J x - J y‖ * ‖x - y‖ := hfirm.trans hcauchy
  by_cases hzero : ‖J x - J y‖ = 0
  · simpa [hzero] using norm_nonneg (x - y)
  · have hpos : 0 < ‖J x - J y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith

/-- Products over paper intervals inherit nonexpansiveness from their positive
resolvent factors. -/
private theorem proximalProduct_interval_contractive {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (A : SetValuedOperator H H)
    (rho : ℕ → ℝ) (hpositive : ∀ j, 0 < rho (j + 1)) (J : ℕ → H → H)
    (hJ : ∀ i z, J i z ∈ (((rho i)) • A).resolvent z) (hmono : A.IsMonotone)
    (a b : ℕ) (x y : H) :
    ‖proximalProduct J (a + 1) b x - proximalProduct J (a + 1) b y‖ ≤ ‖x - y‖ := by
  have hstep : ∀ i, a + 1 ≤ i → ∀ x y : H, ‖J i x - J i y‖ ≤ ‖x - y‖ := by
    intro i hi u v
    have hi' : (i - 1) + 1 = i := by omega
    exact resolvent_selection_nonexpansive_of_monotone A hmono
      (by rw [← hi']; exact hpositive (i - 1)) (J i) (hJ i) u v
  unfold proximalProduct
  generalize List.range (b + 1) = l
  induction l generalizing x y with
  | nil => simp
  | cons i l ih =>
      simp only [List.foldl_cons]
      split_ifs with hi
      · exact (ih (J i x) (J i y)).trans (hstep i hi x y)
      · exact ih x y

private theorem proximalTime_shift (rho : ℕ → ℝ) (a k : ℕ) :
    proximalTime (fun i => rho (a + i)) k = intervalTime rho a (a + k) := by
  induction k with
  | zero => simp [proximalTime, intervalTime]
  | succ k ih =>
      have hstep (r : ℕ → ℝ) (j : ℕ) :
          proximalTime r (j + 1) = proximalTime r j + r (j + 1) := by
        simp only [proximalTime, Finset.sum_range_succ]
      rw [hstep, ih, ← Nat.add_assoc]
      simp only [intervalTime, hstep]
      ring

private theorem trajectory_from_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal}
    (hproper : ERealFunction.IsProper f) (hconvex : ConvexFunction ℝ f)
    (A : SetValuedOperator H H) (hA : A = subdifferential f hproper hconvex)
    (rho : ℕ → ℝ) (hpositive : ∀ j, 0 < rho (j + 1)) (J : ℕ → H → H)
    (hJ : ∀ i z, 0 < i → J i z ∈ SetValuedOperator.resolvent ((rho i) • A) z)
    (a : ℕ) (x : H) :
    ∃ P : ProximalPointTrajectory f (fun i => rho (a + i)),
      ∀ k, P.x k = proximalProduct J (a + 1) (a + k) x := by
  let X k := proximalProduct J (a + 1) (a + k) x
  have hsucc k : X (k + 1) = J (a + (k + 1)) (X k) := by
    simp only [X, ← Nat.add_assoc]
    exact proximalProduct_interval_succ J _ _ _ (by omega)
  have hstep k : IsProximalPoint f (rho (a + (k + 1))) (X k) (X (k + 1)) := by
    let r := rho (a + (k + 1))
    have hr : 0 < r := hpositive (a + k)
    have hres := hJ (a + (k + 1)) (X k) (by omega)
    rw [← hsucc k, SetValuedOperator.mem_resolvent_smul_iff] at hres
    obtain ⟨v, hv, he⟩ := hres
    change X (k + 1) + r • v = X k at he
    rw [hA] at hv
    have hs : r • v = X k - X (k + 1) := by rw [← he, add_sub_cancel_left]
    refine ⟨hr, hproper.1, fun w => ?_⟩
    have hquad : ‖X (k + 1) - X k‖ ^ 2 / (2 * r) ≤
        inner ℝ v (w - X (k + 1)) + ‖w - X k‖ ^ 2 / (2 * r) := by
      rw [norm_sub_rev (X (k + 1)) (X k), ← hs,
        show w - X k = (w - X (k + 1)) - r • v by rw [hs]; abel,
        norm_sub_sq_real, real_inner_smul_right, real_inner_comm (w - X (k + 1)) v]
      apply (div_le_iff₀ (mul_pos (by norm_num) hr)).2
      rw [add_mul, div_mul_cancel₀ _ ((mul_pos (by norm_num) hr).ne')]
      nlinarith [sq_nonneg ‖w - X (k + 1)‖]
    calc
      _ ≤ (f (X (k + 1)) + (inner ℝ v (w - X (k + 1)) : EReal)) +
          ((‖w - X k‖ ^ 2 / (2 * r) : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add]
        exact add_le_add_right (EReal.coe_le_coe hquad) _
      _ ≤ _ := add_le_add_left (hv w) _
  refine ⟨⟨X, fun k => hpositive (a + k), hstep, ?_⟩, fun _ => rfl⟩
  intro k z hz
  have hzres := (proximalPoint_subdifferential_resolvent hproper hconvex hz).1
  have hzrel : ∃ v ∈ subdifferential f hproper hconvex z,
      X k = z + rho (a + (k + 1)) • v := by
    refine ⟨_, hzres, ?_⟩
    have hr : rho (a + (k + 1)) ≠ 0 := (hpositive (a + k)).ne'
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  exact ((proximalPoint_subdifferential_resolvent hproper hconvex (hstep k)).2 z).mp hzrel

/-- A uniform error bound from comparison on successive doubling intervals.
The last interval can end at any time before the next doubling. -/
private theorem uniform_of_doubling (E : NNReal → NNReal → ℝ) (T : NNReal)
    (hT : 0 < T) (K : ℝ) (hK : 0 ≤ K)
    (hsplit : ∀ t a b, T ≤ t → E t (a + b) ≤ E t a + E (t + a) b)
    (hshort : ∀ t h, T ≤ t → h ≤ t → E t h ≤ K / Real.sqrt t) :
    ∀ t ≥ T, ∀ h, E t h ≤ 4 * K / Real.sqrt t := by
  have hbounded (m : ℕ) : ∀ t h : NNReal, T ≤ t → h ≤ (m : NNReal) * t →
      E t h ≤ 4 * K / Real.sqrt t := by
    induction m with
    | zero =>
        intro t h ht hh
        have hh' : h ≤ t := (by simpa using hh : h ≤ 0).trans bot_le
        exact (hshort t h ht hh').trans
          (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
    | succ m ih =>
        intro t h ht hh
        have ht' : (0 : ℝ) < t := NNReal.coe_pos.mpr (hT.trans_le ht)
        by_cases hs : h ≤ t
        · exact (hshort t h ht hs).trans
            (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        · have hth : t ≤ h := le_of_lt (lt_of_not_ge hs)
          have hadd : t + (h - t) = h := by
            simpa [add_comm] using tsub_add_cancel_of_le hth
          have hrest : h - t ≤ (m : NNReal) * (t + t) := by
            have hh' : (h : ℝ) ≤ ((m : ℝ) + 1) * t := by exact_mod_cast hh
            rw [← NNReal.coe_le_coe, NNReal.coe_sub hth]
            push_cast
            nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) ht'.le]
          have htail := ih (t + t) (h - t) (ht.trans (le_self_add)) hrest
          have hroot : 4 * Real.sqrt (t : ℝ) ≤ 3 * Real.sqrt (↑(t + t) : ℝ) := by
            rw [NNReal.coe_add]
            have h1 := Real.sq_sqrt ht'.le
            have h2 := Real.sq_sqrt (add_nonneg ht'.le ht'.le)
            by_contra! hc
            have hsum : 0 ≤ 4 * Real.sqrt (t : ℝ) + 3 * Real.sqrt ((t : ℝ) + t) := by positivity
            nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) hsum]
          have hp : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 ht'
          have hq : 0 < Real.sqrt (↑(t + t) : ℝ) :=
            Real.sqrt_pos.2 (by push_cast; positivity)
          have hratio : 4 * K / Real.sqrt (↑(t + t) : ℝ) ≤ 3 * K / Real.sqrt t := by
            apply (div_le_div_iff₀ hq hp).2
            simpa only [mul_right_comm _ K] using mul_le_mul_of_nonneg_right hroot hK
          calc
            E t h ≤ E t t + E (t + t) (h - t) := by
              simpa only [hadd] using hsplit t t (h - t) ht
            _ ≤ K / Real.sqrt t + 3 * K / Real.sqrt t :=
              add_le_add (hshort t t ht le_rfl) (htail.trans hratio)
            _ = 4 * K / Real.sqrt t := by ring
  intro t ht h
  have hp : (0 : ℝ) < t := NNReal.coe_pos.mpr (hT.trans_le ht)
  obtain ⟨m, hm⟩ := exists_nat_gt ((h : ℝ) / t)
  exact hbounded m t h ht (by exact_mod_cast ((div_lt_iff₀ hp).mp hm).le)

theorem proximal_evolution_is_asymptotic_semigroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (xstar : H) (hmin : f xstar = sInf (Set.range f))
    (rho : ℕ → ℝ) (hpositive : ∀ j, 0 < rho (j + 1))
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hΛ : ∀ j, rho (j + 1) ≤ Λ)
    (hσ : Filter.Tendsto (proximalTime rho) Filter.atTop Filter.atTop)
    (A : SetValuedOperator H H) (hA : A = subdifferential f hproper hconvex)
    (C : Set H) (hC : C = closure A.dom) (U : ContractiveEvolutionSystem C) (S : ContractiveSemigroup C)
    (hS : IsGeneratedMildSemigroup A S) (J : ℕ → H → H) (n : NNReal → ℕ)
    (hn_zero : n 0 = 0)
    (hn_time : ∀ t : NNReal, 0 < t → proximalTime rho (n t - 1) < t ∧ t ≤ proximalTime rho (n t))
    (hJ : ∀ i z, 0 < i → J i z ∈ SetValuedOperator.resolvent ((rho i) • A) z)
    (hU : ∀ t s (z : C), s ≤ t → (U.toFun t s z : H) =
      proximalProduct J (n s + 1) (n t) z) :
    AsymptoticallyEqual C U S := by
  subst C
  have hmax := Classical.choose hS
  have hzero : (0 : H) ∈ A xstar := by
    rw [hA]
    intro w
    change f xstar + (inner ℝ (0 : H) (w - xstar) : EReal) ≤ f w
    simp only [inner_zero_left, EReal.coe_zero, add_zero]
    exact hmin.le.trans (sInf_le ⟨w, rfl⟩)
  have hstar : xstar ∈ A.dom := (SetValuedOperator.mem_dom_iff A _).2 ⟨0, hzero⟩
  have hleast : IsLeastNormElement A xstar 0 := ⟨hzero, by simp⟩
  have hstep (k : ℕ) : proximalTime rho (k + 1) = proximalTime rho k + rho (k + 1) := by
    simp only [proximalTime, Finset.sum_range_succ]
  have hmono : Monotone (proximalTime rho) :=
    (strictMono_nat_of_lt_succ fun k => hstep k ▸
      lt_add_of_pos_right (proximalTime rho k) (hpositive k)).monotone
  have hclock (t : NNReal) :
      (t : ℝ) ≤ proximalTime rho (n t) ∧ proximalTime rho (n t) ≤ (t : ℝ) + Λ := by
    by_cases ht : 0 < t
    · obtain ⟨hprev, hnext⟩ := hn_time t ht
      have hn : 0 < n t := by
        by_contra! hnt
        have hn0 : n t = 0 := by omega
        exact (NNReal.coe_pos.mpr ht).not_ge (by simpa [hn0, proximalTime] using hnext)
      have heq : n t - 1 + 1 = n t := by omega
      have hsum := hstep (n t - 1)
      have hle := hΛ (n t - 1)
      rw [heq] at hsum hle
      exact ⟨hnext, by linarith⟩
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      simp [ht0, hn_zero, proximalTime, hΛ_nonneg]
  have hnmono : Monotone n := by
    intro s t hst
    by_cases hs : 0 < s
    · by_contra! hc
      have hle : n t ≤ n s - 1 := by omega
      have hlt := (hn_time s hs).1
      have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
      exact (not_lt_of_ge (((hst'.trans (hclock t).1).trans (hmono hle)))) hlt
    · have hs0 : s = 0 := le_antisymm (le_of_not_gt hs) bot_le
      simp [hs0, hn_zero]
  have hshort (t h : NNReal) (ht : (Λ : ℝ) ≤ t) (hh : h ≤ t)
      (z : closure A.dom) (a0 : H) (ha0 : IsLeastNormElement A z a0) :
      ‖(U.toFun (t + h) t z : H) - S.toFun h z‖ ≤
        (2 * (Λ + 1) * Real.sqrt t) * ‖a0‖ := by
    let a := n t
    let b := n (t + h)
    have hab : a ≤ b := hnmono (by exact le_self_add)
    let k := b - a
    have hk : a + k = b := Nat.add_sub_of_le hab
    obtain ⟨P, hP⟩ := trajectory_from_product hproper hconvex A hA rho hpositive J hJ a z
    have hx0 : (z : H) = P.x 0 := by
      rw [hP]
      simp [proximalProduct_interval_id]
    have hz : (z : H) ∈ A.dom := (SetValuedOperator.mem_dom_iff A _).2 ⟨a0, ha0.1⟩
    have hmesh : mesh (fun i => rho (a + i)) k ≤ Λ := by
      unfold mesh
      split_ifs with hk0
      · apply Finset.sup'_le
        intro j hj
        have hj1 := (Finset.mem_Icc.mp hj).1
        have heq : a + j - 1 + 1 = a + j := by omega
        simpa only [heq] using hΛ (a + j - 1)
      · exact hΛ_nonneg
    have htime : proximalTime (fun i => rho (a + i)) k = intervalTime rho a b := by
      rw [proximalTime_shift, hk]
    have htime_nonneg : 0 ≤ intervalTime rho a b := intervalTime_nonneg rho hpositive hab
    have hlo := (hclock (t + h)).1
    have hhi := (hclock (t + h)).2
    have htt := hclock t
    push_cast at hlo hhi
    have herr : |intervalTime rho a b - (h : ℝ)| ≤ Λ := by
      change |proximalTime rho (n (t + h)) - proximalTime rho (n t) - (h : ℝ)| ≤ Λ
      exact abs_le.2 ⟨by linarith [htt.2], by linarith [htt.1]⟩
    have htime_le : intervalTime rho a b ≤ (t : ℝ) + Λ := by
      have hle := (abs_le.mp herr).2
      have hh' := NNReal.coe_le_coe.mpr hh
      linarith
    have hsquare : (intervalTime rho a b - (h : ℝ)) ^ 2 ≤ Λ ^ 2 := by
      rcases abs_le.mp herr with ⟨hl, hu⟩
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ Λ + (intervalTime rho a b - (h : ℝ)) by linarith)]
    have hroot : Real.sqrt ((intervalTime rho a b - (h : ℝ)) ^ 2 +
          mesh (fun i => rho (a + i)) k * intervalTime rho a b) ≤
        2 * (Λ + 1) * Real.sqrt t := by
      have hle : (intervalTime rho a b - (h : ℝ)) ^ 2 +
          mesh (fun i => rho (a + i)) k * intervalTime rho a b ≤
          (2 * (Λ + 1)) ^ 2 * (t : ℝ) := by
        calc
          _ ≤ Λ ^ 2 + Λ * ((t : ℝ) + Λ) := by
            exact add_le_add hsquare
              ((mul_le_mul_of_nonneg_right hmesh htime_nonneg).trans
                (mul_le_mul_of_nonneg_left htime_le hΛ_nonneg))
          _ ≤ 3 * Λ * (t : ℝ) := by
            nlinarith [mul_nonneg hΛ_nonneg (sub_nonneg.mpr ht)]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ t.coe_nonneg
            nlinarith [sq_nonneg Λ]
      exact (Real.sqrt_le_sqrt hle).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    have hest := (proximal_semigroup_estimates A f (fun i => rho (a + i))
      hproper hclosed hconvex hA P S hS P.x (proximalTime _) k k le_rfl h 0
      (mesh _ k) z a0 rfl hx0 (fun _ => rfl) rfl hz ha0).1
    rw [hP, hk, htime] at hest
    rw [hU _ _ _ (by exact le_self_add)]
    exact hest.trans (mul_le_mul_of_nonneg_right hroot (norm_nonneg _))
  have finish (E : NNReal → NNReal → ℝ) (T : NNReal) (hT : 0 < T)
      (D : ℝ) (hD : 0 ≤ D) (ε : ℝ) (hε : 0 < ε)
      (hsplit : ∀ t a b, T ≤ t → E t (a + b) ≤ E t a + E (t + a) b)
      (hlocal : ∀ t h, T ≤ t → h ≤ t →
        E t h ≤ (2 * (Λ + 1) * Real.sqrt t) * (2 * D / (t : ℝ))) :
      ∃ R : NNReal, ∀ t ≥ R, ∀ h, E t h < ε := by
    let K := 4 * (Λ + 1) * D
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hbound := uniform_of_doubling E T hT K hK hsplit (by
      intro t h ht hh
      have ht0 : (0 : ℝ) < t := NNReal.coe_pos.mpr (hT.trans_le ht)
      have hs := Real.sqrt_pos.2 ht0
      have hsq := Real.sq_sqrt ht0.le
      refine (hlocal t h ht hh).trans_eq ?_
      dsimp [K]
      field_simp
      nlinarith [congrArg (fun y : ℝ => 4 * (Λ + 1) * D * y) hsq])
    let r := 4 * K / ε + 1
    have hr : 0 < r := by dsimp [r]; positivity
    refine ⟨max T ⟨r ^ 2, sq_nonneg _⟩, fun t ht h => ?_⟩
    have htr : r ^ 2 ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ((le_max_right _ _).trans ht)
    have hsr : r ≤ Real.sqrt (t : ℝ) := by
      simpa only [Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt htr
    have hlt : 4 * K / ε < Real.sqrt (t : ℝ) :=
      (lt_add_one (4 * K / ε)).trans_le hsr
    exact (hbound t ((le_max_left _ _).trans ht) h).trans_lt
      ((div_lt_iff₀ (hr.trans_le hsr)).2 (by
        have h := (div_lt_iff₀ hε).mp hlt
        simpa only [mul_comm] using h))
  constructor
  · intro x s ε hε
    let E (t h : NNReal) :=
      ‖(U.toFun (t + h) s x : H) - S.toFun h (U.toFun t s x)‖
    let T : NNReal := ⟨2 * ((s : ℝ) + Λ) + 1, by positivity⟩
    have hT : 0 < T := NNReal.coe_pos.mp (show 0 < 2 * ((s : ℝ) + Λ) + 1 by positivity)
    have hlarge {t : NNReal} (ht : T ≤ t) : 2 * ((s : ℝ) + Λ) + 1 ≤ (t : ℝ) :=
      NNReal.coe_le_coe.mpr ht
    obtain ⟨P, hP⟩ :=
      trajectory_from_product hproper hconvex A hA rho hpositive J hJ (n s) x
    have hstart : P.x 0 = (x : H) := by simpa [proximalProduct_interval_id] using hP 0
    let y (k : ℕ) := if hk : 0 < k then proximalResidual P ⟨k, hk⟩ else 0
    have hy (k : ℕ) : y (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩ := by
      simp [y]
    have hres (k : ℕ+) : proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k) := by
      have hk : (k : ℕ) - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.ne_zero)
      have hp := P.step ((k : ℕ) - 1)
      rw [hk] at hp
      exact (proximalPoint_subdifferential_resolvent hproper hconvex hp).1
    apply finish E T hT ‖xstar - (x : H)‖ (norm_nonneg _) ε hε
    · intro t a b _
      dsimp [E]
      rw [← add_assoc, add_comm a b, S.map_add]
      -- Insert the semigroup starting from the intermediate discrete state.
      calc
        _ ≤ ‖(U.toFun (t + a + b) s x : H) - S.toFun b (U.toFun (t + a) s x)‖ +
              ‖(S.toFun b (U.toFun (t + a) s x) : H) -
                S.toFun b (S.toFun a (U.toFun t s x))‖ := by
            simpa only [dist_eq_norm] using
              dist_triangle (U.toFun (t + a + b) s x : H)
                (S.toFun b (U.toFun (t + a) s x) : H)
                (S.toFun b (S.toFun a (U.toFun t s x)) : H)
        _ ≤ _ := by
          rw [add_comm]
          exact add_le_add (S.contractive b _ _) le_rfl
    · intro t h ht hh
      have hst : s ≤ t := NNReal.coe_le_coe.mp (by linarith [hlarge ht])
      have htΛ : Λ ≤ (t : ℝ) := by linarith [hlarge ht, s.coe_nonneg]
      have hab : n s ≤ n t := hnmono hst
      let k := n t - n s
      have hk : n s + k = n t := Nat.add_sub_of_le hab
      let δ := proximalTime (fun i => rho (n s + i)) k
      have hδ : (t : ℝ) / 2 ≤ δ := by
        dsimp [δ]
        rw [proximalTime_shift, hk, intervalTime]
        linarith [(hclock t).1, (hclock s).2, hlarge ht]
      have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 (hT.trans_le ht)
      have hδpos : 0 < δ := by linarith
      have hkpos : 0 < k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [δ, hk0, proximalTime] at hδpos
      let z := U.toFun t s x
      have hz : P.x k = (z : H) := by rw [hP, hk, hU _ _ _ hst]
      have hyk : y k = proximalResidual P ⟨k, hkpos⟩ := by simp [y, hkpos]
      have hmem : y k ∈ A z := by rw [← hz, hyk, hA]; exact hres ⟨k, hkpos⟩
      obtain ⟨a0, ha0, _⟩ := existsUnique_leastNormElement A hmax
        ((SetValuedOperator.mem_dom_iff A (z : H)).2 ⟨y k, hmem⟩)
      have hdecay := (proximal_residual_estimate f A hproper hclosed hconvex hA
        _ P.x y (proximalTime _) P rfl hy (fun _ => rfl) hres
        xstar 0 hstar hleast k hkpos).2
      have hdecay' : ‖y k‖ ≤ ‖xstar - (x : H)‖ / δ := by
        simpa only [norm_zero, zero_add, hstart, δ] using hdecay
      have hrate : ‖a0‖ ≤ 2 * ‖xstar - (x : H)‖ / (t : ℝ) := by
        refine (ha0.2 _ hmem).trans (hdecay'.trans ?_)
        apply (div_le_div_iff₀ hδpos ht0).2
        nlinarith [mul_nonneg (norm_nonneg (xstar - (x : H)))
          (show 0 ≤ 2 * δ - (t : ℝ) by linarith)]
      have hest := hshort t h htΛ hh z a0 ha0
      dsimp [E]
      rw [← U.composition s t (t + h) x hst le_self_add]
      exact hest.trans (mul_le_mul_of_nonneg_left hrate (by positivity))
  · intro x ε hε
    let E (t h : NNReal) :=
      ‖(U.toFun (t + h) t (S.toFun t x) : H) - S.toFun (t + h) x‖
    let T : NNReal := ⟨Λ + 1, by positivity⟩
    have hT : 0 < T := NNReal.coe_pos.mp (show 0 < Λ + 1 by positivity)
    apply finish E T hT ‖xstar - (x : H)‖ (norm_nonneg _) ε hε
    · intro t a b _
      have hta : t ≤ t + a := le_self_add
      have htab : t + a ≤ t + a + b := le_self_add
      dsimp [E]
      rw [← add_assoc, ← U.composition t (t + a) (t + a + b) (S.toFun t x) hta htab]
      calc
        _ ≤ ‖(U.toFun (t + a + b) (t + a) (U.toFun (t + a) t (S.toFun t x)) : H) -
                U.toFun (t + a + b) (t + a) (S.toFun (t + a) x)‖ +
              ‖(U.toFun (t + a + b) (t + a) (S.toFun (t + a) x) : H) -
                S.toFun (t + a + b) x‖ := by
            simpa only [dist_eq_norm] using dist_triangle _
              (U.toFun (t + a + b) (t + a) (S.toFun (t + a) x) : H) _
        _ ≤ _ := add_le_add (U.contractive _ _ _ _ htab) le_rfl
    · intro t h ht hh
      have htΛ : Λ ≤ (t : ℝ) := le_trans (le_add_of_nonneg_right zero_le_one)
        (NNReal.coe_le_coe.mpr ht)
      have ht0 : 0 < t := hT.trans_le ht
      obtain ⟨a0, ha0, _, hdecay⟩ :=
        proximal_to_semigroup_error_vanishes f A hproper hclosed hconvex hA
          S hS t ht0 x xstar 0 x.property hstar hleast
      have hrate : ‖a0‖ ≤ 2 * ‖xstar - (x : H)‖ / (t : ℝ) := by
        simp only [norm_zero, zero_add] at hdecay
        exact hdecay.trans (div_le_div_of_nonneg_right (by linarith [norm_nonneg (xstar - (x : H))])
          t.coe_nonneg)
      dsimp [E]
      rw [add_comm t h, S.map_add, add_comm h t]
      exact (hshort t h htΛ hh (S.toFun t x) a0 ha0).trans
        (mul_le_mul_of_nonneg_left hrate (by positivity))
end Guler1991
