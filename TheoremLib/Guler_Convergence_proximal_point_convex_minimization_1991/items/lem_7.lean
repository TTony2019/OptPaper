import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_6
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.def_4

namespace Guler1991

/-- Telescoping comparison using the composition and contraction laws. -/
private theorem telescoping_error_bound {H : Type*} [NormedAddCommGroup H]
    (C : Set H) (S : ContractiveSemigroup C)
    (σ : ℕ → ℕ → NNReal) (P : ℕ → ℕ → C → C)
    (hσid : ∀ a, σ a a = 0) (hPid : ∀ a x, P a a x = x)
    (hσ : ∀ a b c, a ≤ b → b ≤ c → σ a c = σ b c + σ a b)
    (hPcomp : ∀ a b c x, a ≤ b → b ≤ c → P a c x = P b c (P a b x))
    (hPcontractive : ∀ a b x y,
      ‖(P a b x : H) - (P a b y : H)‖ ≤ ‖(x : H) - y‖)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (x : C) :
    ‖(S.toFun (σ n (n + p)) x : H) - (P n (n + p) x : H)‖ ≤
      ∑ m ∈ Finset.Icc (n + 1) (n + p),
        ‖(S.toFun (σ (m - 1) m) (P n (m - 1) x) : H) -
          (P (m - 1) m (P n (m - 1) x) : H)‖ ∧
    ‖(S.toFun (σ n (n + p)) x : H) - (P n (n + p) x : H)‖ ≤
      ∑ m ∈ Finset.Icc (n + 1) (n + p),
        ‖(S.toFun (σ (m - 1) m) (S.toFun (σ n (m - 1)) x) : H) -
          (P (m - 1) m (S.toFun (σ n (m - 1)) x) : H)‖ := by
  constructor
  · revert hp
    induction p with
    | zero => omega
    | succ p ih =>
      intro hp
      cases p with
      | zero =>
        simp only [Nat.add_zero, Nat.add_one]
        rw [hσ n n (n + 1) le_rfl (Nat.le_succ _), S.map_add, hσid, S.map_zero]
        rw [hPcomp n n (n + 1) x le_rfl (Nat.le_succ _), hPid]
        simpa [hPid] using
          (le_refl ‖(S.toFun (σ n (n + 1)) x : H) - (P n (n + 1) x : H)‖)
      | succ p =>
        have hp' : 1 ≤ p + 1 := by omega
        have hi := ih hp'
        let q := n + (p + 1)
        have htime : σ n (q + 1) = σ q (q + 1) + σ n q :=
          hσ n q (q + 1) (by dsimp [q]; omega) (by omega)
        have hprod : P n (q + 1) x = P q (q + 1) (P n q x) :=
          hPcomp n q (q + 1) x (by dsimp [q]; omega) (by omega)
        have hstep :
            ‖(S.toFun (σ n (q + 1)) x : H) - (P n (q + 1) x : H)‖ ≤
              ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                ‖(S.toFun (σ q (q + 1)) (P n q x) : H) -
                  (P q (q + 1) (P n q x) : H)‖ := by
          rw [htime, S.map_add, hprod]
          calc
            ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                (P q (q + 1) (P n q x) : H)‖
                ≤ ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                    (S.toFun (σ q (q + 1)) (P n q x) : H)‖ +
                  ‖(S.toFun (σ q (q + 1)) (P n q x) : H) -
                    (P q (q + 1) (P n q x) : H)‖ := by
                      rw [show ((S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                        (P q (q + 1) (P n q x) : H)) =
                        ((S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                          (S.toFun (σ q (q + 1)) (P n q x) : H)) +
                        ((S.toFun (σ q (q + 1)) (P n q x) : H) -
                          (P q (q + 1) (P n q x) : H)) by abel]
                      exact norm_add_le _ _
            _ ≤ ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                  ‖(S.toFun (σ q (q + 1)) (P n q x) : H) -
                    (P q (q + 1) (P n q x) : H)‖ :=
              add_le_add (S.contractive (σ q (q + 1)) _ _) le_rfl
        rw [show n + (p + 1 + 1) = q + 1 by dsimp [q]; omega]
        have hiq :
            ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ ≤
              ∑ m ∈ Finset.Icc (n + 1) q,
                ‖(S.toFun (σ (m - 1) m) (P n (m - 1) x) : H) -
                  (P (m - 1) m (P n (m - 1) x) : H)‖ := by
          simpa [q] using hi
        calc
          ‖(S.toFun (σ n (q + 1)) x : H) - (P n (q + 1) x : H)‖
              ≤ ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                ‖(S.toFun (σ q (q + 1)) (P n q x) : H) -
                  (P q (q + 1) (P n q x) : H)‖ := hstep
          _ ≤ (∑ m ∈ Finset.Icc (n + 1) q,
                ‖(S.toFun (σ (m - 1) m) (P n (m - 1) x) : H) -
                  (P (m - 1) m (P n (m - 1) x) : H)‖) +
                ‖(S.toFun (σ q (q + 1)) (P n q x) : H) -
                  (P q (q + 1) (P n q x) : H)‖ := by
              exact add_le_add_left hiq _
          _ = ∑ m ∈ Finset.Icc (n + 1) (q + 1),
                ‖(S.toFun (σ (m - 1) m) (P n (m - 1) x) : H) -
                  (P (m - 1) m (P n (m - 1) x) : H)‖ := by
              rw [Finset.sum_Icc_succ_top (by omega)]
              simp [Nat.add_sub_cancel]
  · revert hp
    induction p with
    | zero => omega
    | succ p ih =>
      intro hp
      cases p with
      | zero =>
        simp only [Nat.add_zero, Nat.add_one]
        rw [hσ n n (n + 1) le_rfl (Nat.le_succ _), S.map_add, hσid, S.map_zero]
        simp [hσid, S.map_zero]
      | succ p =>
        have hp' : 1 ≤ p + 1 := by omega
        have hi := ih hp'
        let q := n + (p + 1)
        have htime : σ n (q + 1) = σ q (q + 1) + σ n q :=
          hσ n q (q + 1) (by dsimp [q]; omega) (by omega)
        have hprod : P n (q + 1) x = P q (q + 1) (P n q x) :=
          hPcomp n q (q + 1) x (by dsimp [q]; omega) (by omega)
        have hstep :
            ‖(S.toFun (σ n (q + 1)) x : H) - (P n (q + 1) x : H)‖ ≤
              ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                  (P q (q + 1) (S.toFun (σ n q) x) : H)‖ := by
          rw [htime, S.map_add, hprod]
          calc
            ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                (P q (q + 1) (P n q x) : H)‖
                = ‖(P q (q + 1) (P n q x) : H) -
                    (S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H)‖ :=
                  norm_sub_rev _ _
            _ ≤ ‖(P q (q + 1) (P n q x) : H) -
                    (P q (q + 1) (S.toFun (σ n q) x) : H)‖ +
                  ‖(P q (q + 1) (S.toFun (σ n q) x) : H) -
                    (S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H)‖ := by
                      rw [show ((P q (q + 1) (P n q x) : H) -
                        (S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H)) =
                        ((P q (q + 1) (P n q x) : H) -
                          (P q (q + 1) (S.toFun (σ n q) x) : H)) +
                        ((P q (q + 1) (S.toFun (σ n q) x) : H) -
                          (S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H)) by abel]
                      exact norm_add_le _ _
            _ ≤ ‖(P n q x : H) - (S.toFun (σ n q) x : H)‖ +
                  ‖(P q (q + 1) (S.toFun (σ n q) x) : H) -
                    (S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H)‖ :=
              add_le_add (hPcontractive q (q + 1) _ _) le_rfl
            _ = ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                  ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                    (P q (q + 1) (S.toFun (σ n q) x) : H)‖ := by
              congr 1 <;> exact norm_sub_rev _ _
        rw [show n + (p + 1 + 1) = q + 1 by dsimp [q]; omega]
        have hiq :
            ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ ≤
              ∑ m ∈ Finset.Icc (n + 1) q,
                ‖(S.toFun (σ (m - 1) m) (S.toFun (σ n (m - 1)) x) : H) -
                  (P (m - 1) m (S.toFun (σ n (m - 1)) x) : H)‖ := by
          simpa [q] using hi
        calc
          ‖(S.toFun (σ n (q + 1)) x : H) - (P n (q + 1) x : H)‖
              ≤ ‖(S.toFun (σ n q) x : H) - (P n q x : H)‖ +
                ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                  (P q (q + 1) (S.toFun (σ n q) x) : H)‖ := hstep
          _ ≤ (∑ m ∈ Finset.Icc (n + 1) q,
                ‖(S.toFun (σ (m - 1) m) (S.toFun (σ n (m - 1)) x) : H) -
                  (P (m - 1) m (S.toFun (σ n (m - 1)) x) : H)‖) +
                ‖(S.toFun (σ q (q + 1)) (S.toFun (σ n q) x) : H) -
                  (P q (q + 1) (S.toFun (σ n q) x) : H)‖ := by
              exact add_le_add_left hiq _
          _ = ∑ m ∈ Finset.Icc (n + 1) (q + 1),
                ‖(S.toFun (σ (m - 1) m) (S.toFun (σ n (m - 1)) x) : H) -
                  (P (m - 1) m (S.toFun (σ n (m - 1)) x) : H)‖ := by
              rw [Finset.sum_Icc_succ_top (by omega)]
              simp [Nat.add_sub_cancel]

private def blockTime (k : ℕ → ℕ) (steps : ℕ → NNReal) (a b : ℕ) : NNReal :=
  ∑ j ∈ Finset.Ioc (k a) (k b), steps j

section ResolventBlocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The factor indexed by `j + 1`, restricted to the closure of the domain. -/
private noncomputable def closureResolvent (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (steps : ℕ → NNReal)
    (hsteps : ∀ j, 1 ≤ j → 0 < steps j) (j : ℕ) (x : closure A.dom) : closure A.dom :=
  let hρ : (0 : ℝ) < (steps (j + 1) : ℝ) := by
    exact_mod_cast hsteps (j + 1) (Nat.succ_pos j)
  ⟨positiveResolvent A hA _ hρ x, subset_closure (positiveResolvent_mem_dom A hA _ hρ x)⟩

/-- Apply the resolvents at indices `k a + 1` through `k b` in increasing order. -/
private noncomputable def blockProduct (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (k : ℕ → ℕ) (steps : ℕ → NNReal)
    (hsteps : ∀ j, 1 ≤ j → 0 < steps j) (a b : ℕ) (x : closure A.dom) : closure A.dom :=
  (List.range' (k a) (k b - k a)).foldl (fun y j => closureResolvent A hA steps hsteps j y) x

private theorem blockTime_diag (k : ℕ → ℕ) (steps : ℕ → NNReal) (a : ℕ) :
    blockTime k steps a a = 0 := by
  simp [blockTime]

private theorem blockProduct_diag (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (k : ℕ → ℕ) (steps : ℕ → NNReal)
    (hsteps : ∀ j, 1 ≤ j → 0 < steps j) (a : ℕ) (x : closure A.dom) :
    blockProduct A hA k steps hsteps a a x = x := by
  simp [blockProduct]

private theorem blockTime_split (k : ℕ → ℕ) (steps : ℕ → NNReal) (hk : StrictMono k)
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    blockTime k steps a c = blockTime k steps b c + blockTime k steps a b := by
  unfold blockTime
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (hk.monotone hab) (hk.monotone hbc),
    Finset.sum_union (Finset.Ioc_disjoint_Ioc.mpr (by simp)), add_comm]

private theorem blockProduct_split (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (k : ℕ → ℕ) (steps : ℕ → NNReal)
    (hsteps : ∀ j, 1 ≤ j → 0 < steps j) (hk : StrictMono k)
    (a b c : ℕ) (x : closure A.dom) (hab : a ≤ b) (hbc : b ≤ c) :
    blockProduct A hA k steps hsteps a c x =
      blockProduct A hA k steps hsteps b c (blockProduct A hA k steps hsteps a b x) := by
  have hab' := hk.monotone hab
  have hbc' := hk.monotone hbc
  have hsplit : List.range' (k a) (k b - k a) ++ List.range' (k b) (k c - k b) =
      List.range' (k a) (k c - k a) := by
    simpa only [show k a + (k b - k a) = k b by omega,
      show (k b - k a) + (k c - k b) = k c - k a by omega] using
      (List.range'_append_1 (s := k a) (m := k b - k a) (n := k c - k b))
  unfold blockProduct
  rw [← hsplit, List.foldl_append]

private theorem blockProduct_contractive (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (k : ℕ → ℕ) (steps : ℕ → NNReal)
    (hsteps : ∀ j, 1 ≤ j → 0 < steps j) (a b : ℕ) (x y : closure A.dom) :
    ‖(blockProduct A hA k steps hsteps a b x : H) -
      (blockProduct A hA k steps hsteps a b y : H)‖ ≤ ‖(x : H) - y‖ := by
  have hfactor (j : ℕ) (u v : closure A.dom) :
      ‖(closureResolvent A hA steps hsteps j u : H) -
        (closureResolvent A hA steps hsteps j v : H)‖ ≤ ‖(u : H) - v‖ := by
    have hρ : (0 : ℝ) < (steps (j + 1) : ℝ) := by
      exact_mod_cast hsteps (j + 1) (Nat.succ_pos j)
    simpa [closureResolvent, dist_eq_norm] using
      (positiveResolvent_lipschitz A hA _ hρ).dist_le_mul (u : H) (v : H)
  unfold blockProduct
  generalize List.range' (k a) (k b - k a) = indices
  induction indices generalizing x y with
  | nil => exact le_rfl
  | cons j indices ih =>
    exact (ih (closureResolvent A hA steps hsteps j x)
      (closureResolvent A hA steps hsteps j y)).trans (hfactor j x y)

/-- Lemma 5.2, with the time sums and resolvent products formed from the same steps. -/
theorem semigroup_product_error_bound (A : SetValuedOperator H H)
    (hA : A.IsMaximalMonotone) (S : ContractiveSemigroup (closure A.dom))
    (hS : IsGeneratedMildSemigroup A S)
    (k : ℕ → ℕ) (hk : StrictMono k) (hk0 : k 0 = 0)
    (steps : ℕ → NNReal) (hsteps : ∀ j, 1 ≤ j → 0 < steps j)
    (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) (x : closure A.dom) :
    let σ := blockTime k steps
    let P := blockProduct A hA k steps hsteps
    ‖(S.toFun (σ n (n + p)) x : H) - (P n (n + p) x : H)‖ ≤
      ∑ m ∈ Finset.Icc (n + 1) (n + p),
        ‖(S.toFun (σ (m - 1) m) (P n (m - 1) x) : H) -
          (P (m - 1) m (P n (m - 1) x) : H)‖ ∧
    ‖(S.toFun (σ n (n + p)) x : H) - (P n (n + p) x : H)‖ ≤
      ∑ m ∈ Finset.Icc (n + 1) (n + p),
        ‖(S.toFun (σ (m - 1) m) (S.toFun (σ n (m - 1)) x) : H) -
          (P (m - 1) m (S.toFun (σ n (m - 1)) x) : H)‖ := by
  exact telescoping_error_bound (closure A.dom) S (blockTime k steps)
    (blockProduct A hA k steps hsteps) (blockTime_diag k steps)
    (blockProduct_diag A hA k steps hsteps) (blockTime_split k steps hk)
    (blockProduct_split A hA k steps hsteps hk)
    (blockProduct_contractive A hA k steps hsteps) n p hn hp x

end ResolventBlocks

end Guler1991
