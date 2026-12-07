import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_bridge
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_2
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_thm_5
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.support_ext_thm_1
import TheoremLib.Attouch_Comparative_analysis_of_accelerated_gradient_algorithms_for_convex_optimization_high_and_super_resolution_ODE_approach_2024.items.def_1

namespace Comparative2024
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded extrapolation transfers the O(1/k) and o(1/k) velocity rates.
The backward shift is kept explicit so no initialization is assumed. -/
theorem extrapolation_velocity_bound (x y : ℕ → H) (a c : ℝ) (hc : 0 ≤ c)
    (hn : ∀ k : ℕ, 1 ≤ k → y k = x k + (1-a/(k : ℝ)) • (x k-x (k-1)))
    (k : ℕ) (hk : 2 ≤ k) (ha : 0 ≤ a) (hka : a ≤ (k : ℝ)-1)
    (h1 : ‖x k - x (k-1)‖ ≤ c / (k : ℝ))
    (h2 : ‖x (k-1) - x (k-1-1)‖ ≤ c / ((k-1 : ℕ) : ℝ)) :
    ‖y k - y (k-1)‖ ≤ 4*c/(k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hkprev : 1 ≤ k-1 := by omega
  have hcast : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by push_cast [Nat.cast_sub hk1]; ring
  have hkpos : 0 < (k : ℝ) := by positivity
  have hprevpos : 0 < ((k-1 : ℕ) : ℝ) := by positivity
  have hcoeff (j : ℕ) (hj : 0 < (j : ℝ)) (haj : a ≤ (j : ℝ)) :
      |1 - a / (j : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by rw [sub_nonneg]; exact (div_le_one hj).2 haj)]
    exact sub_le_self _ (div_nonneg ha hj.le)
  have hd1 := hn k hk1
  have hd2 := hn (k-1) hkprev
  rw [hd1,hd2]
  have hdecomp :
      x k + (1-a/(k : ℝ)) • (x k-x (k-1)) -
        (x (k-1)+(1-a/((k-1 : ℕ) : ℝ)) • (x (k-1)-x (k-1-1))) =
      (x k-x (k-1))+(1-a/(k : ℝ)) • (x k-x (k-1)) -
        (1-a/((k-1 : ℕ) : ℝ)) • (x (k-1)-x (k-1-1)) := by module
  rw [hdecomp]
  have hc1 := hcoeff k hkpos (by linarith)
  have hc2 := hcoeff (k-1) hprevpos (by rw [hcast]; exact hka)
  have hv : ‖(x k-x (k-1))+(1-a/(k : ℝ)) • (x k-x (k-1)) -
      (1-a/((k-1 : ℕ) : ℝ)) • (x (k-1)-x (k-1-1))‖ ≤
      2*‖x k-x (k-1)‖+‖x (k-1)-x (k-1-1)‖ := by
    have hnorm := norm_sub_le ((x k-x (k-1))+(1-a/(k : ℝ)) • (x k-x (k-1)))
      ((1-a/((k-1 : ℕ) : ℝ)) • (x (k-1)-x (k-1-1)))
    have hadd := norm_add_le (x k-x (k-1)) ((1-a/(k : ℝ)) • (x k-x (k-1)))
    rw [norm_smul,Real.norm_eq_abs] at hnorm hadd
    nlinarith [mul_le_mul_of_nonneg_right hc1 (norm_nonneg (x k-x (k-1))),
      mul_le_mul_of_nonneg_right hc2 (norm_nonneg (x (k-1)-x (k-1-1)))]
  have hratio : c / ((k-1 : ℕ) : ℝ) ≤ 2*c/(k : ℝ) := by
    rw [div_le_div_iff₀ hprevpos hkpos,hcast]
    have hk2 : 2 ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  calc
    _ ≤ 2*‖x k-x (k-1)‖+‖x (k-1)-x (k-1-1)‖ := hv
    _ ≤ 2*(c/(k : ℝ))+c/((k-1 : ℕ) : ℝ) := by linarith
    _ ≤ 2*(c/(k : ℝ))+2*c/(k : ℝ) := add_le_add_right hratio _
    _ = 4*c/(k : ℝ) := by ring


theorem extrapolation_velocity_rates (f : H → ℝ) (a s : ℝ) (x y : ℕ → H)
    (hn : ComparativeSupport.IsNAG a s f x y) (ha : 3 ≤ a) :
    (Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x k-x (k-1)‖) (fun k => 1/(k : ℝ)) →
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖y k-y (k-1)‖) (fun k => 1/(k : ℝ))) ∧
    (Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖x k-x (k-1)‖) (fun k => 1/(k : ℝ)) →
      Asymptotics.IsLittleO Filter.atTop (fun k : ℕ => ‖y k-y (k-1)‖) (fun k => 1/(k : ℝ))) := by
  have hlarge : ∀ᶠ k : ℕ in Filter.atTop, 2 ≤ k ∧ a ≤ (k : ℝ)-1 := by
    obtain ⟨N,hN⟩ := exists_nat_ge (a+1)
    filter_upwards [Filter.eventually_ge_atTop (max 2 N)] with k hk
    refine ⟨le_trans (le_max_left _ _) hk,?_⟩
    have hnk : (N : ℝ) ≤ k := by exact_mod_cast (le_trans (le_max_right _ _) hk)
    linarith
  have hbound (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ᶠ k : ℕ in Filter.atTop, ‖x k-x (k-1)‖ ≤ c/(k : ℝ)) :
      ∀ᶠ k : ℕ in Filter.atTop, ‖y k-y (k-1)‖ ≤ 4*c/(k : ℝ) := by
    filter_upwards [h, (Filter.tendsto_sub_atTop_nat 1).eventually h,hlarge] with k hk hp hl
    exact extrapolation_velocity_bound x y a c hc (fun k hk => (hn k hk).2.1)
      k hl.1 (by linarith) hl.2 hk hp
  constructor
  · intro h
    obtain ⟨c,hc⟩ := Asymptotics.isBigO_iff.mp h
    have h : ∀ᶠ k : ℕ in Filter.atTop, ‖x k-x (k-1)‖ ≤ |c|/(k : ℝ) := by
      filter_upwards [hc,Filter.eventually_ge_atTop 1] with k hk hk1
      have hnonneg : 0 ≤ (1 : ℝ)/(k : ℝ) := by positivity
      simpa [Real.norm_eq_abs,abs_of_nonneg hnonneg,abs_of_nonneg (norm_nonneg _),div_eq_mul_inv]
        using hk.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg (1/(k : ℝ))))
    refine Asymptotics.isBigO_iff.mpr ⟨4*|c|,?_⟩
    filter_upwards [hbound |c| (abs_nonneg c) h,Filter.eventually_ge_atTop 1] with k hk hk1
    simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ)/(k : ℝ)),div_eq_mul_inv] using hk
  · intro h
    refine Asymptotics.IsLittleO.of_bound fun e he => ?_
    have hb := h.bound (by positivity : 0 < e/4)
    have h : ∀ᶠ k : ℕ in Filter.atTop, ‖x k-x (k-1)‖ ≤ (e/4)/(k : ℝ) := by
      filter_upwards [hb,Filter.eventually_ge_atTop 1] with k hk hk1
      simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ)/(k : ℝ)),div_eq_mul_inv] using hk
    filter_upwards [hbound (e/4) (by positivity) h,Filter.eventually_ge_atTop 1] with k hk hk1
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ)/(k : ℝ))]
    convert hk using 1 <;> ring
end Comparative2024

structure RAGConvergenceConclusion {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (a s : ℝ) (y : ℕ → H) (z : H) : Prop where
  energy_nonincreasing : ∀ k : ℕ, 2*a-3 ≤ (k : ℝ) →
    ragEnergy a (Real.sqrt s) f g y z (k+1) ≤ ragEnergy a (Real.sqrt s) f g y z k
  objective_rate : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => f (y k)-f z) (fun k => 1/(k : ℝ)^2)
  velocity_rate : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖y k-y (k-1)‖) (fun k => 1/(k : ℝ))
  weighted_gradient_summable : Summable (fun k : ℕ => (k : ℝ)^2 * ‖g (y k)‖^2)
  improved_objective_rate : 3 < a → Asymptotics.IsLittleO Filter.atTop
    (fun k : ℕ => f (y k)-f z) (fun k => 1/(k : ℝ)^2)
  improved_velocity_rate : 3 < a → Asymptotics.IsLittleO Filter.atTop
    (fun k : ℕ => ‖y k-y (k-1)‖) (fun k => 1/(k : ℝ))
  weak_limit : 3 < a → ∃ limit : H, IsMinOn f Set.univ limit ∧ ∀ u : H,
    Filter.Tendsto (fun k : ℕ => inner ℝ (y k) u) Filter.atTop (nhds (inner ℝ limit u))
  weighted_objective_summable : 3 < a → Summable (fun k : ℕ => (k : ℝ)*(f (y k)-f z))

theorem rag_convergence_positive_L {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (L a s : ℝ) (y w : ℕ → H) (z : H)
    (hp : IsConvexSmoothMinimization f g L z) (hy : IsRAG a s g y w)
    (hInit : w 0 = y 0-s • g (y 0)) (ha : 3 ≤ a) (hs : 0 < s)
    (hL : 0 < L) (hsL : s*L < 1) : RAGConvergenceConclusion f g a s y z := by
  have hd := fun u => (hp.2.1 u).hasFDerivAt
  have hl := Comparative2024.problem_lipschitz hp
  have hm : IsMinOn f Set.univ z := fun u _ => hp.2.2.2 u
  have hg := Comparative2024.canonical_gradient f g hp.2.1
  have hb := Comparative2024.rag_bridge hp.2.1 hy
  have hi : w 0 = y 0-s • gradient f (y 0) := by simpa [hg] using hInit
  obtain ⟨x,hx,hn⟩ := (ComparativeSupport.nag_rag_equivalence a s f y y w).2 hb
    (hp.2.1 (y 0)).differentiableAt hi (fun h => by linarith)
  obtain ⟨_,_,hv,hstrict⟩ := ComparativeSupport.nag_lyapunov_rates a s L f g x y z hp.1 hd hl hL hm hn ha hs hsL.le
  have velocity := Comparative2024.extrapolation_velocity_rates f a s x y hn ha
  obtain ⟨ho,hr⟩ := ComparativeSupport.rag_inherits_nag_rates a s L f g y w z hp.1 hd hl hm hb hi ha hL hs hsL.le
  obtain ⟨he,hgs,hos⟩ := ComparativeSupport.rag_energy_descent a s L f g y w z hp.1 hd hl hm hb ha hs hL hsL
  refine ⟨?_,ho,velocity.1 hv,hgs,fun h => (hr h).1,
    fun h => velocity.2 (hstrict h).2.1,?_,hos⟩
  · intro k hk
    simpa [ragEnergy,ragEnergyVector,ragVelocity,ComparativeSupport.ragEnergy,
      ComparativeSupport.discreteVelocity,hg] using he k hk
  · intro h
    obtain ⟨_,limit,_,_,hmin,hw,_⟩ := (hr h).2
    exact ⟨limit,hmin,
      (ComparativeSupport.weakConvergence_sequence_iff_forall_tendsto_inner_right y limit).1 hw⟩

/-- A slightly larger positive Lipschitz bound covers L = 0 as well, while
preserving the strict step-size condition of Theorem 3.1. -/
theorem rag_convergence_theorem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (g : H → H) (L a s : ℝ) (y w : ℕ → H) (z : H)
    (hp : IsConvexSmoothMinimization f g L z) (hy : IsRAG a s g y w)
    (hInit : w 0 = y 0-s • g (y 0)) (ha : 3 ≤ a) (hs : 0 < s)
    (hsL : s*L < 1) : RAGConvergenceConclusion f g a s y z := by
  let U : ℝ := (L+1/s)/2
  have hL : 0 ≤ L := hp.2.2.1.1
  have hU : 0 < U := by dsimp [U]; positivity
  have hbound : L ≤ U := by
    have hLt : L < 1/s := (lt_div_iff₀ hs).2 (by nlinarith)
    dsimp [U]
    linarith
  have hsU : s*U < 1 := by
    have he : s*(1/s) = 1 := by field_simp
    dsimp [U]
    nlinarith
  have hp' : IsConvexSmoothMinimization f g U z := by
    refine ⟨hp.1,hp.2.1,⟨hU.le,?_⟩,hp.2.2.2⟩
    intro u v
    exact (hp.2.2.1.2 u v).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  exact rag_convergence_positive_L f g U a s y w z hp' hy hInit ha hs hU hsU
