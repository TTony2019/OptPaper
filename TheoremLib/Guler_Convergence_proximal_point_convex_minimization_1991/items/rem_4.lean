import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.cor_3

namespace Guler1991

private theorem proximal_supporting_inequality_finite_rem4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {ρ : ℝ} {x z u : H} (hρ : 0 < ρ)
    (hmin : ∀ w, f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      f w + ((‖w - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal))
    (hz_top : f z ≠ ⊤) (hu_top : f u ≠ ⊤) :
    f z + (inner ℝ (ρ⁻¹ • (x - z)) (u - z) : ℝ) ≤ f u := by
  by_contra h
  push Not at h
  let d : H := u - z
  let gap : ℝ := (f z).toReal + inner ℝ (ρ⁻¹ • (x - z)) d - (f u).toReal
  have hgap : 0 < gap := by
    dsimp [gap, d]
    rw [← EReal.coe_toReal hu_top (hproper.1 u),
      ← EReal.coe_toReal hz_top (hproper.1 z)] at h
    have h' : (f u).toReal < (f z).toReal +
        inner ℝ (ρ⁻¹ • (x - z)) (u - z) := by exact_mod_cast h
    linarith
  let C : ℝ := ‖d‖ ^ 2 / (2 * ρ)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sq_nonneg _) (by positivity)
  let t : ℝ := gap / (2 * (C + gap))
  have hden : 0 < 2 * (C + gap) := by positivity
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos hgap hden
  have ht_lt_one : t < 1 := by
    have ht_le_half : t ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).2
      dsimp [t]
      nlinarith [hC]
    linarith
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht_lt_one)
  have htC_lt_gap : t * C < gap := by
    have ht_eq : t * (2 * (C + gap)) = gap := by
      dsimp [t]
      field_simp
    nlinarith [hC, hgap, ht]
  have hconv := hconvex z u (1 - t) t (sub_nonneg.mpr (le_of_lt ht_lt_one))
    (le_of_lt ht) (by ring)
  have hmin' := hmin ((1 - t) • z + t • u)
  have hcombE : f z + ((‖z - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
      ((↑(1 - t) : EReal) * f z + (↑t : EReal) * f u) +
        ((‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) : ℝ) : EReal) :=
    hmin'.trans (add_le_add_left hconv _)
  have hcomb : (f z).toReal + ‖z - x‖ ^ 2 / (2 * ρ) ≤
      (1 - t) * (f z).toReal + t * (f u).toReal +
        ‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ρ) := by
    have hprod_z_top : (↑(1 - t) : EReal) * f z ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast h1t_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hz_top⟩
    have hprod_u_top : (↑t : EReal) * f u ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hu_top⟩
    have hprod_z_bot : (↑(1 - t) : EReal) * f z ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 z), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast h1t_nonneg)⟩
    have hprod_u_bot : (↑t : EReal) * f u ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (hproper.1 u), Or.inl (EReal.coe_ne_top _), Or.inl (by positivity)⟩
    have hsum_top : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊤ :=
      EReal.add_ne_top hprod_z_top hprod_u_top
    have hsum_bot : (↑(1 - t) : EReal) * f z + (↑t : EReal) * f u ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hprod_z_bot, hprod_u_bot⟩
    have hh := EReal.toReal_le_toReal hcombE
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 z, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hsum_top (EReal.coe_ne_top _))
    rw [EReal.toReal_add hz_top (hproper.1 z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hsum_top hsum_bot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_add hprod_z_top hprod_z_bot hprod_u_top hprod_u_bot,
      EReal.toReal_mul, EReal.toReal_mul] at hh
    norm_num at hh
    exact hh
  have hu : (1 - t) • z + t • u - x = (z - x) + t • d := by
    dsimp [d]
    module
  have hnorm : ‖(1 - t) • z + t • u - x‖ ^ 2 =
      ‖z - x‖ ^ 2 + 2 * t * inner ℝ (z - x) d + t ^ 2 * ‖d‖ ^ 2 := by
    rw [hu, norm_add_sq_real]
    rw [inner_smul_right]
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    ring
  have hlinear : inner ℝ (ρ⁻¹ • (x - z)) d = - inner ℝ (z - x) d / ρ := by
    rw [inner_smul_left]
    have hxz : x - z = -(z - x) := by module
    rw [hxz, inner_neg_left]
    rw [div_eq_mul_inv]
    rw [starRingEnd_apply, star_trivial]
    ring
  have hdescent : 0 ≤ -gap + t * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    field_simp [ne_of_gt hρ] at hcomb ⊢
    nlinarith
  linarith

private theorem proximal_residual_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) :
    ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k) := by
  intro k w
  change f (P.x k) + (inner ℝ (proximalResidual P k) (w - P.x k) : ℝ) ≤ f w
  by_cases hw_top : f w = ⊤
  · rw [hw_top]
    simp
  let i : ℕ := (k : ℕ) - 1
  have hk : i + 1 = k := Nat.sub_add_cancel k.pos
  obtain ⟨u, hu⟩ := hproper.2
  have hfinite : f (P.x (i + 1)) ≠ ⊤ := by
    intro htop
    have hstepu := (P.step i).2.2 u
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hstepu
    exact (not_le_of_gt (EReal.add_lt_top
      (ne_of_lt ((ERealFunction.mem_dom_iff f u).mp hu)) (EReal.coe_ne_top _))) hstepu
  have hsupport := proximal_supporting_inequality_finite_rem4 hproper hconvex
    (P.positive i) (P.step i).2.2 hfinite hw_top
  change f (P.x (i + 1)) +
    (inner ℝ ((ρ (i + 1))⁻¹ • (P.x i - P.x (i + 1)))
      (w - P.x (i + 1)) : ℝ) ≤ f w at hsupport
  simpa [proximalResidual, i, hk] using hsupport

private theorem proximal_global_upper_estimate_rem4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (ρ : ℕ → ℝ)
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f) :
    ∀ n, 0 < n → ∀ u, f (P.x n) - f u ≤
      (‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) : ℝ) := by
  intro n hn u
  let r : ℕ → H := fun _ => proximalResidual P ⟨n, hn⟩
  have hfund := fundamental_proximal_estimate f ρ P (proximalTime ρ) hproper hclosed hconvex
    (fun _ => rfl) n u hn r rfl
  have hσpos : 0 < proximalTime ρ n := by
    unfold proximalTime
    calc
      0 < ρ (0 + 1) := P.positive 0
      _ ≤ ∑ k ∈ Finset.range n, ρ (k + 1) :=
        Finset.single_le_sum (fun k _ => le_of_lt (P.positive k))
          (Finset.mem_range.mpr hn)
  have hq_nonneg : 0 ≤ ‖u - P.x n‖ ^ 2 / (2 * proximalTime ρ n) := by positivity
  have hr_nonneg : 0 ≤ proximalTime ρ n * ‖r n‖ ^ 2 / 2 := by positivity
  have hreal :
      ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) - ‖u - P.x n‖ ^ 2 / (2 * proximalTime ρ n) -
        proximalTime ρ n * ‖r n‖ ^ 2 / 2 ≤ ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) := by
    linarith
  exact hfund.trans (EReal.coe_le_coe hreal)

private theorem proximal_subgradient_value_ne_top_rem4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) {x : H}
    (hx : ∃ v, v ∈ subdifferential f hproper hconvex x) : f x ≠ ⊤ := by
  obtain ⟨z, hz⟩ := hproper.2
  have hztop : f z < ⊤ := (ERealFunction.mem_dom_iff f z).mp hz
  intro hxtop
  obtain ⟨v, hv⟩ := hx
  have hs := hv z
  change f z ≥ f x + (inner ℝ v (z - x) : ℝ) at hs
  rw [hxtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hs
  exact (not_le_of_gt hztop) hs

private theorem proximal_values_tendsto_sInf_rem4 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {ρ : ℕ → ℝ}
    (P : ProximalPointTrajectory f ρ) (hproper : ERealFunction.IsProper f)
    (hclosed : LowerSemicontinuous f) (hconvex : ConvexFunction ℝ f)
    (hres : ∀ k : ℕ+, proximalResidual P k ∈ subdifferential f hproper hconvex (P.x k))
    (hσ : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ f (P.x n)) Filter.atTop (nhds (sInf (Set.range f))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [] with n
    exact lt_of_lt_of_le ha (sInf_le ⟨P.x n, rfl⟩)
  · intro b hb
    obtain ⟨fu, ⟨u, rfl⟩, hu_lt_b⟩ := exists_lt_of_csInf_lt (Set.range_nonempty f) hb
    by_cases hb_top : b = ⊤
    · subst b
      refine Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      have hnpos : 0 < n := by omega
      exact lt_top_iff_ne_top.mpr
        (proximal_subgradient_value_ne_top_rem4 hproper hconvex ⟨proximalResidual P ⟨n, hnpos⟩,
          hres ⟨n, hnpos⟩⟩)
    have hfu_top : f u ≠ ⊤ := ne_top_of_le_ne_top hb_top (le_of_lt hu_lt_b)
    have hfu_bot : f u ≠ ⊥ := hproper.1 u
    have hb_bot : b ≠ ⊥ := by
      intro hb_bot
      rw [hb_bot] at hu_lt_b
      exact (not_lt_of_ge bot_le) hu_lt_b
    have hgap : 0 < b.toReal - (f u).toReal := by
      have hrewrite : ((f u).toReal : EReal) < (b.toReal : EReal) := by
        rw [EReal.coe_toReal hfu_top hfu_bot, EReal.coe_toReal hb_top hb_bot]
        exact hu_lt_b
      have hreal := EReal.coe_lt_coe_iff.mp hrewrite
      linarith
    have hinv : Filter.Tendsto (fun n ↦ (proximalTime ρ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hσ
    have hq : Filter.Tendsto (fun n ↦ ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n))
        Filter.atTop (nhds 0) := by
      convert hinv.const_mul (‖u - P.x 0‖ ^ 2 / 2) using 1
      ext n
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
      simp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hq) (b.toReal - (f u).toReal) hgap
    refine Filter.eventually_atTop.2 ⟨max N 1, fun n hn => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnpos : 0 < n := by omega
    have hq_lt : ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) < b.toReal - (f u).toReal := by
      have hσpos : 0 < proximalTime ρ n := by
        unfold proximalTime
        calc
          0 < ρ (0 + 1) := P.positive 0
          _ ≤ ∑ k ∈ Finset.range n, ρ (k + 1) :=
            Finset.single_le_sum (fun k _ => le_of_lt (P.positive k))
              (Finset.mem_range.mpr hnpos)
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg] at hh
      · exact hh
      · positivity
    have hglobal := proximal_global_upper_estimate_rem4 f ρ P hproper hclosed hconvex n hnpos u
    have hle : f (P.x n) ≤
        (‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) : EReal) + f u :=
      (EReal.sub_le_iff_le_add (Or.inl hfu_bot) (Or.inl hfu_top)).mp hglobal
    apply lt_of_le_of_lt hle
    have hreal : ‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) + (f u).toReal < b.toReal := by
      linarith
    have hcast : ((‖u - P.x 0‖ ^ 2 / (2 * proximalTime ρ n) + (f u).toReal : ℝ) : EReal) <
        (b.toReal : EReal) := EReal.coe_lt_coe hreal
    convert hcast using 1
    · rw [← EReal.coe_toReal hfu_top hfu_bot]
      norm_cast
    · exact (EReal.coe_toReal hb_top hb_bot).symm

private theorem proximal_witnesses_rem4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → EReal) (A : SetValuedOperator H H)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hA : A = subdifferential f hproper hconvex)
    (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hσ : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop)
    (hfin : sInf (Set.range f) > ⊥) :
    ∃ (x y : ℕ → H), (∀ n, x n = P.x (n + 1)) ∧
      (∀ n, y n = proximalResidual P ⟨n + 1, Nat.succ_pos n⟩) ∧
      (∀ n, y n ∈ A (x n)) ∧
      Antitone (fun n ↦ f (x n)) ∧ Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      Filter.Tendsto y Filter.atTop (nhds 0) := by
  have hres := proximal_residual_mem_subdifferential P hproper hconvex
  let r : ℕ → H := fun n => if hn : n = 0 then 0 else proximalResidual P ⟨n, Nat.pos_of_ne_zero hn⟩
  have hr : ∀ k, r (k + 1) = proximalResidual P ⟨k + 1, Nat.succ_pos _⟩ := by
    intro k
    simp [r]
  have hr0 := (finite_infimum_implies_subgradients_tend_to_zero f A hproper hclosed hconvex hA
    ρ P r hσ hfin hr hres).1
  let x : ℕ → H := fun n => P.x (n + 1)
  let y : ℕ → H := fun n => proximalResidual P ⟨n + 1, Nat.succ_pos n⟩
  have hy_r : y = fun n => r (n + 1) := by
    funext n
    simp [y, r]
  have hy0 : Filter.Tendsto y Filter.atTop (nhds 0) := by
    rw [hy_r]
    exact hr0.comp (Filter.tendsto_add_atTop_nat 1)
  have hmem : ∀ n, y n ∈ A (x n) := by
    intro n
    rw [hA]
    exact hres ⟨n + 1, Nat.succ_pos n⟩
  have hstep_desc : ∀ n, f (P.x (n + 1)) ≤ f (P.x n) := by
    intro n
    have hs := (P.step n).2.2 (P.x n)
    have hnonneg : 0 ≤ ‖P.x (n + 1) - P.x n‖ ^ 2 / (2 * ρ (n + 1)) := by
      exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) (P.positive n)))
    have hcoef : (0 : EReal) ≤
        ((‖P.x (n + 1) - P.x n‖ ^ 2 / (2 * ρ (n + 1)) : ℝ) : EReal) := by
      exact_mod_cast hnonneg
    have hadd : f (P.x (n + 1)) ≤ f (P.x (n + 1)) +
        ((‖P.x (n + 1) - P.x n‖ ^ 2 / (2 * ρ (n + 1)) : ℝ) : EReal) := by
      simpa [add_comm] using add_le_add_left hcoef (f (P.x (n + 1)))
    simpa using hadd.trans hs
  have hanti_raw : Antitone (fun n => f (P.x n)) := antitone_nat_of_succ_le hstep_desc
  have hanti : Antitone (fun n => f (x n)) := by
    intro m n hmn
    exact hanti_raw (Nat.add_le_add_right hmn 1)
  refine ⟨x, y, fun _ => rfl, fun _ => rfl, hmem, hanti, ?_, hy0⟩
  have hvalues := proximal_values_tendsto_sInf_rem4 P hproper hclosed hconvex hres hσ
  simpa [x] using hvalues.comp (Filter.tendsto_add_atTop_nat 1)

theorem ekeland_variational_principle_remark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → EReal) (A : SetValuedOperator H H)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hA : A = subdifferential f hproper hconvex)
    (ρ : ℕ → ℝ) (P : ProximalPointTrajectory f ρ)
    (hσ : Filter.Tendsto (proximalTime ρ) Filter.atTop Filter.atTop)
    (hfin : sInf (Set.range f) > ⊥) :
    ∃ (x y : ℕ → H),
      (∀ n, x n = P.x (n + 1)) ∧
      (∀ n, y n = proximalResidual P ⟨n + 1, Nat.succ_pos n⟩) ∧
      (∀ n, y n ∈ A (x n)) ∧
      Antitone (fun n ↦ f (x n)) ∧ Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      Filter.Tendsto y Filter.atTop (nhds 0) :=
  proximal_witnesses_rem4 f A hproper hclosed hconvex hA ρ P hσ hfin

/-- Unit proximal steps produce the minimizing sequence and its vanishing subgradients. -/
theorem exists_proximal_subgradient_minimizing_sequence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → EReal) (hp : ERealFunction.IsProper f) (hl : LowerSemicontinuous f)
    (hc : ConvexFunction ℝ f) (hfin : sInf (Set.range f) > ⊥) :
    ∃ (P : ProximalPointTrajectory f (fun _ => 1)) (x y : ℕ → H),
      (∀ n, x n = P.x (n + 1)) ∧
      (∀ n, y n = proximalResidual P ⟨n + 1, Nat.succ_pos n⟩) ∧
      (∀ n, y n ∈ subdifferential f hp hc (x n)) ∧
      Antitone (fun n ↦ f (x n)) ∧
      Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (sInf (Set.range f))) ∧
      Filter.Tendsto y Filter.atTop (nhds 0) := by
  let A := subdifferential f hp hc
  have hmax := subdifferential_isMaximalMonotone hp hc hl
  let J := resolvent A hmax 1 (by norm_num)
  let X : ℕ → H := fun n => J^[n] 0
  have hsucc (n : ℕ) : X (n + 1) = J (X n) := Function.iterate_succ_apply' J n 0
  have hrel (n : ℕ) : ∃ a ∈ A (X (n + 1)), X n = X (n + 1) + (1 : ℝ) • a :=
    (eq_resolvent_iff A hmax 1 (by norm_num) _ _).1 (hsucc n)
  have hstep (n : ℕ) : IsProximalPoint f 1 (X n) (X (n + 1)) := by
    obtain ⟨a, ha, he⟩ := hrel n
    have hs : a = X n - X (n + 1) := by
      rw [he, one_smul, add_sub_cancel_left]
    refine ⟨by norm_num, hp.1, fun w => ?_⟩
    have hquad : ‖X (n + 1) - X n‖ ^ 2 / (2 * (1 : ℝ)) ≤
        inner ℝ a (w - X (n + 1)) + ‖w - X n‖ ^ 2 / (2 * (1 : ℝ)) := by
      rw [norm_sub_rev (X (n + 1)) (X n), ← hs,
        show w - X n = (w - X (n + 1)) - a by rw [hs]; abel,
        norm_sub_sq_real, real_inner_comm (w - X (n + 1)) a]
      linarith [sq_nonneg ‖w - X (n + 1)‖]
    calc
      _ ≤ (f (X (n + 1)) + (inner ℝ a (w - X (n + 1)) : EReal)) +
          ((‖w - X n‖ ^ 2 / (2 * (1 : ℝ)) : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add]
        exact add_le_add_right (EReal.coe_le_coe hquad) _
      _ ≤ _ := add_le_add_left (ha w) _
  let P : ProximalPointTrajectory f (fun _ => 1) :=
    ⟨X, fun _ => by norm_num, hstep, fun n z hz => by
      apply ((proximalPoint_subdifferential_resolvent hp hc (hstep n)).2 z).1
      refine ⟨_, (proximalPoint_subdifferential_resolvent hp hc hz).1, ?_⟩
      simp
    ⟩
  have hσ : Filter.Tendsto (proximalTime (fun _ => 1)) Filter.atTop Filter.atTop := by
    have ht : proximalTime (fun _ => 1) = fun n : ℕ => (n : ℝ) := by
      funext n
      simp [proximalTime]
    rw [ht]
    exact tendsto_natCast_atTop_atTop
  obtain ⟨x, y, h⟩ := proximal_witnesses_rem4 f A hp hl hc rfl _ P hσ hfin
  exact ⟨P, x, y, h⟩
end Guler1991
