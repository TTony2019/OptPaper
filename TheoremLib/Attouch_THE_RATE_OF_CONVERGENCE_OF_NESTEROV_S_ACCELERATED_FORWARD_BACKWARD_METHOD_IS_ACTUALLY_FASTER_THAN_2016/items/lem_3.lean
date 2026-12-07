import Mathlib
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.def_2
import TheoremLib.Attouch_THE_RATE_OF_CONVERGENCE_OF_NESTEROV_S_ACCELERATED_FORWARD_BACKWARD_METHOD_IS_ACTUALLY_FASTER_THAN_2016.items.lem_1

namespace AttouchRate

private theorem finite_sum_le_of_range_bound {f : ℕ → ℝ} {B : ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (hrange : ∀ n, ∑ i ∈ Finset.range n, f i ≤ B) (u : Finset ℕ) :
    ∑ i ∈ u, f i ≤ B := by
  have hsubset : u ⊆ Finset.range (u.sup id + 1) := by
    intro i hi
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine le_trans ?_ (hrange (u.sup id + 1))
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
    intro i _ _
    exact hf i)

/-- Real telescoping and summability estimate for the finite-objective case. -/
private theorem real_weighted_error_bound (theta : ℕ → ℝ) (E1 s alpha : ℝ)
    (halpha : 3 < alpha) (hs : 0 < s) (htheta : ∀ k, 0 ≤ theta k)
    (E : ℕ → ℝ) (hE1 : E 1 = E1) (henergy_nonneg : ∀ k, 0 ≤ E k)
    (hrec : ∀ k, E (k + 1) + 2 * s * ((alpha - 3) / (alpha - 1)) * (k : ℝ) * theta k ≤ E k) :
    (∑' k : ℕ, (k : ℝ) * theta k) ≤ (alpha - 1) * E1 / (2 * s * (alpha - 3)) := by
  let f : ℕ → ℝ := fun k => (k : ℝ) * theta k
  let c : ℝ := 2 * s * ((alpha - 3) / (alpha - 1))
  have ha3 : 0 < alpha - 3 := by linarith
  have ha1 : 0 < alpha - 1 := by linarith
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos (mul_pos (by norm_num) hs) (div_pos ha3 ha1)
  have hfnn : ∀ k, 0 ≤ f k := by
    intro k
    exact mul_nonneg (Nat.cast_nonneg k) (htheta k)
  have hstep : ∀ k, c * f k + E (k + 1) ≤ E k := by
    intro k
    simpa [c, f, add_comm, add_left_comm, add_assoc, mul_assoc] using hrec k
  have hpartial : ∀ n : ℕ, c * (∑ i ∈ Finset.range (n + 1), f i) + E (n + 1) ≤ E1 := by
    intro n
    induction n with
    | zero => simp [f, hE1]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith [hstep (n + 1)]
  have hrange : ∀ m : ℕ, ∑ i ∈ Finset.range m, f i ≤ E1 / c := by
    intro m
    cases m with
    | zero =>
      simp
      rw [← hE1]
      exact div_nonneg (henergy_nonneg 1) hc.le
    | succ n =>
      apply (le_div_iff₀ hc).2
      have hbound : c * (∑ i ∈ Finset.range (n + 1), f i) ≤ E1 := by
        linarith [hpartial n, henergy_nonneg (n + 1)]
      simpa [mul_comm] using hbound
  have hsum : Summable f := summable_of_sum_range_le hfnn hrange
  have htsum : ∑' k : ℕ, f k ≤ E1 / c :=
    hsum.tsum_le_of_sum_le (finite_sum_le_of_range_bound hfnn hrange)
  have hrewrite : E1 / c = (alpha - 1) * E1 / (2 * s * (alpha - 3)) := by
    dsimp [c]
    field_simp [ne_of_gt hs, ne_of_gt ha3, ne_of_gt ha1]
  simpa [f, hrewrite] using htsum

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (hyp : HypothesisH H) {alpha : ℝ}
  (run : AcceleratedForwardBackward hyp.phi hyp.psi hyp.s alpha) (halpha : 3 < alpha)
  (xstar : H) (hxstar : xstar ∈ argminSet (fun u => hyp.psi u + (hyp.phi u : EReal)))

local notation "Θ" => (fun u => hyp.psi u + (hyp.phi u : EReal))
local notation "d" => (fun k : ℕ => Θ (run.x k) - minimumValue Θ xstar hxstar)
local notation "E" => lyapunovEnergy hyp run (le_of_lt halpha) xstar hxstar
local notation "Z" => zSequence run.x run.y alpha (lt_trans (by norm_num : (1 : ℝ) < 3) halpha)
local notation "G" => forwardBackwardResidual hyp.phi run.differentiable_phi run.proximal_mapping
local notation "c" => ((2 * hyp.s * ((alpha - 3) / (alpha - 1))) : ℝ)
local notation "P" => (fun N : ℕ => ∑ i ∈ Finset.range N, (((i + 1 : ℕ) : ℝ) : EReal) * d (i + 1))

private lemma fact3_objective_ne_bot (u : H) : Θ u ≠ ⊥ := by
  exact EReal.add_ne_bot_iff.mpr ⟨hyp.psi_proper.1 u, EReal.coe_ne_bot _⟩

include hxstar in
private lemma fact3_minimum_lt_top : Θ xstar < ⊤ := by
  obtain ⟨u, hu⟩ := hyp.psi_proper.2
  exact (hxstar u).trans_lt (EReal.add_lt_top (ne_of_lt hu) (EReal.coe_ne_top _))

private lemma fact3_next_objective_lt_top (k : ℕ) (hk : 1 ≤ k) :
    Θ (run.x (k + 1)) < ⊤ := by
  rw [run.update k hk]
  let u := run.y k - hyp.s • gradient hyp.phi (run.y k)
  let p := run.proximal_mapping.prox u
  have hsub := run.proximal_mapping.optimality u
  rw [ERealFunction.mem_subdifferential_iff] at hsub
  obtain ⟨v, hv⟩ := hyp.psi_proper.2
  have hp : hyp.psi p < ⊤ := by
    by_contra! h
    have htop : hyp.psi p = ⊤ := top_le_iff.mp h
    have hc := hsub v
    rw [htop] at hc
    have he : (⊤ : EReal) ≤ hyp.psi v := by
      simpa only [EReal.top_add_coe, add_comm] using hc
    exact (not_le_of_gt hv) he
  exact EReal.add_lt_top hp.ne (EReal.coe_ne_top _)

private lemma fact3_gap_nonneg (k : ℕ) : 0 ≤ d k := by
  exact (EReal.sub_nonneg
    (Or.inr (fact3_minimum_lt_top hyp xstar hxstar).ne)
    (Or.inr (fact3_objective_ne_bot hyp xstar))).mpr (hxstar (run.x k))

private lemma fact3_energy_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ E k hk := by
  have ha : 0 ≤ alpha - 1 := by linarith
  have hw : 0 ≤ (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 := by
    have := hyp.s_pos
    positivity
  unfold lyapunovEnergy minimumValue
  exact add_nonneg (mul_nonneg (EReal.coe_nonneg.mpr hw) (fact3_gap_nonneg hyp run xstar hxstar k))
    (EReal.coe_nonneg.mpr (mul_nonneg ha (sq_nonneg _)))

private lemma fact3_energy_eq_top_iff (k : ℕ) (hk : 1 ≤ k) :
    E k hk = ⊤ ↔ Θ (run.x k) = ⊤ := by
  have hmin := EReal.coe_toReal (fact3_minimum_lt_top hyp xstar hxstar).ne
    (fact3_objective_ne_bot hyp xstar)
  simp only [lyapunovEnergy, minimumValue]
  dsimp only at hmin
  constructor
  · intro henergy
    by_contra htop
    have hcur := EReal.coe_toReal htop (fact3_objective_ne_bot hyp (run.x k))
    rw [← hcur, ← hmin] at henergy
    simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add] at henergy
    exact EReal.coe_ne_top _ henergy
  · intro htop
    have ha : 0 < alpha - 1 := by linarith
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkpos : 0 < (k : ℝ) + alpha - 2 := by linarith
    have hw : 0 < (2 * hyp.s / (alpha - 1)) * ((k : ℝ) + alpha - 2) ^ 2 := by
      have := hyp.s_pos
      positivity
    rw [htop, ← hmin, EReal.top_sub_coe, EReal.coe_mul_top_of_pos hw, EReal.top_add_coe]

/-- The auxiliary sequence update in (11). -/
private lemma fact3_z_succ (k : ℕ) (hk : 1 ≤ k) :
    Z (k + 1) = Z k -
      (hyp.s * ((k : ℝ) + alpha - 1) / (alpha - 1)) • G (run.y k) := by
  rw [run.zSequence_eq_iterate (le_of_lt halpha) (k + 1) (by omega),
    show k + 1 - 1 = k by omega, accelerated_update_eq_residual run k hk]
  unfold zSequence
  push_cast
  simp only [add_sub_cancel_right, smul_sub, smul_smul]
  have ha : alpha - 1 ≠ 0 := by linarith
  have hy : 1 + (k : ℝ) / (alpha - 1) = ((k : ℝ) + alpha - 1) / (alpha - 1) := by
    field_simp [ha]
    <;> ring
  have hg : hyp.s + (k : ℝ) / (alpha - 1) * hyp.s =
      hyp.s * ((k : ℝ) + alpha - 1) / (alpha - 1) := by
    field_simp [ha]
    <;> ring
  calc
    _ = (1 + (k : ℝ) / (alpha - 1)) • run.y k -
        ((k : ℝ) / (alpha - 1)) • run.x k -
        (hyp.s + (k : ℝ) / (alpha - 1) * hyp.s) • G (run.y k) := by
      simp only [add_smul, one_smul]
      abel
    _ = _ := by rw [hy, hg]

/-- Identify the run's residual with the one in the descent inequality. -/
private lemma fact3_residual_eq_descent_residual (y : H) :
    let prox := ProximalMapping.ofProper hyp.s_pos hyp.psi_proper hyp.psi_lsc
      (by
        intro u v t ht0 ht1
        simpa only [add_comm] using hyp.psi_convex v u t ht0 ht1)
    G y = hyp.s⁻¹ • (y - prox.prox (y - hyp.s • hyp.gradPhi y)) := by
  intro prox
  have hgrad : HasGradientAt hyp.phi (hyp.gradPhi y) y :=
    hasGradientAt_iff_hasFDerivAt.mpr (hyp.gradPhi_is_gradient y)
  let u := y - hyp.s • hyp.gradPhi y
  have heq : prox.prox u = run.proximal_mapping.prox u :=
    run.proximal_mapping.unique u _ (prox.optimality u)
  unfold forwardBackwardResidual
  rw [hgrad.gradient]
  change hyp.s⁻¹ • (y - run.proximal_mapping.prox u) = hyp.s⁻¹ • (y - prox.prox u)
  rw [heq]

include hxstar in
/-- The weighted comparison in equation (15) on the finite part of the domain. -/
private lemma fact3_weighted_comparison (k : ℕ) (hk : 1 ≤ k)
    (hfinite : Θ (run.x k) < ⊤) :
    let a := alpha - 1
    let t := (k : ℝ) + a
    let g := G (run.y k)
    (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal ≤
      ((k : ℝ) / t) * ((Θ (run.x k)).toReal - (Θ xstar).toReal) +
        (a / t) * inner ℝ g (Z k - xstar) - (hyp.s / 2) * ‖g‖ ^ 2 := by
  dsimp only
  let a := alpha - 1
  let t := (k : ℝ) + a
  let g := G (run.y k)
  have ha : 0 < a := by dsimp [a]; linarith
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have ht : 0 < t := add_pos_of_nonneg_of_pos hk0 ha
  have hconv (u v : H) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
      hyp.psi (r • u + (1 - r) • v) ≤
        (r : EReal) * hyp.psi u + (1 - r : EReal) * hyp.psi v := by
    simpa only [add_comm, EReal.coe_sub, EReal.coe_one] using hyp.psi_convex v u r hr0 hr1
  have hnext := EReal.coe_toReal (fact3_next_objective_lt_top hyp run k hk).ne
    (fact3_objective_ne_bot hyp (run.x (k + 1)))
  have hmin := EReal.coe_toReal (fact3_minimum_lt_top hyp xstar hxstar).ne
    (fact3_objective_ne_bot hyp xstar)
  have hcur := EReal.coe_toReal hfinite.ne (fact3_objective_ne_bot hyp (run.x k))
  have hcompare (u : H) (hu : ((Θ u).toReal : EReal) = Θ u) :
      (Θ (run.x (k + 1))).toReal ≤
        (Θ u).toReal + inner ℝ g (run.y k - u) - hyp.s / 2 * ‖g‖ ^ 2 := by
    have h := forward_backward_descent_inequality hyp.psi hyp.phi hyp.gradPhi hyp.L hyp.s
      hyp.psi_proper hyp.psi_lsc (fun {u v r} => hconv u v r) hyp.phi_convex
      hyp.gradPhi_is_gradient hyp.L_pos ⟨hyp.s_pos, hyp.s_le_inv_L⟩ hyp.grad_lipschitz u (run.y k)
    change Θ (run.y k - hyp.s • _) ≤ Θ u + _ - _ at h
    rw [← fact3_residual_eq_descent_residual hyp run (run.y k),
      ← accelerated_update_eq_residual run k hk, ← hnext, ← hu,
      ← EReal.coe_add, ← EReal.coe_sub] at h
    exact EReal.coe_le_coe_iff.mp h
  have hweight : (k : ℝ) / t + a / t = 1 := by rw [← add_div]; exact div_self ht.ne'
  have hvec : ((k : ℝ) / t) • (run.y k - run.x k) +
      (a / t) • (run.y k - xstar) = (a / t) • (Z k - xstar) := by
    unfold zSequence
    rw [show ((k : ℝ) + alpha - 1) / (alpha - 1) = t / a by
      congr 1
      dsimp [t, a]
      ring]
    change ((k : ℝ) / t) • (run.y k - run.x k) + (a / t) • (run.y k - xstar) =
      (a / t) • ((t / a) • run.y k - ((k : ℝ) / a) • run.x k - xstar)
    have hy : a / t * (t / a) = 1 := by field_simp [ha.ne', ht.ne']
    have hx : a / t * ((k : ℝ) / a) = (k : ℝ) / t := by field_simp [ha.ne', ht.ne']
    simp only [smul_sub, smul_smul, hy, hx, one_smul]
    calc
      _ = ((k : ℝ) / t + a / t) • run.y k -
          ((k : ℝ) / t) • run.x k - (a / t) • xstar := by
        rw [add_smul]
        abel
      _ = _ := by rw [hweight, one_smul]
  have hinner := congrArg (fun v : H => inner ℝ g v) hvec
  simp only [inner_add_right, real_inner_smul_right] at hinner
  have h₁ := mul_le_mul_of_nonneg_left (hcompare (run.x k) hcur) (div_nonneg hk0 ht.le)
  have h₂ := mul_le_mul_of_nonneg_left (hcompare xstar hmin) (div_nonneg ha.le ht.le)
  change (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal ≤
    ((k : ℝ) / t) * ((Θ (run.x k)).toReal - (Θ xstar).toReal) +
      (a / t) * inner ℝ g (Z k - xstar) - hyp.s / 2 * ‖g‖ ^ 2
  have hw₁ := congrArg (fun r : ℝ => r * (Θ (run.x (k + 1))).toReal) hweight
  have hw₂ := congrArg (fun r : ℝ => r * (hyp.s / 2 * ‖g‖ ^ 2)) hweight
  have hw₃ := congrArg (fun r : ℝ => r * (Θ xstar).toReal) hweight
  dsimp only at h₁ h₂ hw₁ hw₂ hw₃ ⊢
  linarith only [h₁, h₂, hw₁, hw₂, hw₃, hinner]

/-- The weighted decrement from (16) on the finite part of the domain. -/
private lemma fact3_descent_finite (k : ℕ) (hk : 1 ≤ k)
    (hfinite : Θ (run.x k) < ⊤) :
    E (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) + ((c * (k : ℝ) : ℝ) : EReal) * d k ≤
      E k hk := by
  let a := alpha - 1
  let t := (k : ℝ) + a
  let g := G (run.y k)
  let gap := (Θ (run.x k)).toReal - (Θ xstar).toReal
  let dn := (Θ (run.x (k + 1))).toReal - (Θ xstar).toReal
  let v := Z k - xstar
  have ha : 0 < a := by dsimp [a]; linarith
  have hs := hyp.s_pos
  have ht : 0 < t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) ha
  have hmin := EReal.coe_toReal (fact3_minimum_lt_top hyp xstar hxstar).ne
    (fact3_objective_ne_bot hyp xstar)
  have hcur := EReal.coe_toReal hfinite.ne (fact3_objective_ne_bot hyp (run.x k))
  have hnext := EReal.coe_toReal (fact3_next_objective_lt_top hyp run k hk).ne
    (fact3_objective_ne_bot hyp (run.x (k + 1)))
  have hd : 0 ≤ gap := by
    apply sub_nonneg.mpr
    apply EReal.coe_le_coe_iff.mp
    rw [hmin, hcur]
    exact hxstar (run.x k)
  have hz : Z (k + 1) - xstar = v - (hyp.s * t / a) • g := by
    rw [fact3_z_succ hyp run halpha k hk]
    have hc : (k : ℝ) + alpha - 1 = t := by dsimp [t, a]; ring
    rw [hc]
    dsimp only [v, g, a]
    abel
  have hn : ‖Z (k + 1) - xstar‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
        (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2 := by
    rw [hz, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g v, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have hc : (↑(k + 1) : ℝ) + alpha - 2 = t := by push_cast; dsimp [t, a]; ring
  have hc' : (k : ℝ) + alpha - 2 = t - 1 := by dsimp [t, a]; ring
  have hcompare : dn ≤ (k : ℝ) / t * gap + a / t * inner ℝ g v - hyp.s / 2 * ‖g‖ ^ 2 :=
    fact3_weighted_comparison hyp run halpha xstar hxstar k hk hfinite
  have hscaled := mul_le_mul_of_nonneg_left hcompare
    (show 0 ≤ 2 * hyp.s / a * t ^ 2 by positivity)
  have hscaled' : 2 * hyp.s / a * t ^ 2 * dn ≤
      (2 * hyp.s / a) * ((k : ℝ) * t) * gap +
        2 * hyp.s * t * inner ℝ g v - hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2 := by
    convert hscaled using 1 <;> field_simp [ha.ne', ht.ne'] <;> ring
  have hcoeff : (t - 1) ^ 2 - (k : ℝ) * t - (alpha - 3) * (k : ℝ) =
      (alpha - 2) ^ 2 := by dsimp [t, a]; ring
  simp only [lyapunovEnergy, minimumValue]
  dsimp only at hcur hnext hmin
  rw [hc, hc', hn, ← hcur, ← hnext, ← hmin]
  simp only [← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  change 2 * hyp.s / a * t ^ 2 * dn +
      a * (‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
        (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2) +
      2 * hyp.s * ((alpha - 3) / a) * (k : ℝ) * gap ≤
    2 * hyp.s / a * (t - 1) ^ 2 * gap + a * ‖v‖ ^ 2
  have hcancel : a * (‖v‖ ^ 2 - 2 * (hyp.s * t / a) * inner ℝ g v +
      (hyp.s * t / a) ^ 2 * ‖g‖ ^ 2) =
      a * ‖v‖ ^ 2 - 2 * hyp.s * t * inner ℝ g v + hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2 := by
    field_simp [ha.ne']
  rw [hcancel]
  calc
    _ ≤ (2 * hyp.s / a * ((k : ℝ) * t) * gap +
          2 * hyp.s * t * inner ℝ g v - hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2) +
          (a * ‖v‖ ^ 2 - 2 * hyp.s * t * inner ℝ g v + hyp.s ^ 2 * t ^ 2 / a * ‖g‖ ^ 2) +
          2 * hyp.s * ((alpha - 3) / a) * (k : ℝ) * gap :=
      add_le_add (add_le_add hscaled' (le_refl _)) (le_refl _)
    _ = 2 * hyp.s / a * ((k : ℝ) * t + (alpha - 3) * (k : ℝ)) * gap + a * ‖v‖ ^ 2 := by
      ring
    _ ≤ _ := by
      have hcoefle : (k : ℝ) * t + (alpha - 3) * (k : ℝ) ≤ (t - 1) ^ 2 := by
        linarith only [hcoeff, sq_nonneg (alpha - 2)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoefle (by positivity)) hd)
        (le_refl _)

private lemma fact3_partial_sum_bound (hfinite : Θ (run.x 1) < ⊤) (N : ℕ) :
    (c : EReal) * P N + E (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) ≤
      E 1 le_rfl := by
  have ha : 0 < alpha - 1 := by linarith
  have ha3 : 0 < alpha - 3 := by linarith
  have hs := hyp.s_pos
  have hc : 0 ≤ (c : EReal) := EReal.coe_nonneg.mpr (by positivity)
  induction N with
  | zero => simp
  | succ n ih =>
    have hcur : Θ (run.x (n + 1)) < ⊤ := by
      cases n with
      | zero => exact hfinite
      | succ n => exact fact3_next_objective_lt_top hyp run (n + 1) (by omega)
    have hstep := fact3_descent_finite hyp run halpha xstar hxstar (n + 1) (by omega) hcur
    have hsplit : (c : EReal) * P (n + 1) =
        (c : EReal) * P n + ((c * ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) * d (n + 1) := by
      have hsum : P (n + 1) = P n + (((n + 1 : ℕ) : ℝ) : EReal) * d (n + 1) := by
        exact Finset.sum_range_succ _ n
      rw [hsum, EReal.left_distrib_of_nonneg_of_ne_top hc (EReal.coe_ne_top _),
        ← mul_assoc, ← EReal.coe_mul]
    rw [hsplit, add_assoc, add_comm (((c * ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) * d (n + 1))]
    exact (add_le_add (le_refl _) hstep).trans ih

/-- Fact 3, with the nonnegative series expressed as the supremum of its partial sums. -/
theorem weighted_objective_error_summable :
    (⨆ N : ℕ, P N) ≤
      (((alpha - 1) / (2 * hyp.s * (alpha - 3)) : ℝ) : EReal) * E 1 le_rfl := by
  have ha : 0 < alpha - 1 := by linarith
  have ha3 : 0 < alpha - 3 := by linarith
  have hs := hyp.s_pos
  have hc : 0 < c := by positivity
  have hinv : (alpha - 1) / (2 * hyp.s * (alpha - 3)) = c⁻¹ := by
    field_simp [ne_of_gt ha, ne_of_gt ha3, ne_of_gt hs]
  rw [hinv]
  by_cases hfinite : Θ (run.x 1) < ⊤
  · apply iSup_le
    intro N
    have hpartial := fact3_partial_sum_bound hyp run halpha xstar hxstar hfinite N
    have hdrop : (c : EReal) * P N ≤ E 1 le_rfl := by
      calc
        _ ≤ (c : EReal) * P N + E (N + 1) (by omega) :=
          le_add_of_nonneg_right (fact3_energy_nonneg hyp run halpha xstar hxstar _ _)
        _ ≤ _ := hpartial
    have hscaled := mul_le_mul_of_nonneg_left hdrop
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hc.le))
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one,
      one_mul] at hscaled
  · have htop : Θ (run.x 1) = ⊤ := top_le_iff.mp (not_lt.mp hfinite)
    rw [(fact3_energy_eq_top_iff hyp run halpha xstar hxstar 1 le_rfl).2 htop,
      EReal.coe_mul_top_of_pos (inv_pos.mpr hc)]
    exact le_top

end

end AttouchRate
