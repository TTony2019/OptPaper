import Mathlib
import Foundation.SetValued.Basic
import Foundation.SetValued.Resolvent

open scoped Pointwise InnerProductSpace Topology
open Filter

-- The two squared norms control the rescaled increment and the resolvent
-- residual through the same descent inequality.
private theorem inertial_energy_step {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w u g : H) {a β t m δ : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ht : 0 ≤ t) (hm : 0 < m)
    (hs : 0 ≤ 1 - a * t)
    (hu : 2 * m + a ^ 2 * t + δ ≤ 2 * a)
    (hg : 2 * (β ^ 2 / m) + 2 * β ^ 2 * t + δ ≤ 2 * a * β)
    (hmono : ‖g‖ ^ 2 ≤ ⟪g, w + t • u⟫_ℝ) :
    ‖a • w + u - (β * t) • g‖ ^ 2 +
      ‖(1 - a * t) • (u - (β * t) • g)‖ ^ 2 +
      t * δ * (‖u‖ ^ 2 + ‖g‖ ^ 2) ≤ ‖a • w + u‖ ^ 2 + ‖u‖ ^ 2 := by
  let s := 1 - a * t
  let b := β * t
  have hb : 0 ≤ b := mul_nonneg hβ.le ht
  have hs0 : 0 ≤ s := hs
  have hs1 : s ≤ 1 := by dsimp [s]; linarith [mul_nonneg ha.le ht]
  have hss : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hrepr : a • w + u = a • (w + t • u) + s • u := by
    dsimp [s]
    module
  have hyoung : 4 * β * (‖u‖ * ‖g‖) ≤
      2 * m * ‖u‖ ^ 2 + 2 * (β ^ 2 / m) * ‖g‖ ^ 2 := by
    have h : 4 * β * (‖u‖ * ‖g‖) ≤
        (2 * m ^ 2 * ‖u‖ ^ 2 + 2 * β ^ 2 * ‖g‖ ^ 2) / m :=
      (le_div_iff₀ hm).mpr (by nlinarith [sq_nonneg (m * ‖u‖ - β * ‖g‖)])
    convert h using 1
    field_simp [hm.ne']
  have hcross : -(2 * b * s * (1 + s)) * ⟪g, u⟫_ℝ ≤
      2 * b * s * (1 + s) * (‖u‖ * ‖g‖) := by
    rw [neg_mul, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [real_inner_comm u g]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm u g)
  have hcross_coeff : 2 * b * s * (1 + s) ≤ 4 * b := by
    calc
      2 * b * s * (1 + s) ≤ (2 * b * 1) * (1 + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity))
          (add_le_add_right hs1 1) (by positivity) (by positivity)
      _ = _ := by ring
  have hcross' : -(2 * b * s * (1 + s)) * ⟪g, u⟫_ℝ ≤
      t * (2 * m * ‖u‖ ^ 2 + 2 * (β ^ 2 / m) * ‖g‖ ^ 2) := by
    calc
      _ ≤ 4 * b * (‖u‖ * ‖g‖) :=
        hcross.trans (mul_le_mul_of_nonneg_right hcross_coeff (by positivity))
      _ = t * (4 * β * (‖u‖ * ‖g‖)) := by dsimp [b]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyoung ht
  have hmain := mul_le_mul_of_nonneg_left hmono
    (show 0 ≤ 2 * a * b by positivity)
  have hquadratic := mul_le_mul_of_nonneg_right hss
    (show 0 ≤ b ^ 2 * ‖g‖ ^ 2 by positivity)
  have huc := mul_le_mul_of_nonneg_right hu (show 0 ≤ t * ‖u‖ ^ 2 by positivity)
  have hgc := mul_le_mul_of_nonneg_right hg (show 0 ≤ t * ‖g‖ ^ 2 by positivity)
  have hexpand : ‖a • w + u - b • g‖ ^ 2 + ‖s • (u - b • g)‖ ^ 2 =
      ‖a • w + u‖ ^ 2 + s ^ 2 * ‖u‖ ^ 2 -
      2 * a * b * ⟪g, w + t • u⟫_ℝ -
      (2 * b * s * (1 + s)) * ⟪g, u⟫_ℝ +
      (1 + s ^ 2) * b ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    have hi : ⟪a • w + u, g⟫_ℝ =
        a * ⟪g, w + t • u⟫_ℝ + s * ⟪g, u⟫_ℝ := by
      calc
        _ = ⟪g, a • w + u⟫_ℝ := real_inner_comm g (a • w + u)
        _ = _ := by
          rw [hrepr, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hi, real_inner_comm g u]
    ring
  change ‖a • w + u - b • g‖ ^ 2 + ‖s • (u - b • g)‖ ^ 2 + _ ≤ _
  rw [hexpand]
  dsimp [b, s] at *
  linarith only [hcross', hmain, hquadratic, huc, hgc]
private theorem inertial_orbit_energy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : SetValuedOperator H H) (x p : ℕ → H)
    (α β c r : ℝ) (hα : 3 ≤ α) (hβpos : 0 < β) (hβ : β < α * (α - 2))
    (hc : 0 < c) (hA : A.IsMonotone)
    (hiter : ∀ k : ℕ, 1 ≤ k →
      let ρ := β / (k : ℝ)^2
      let μ := c * (k : ℝ)^r
      let y := x k + (1 - α / k) • (x k - x (k - 1))
      (p k, μ⁻¹ • (y - p k)) ∈ A.graph ∧ x (k + 1) = (1 - ρ) • y + ρ • p k)
    (z : H) (hz : z ∈ A.zeros) :
    let a := α - 1
    let u := fun k : ℕ => ((k : ℝ) - α) • (x k - x (k - 1))
    let g := fun k : ℕ => x k + (k : ℝ)⁻¹ • u k - p k
    let E := fun k : ℕ => ‖a • (x k - z) + u k‖ ^ 2 + ‖u k‖ ^ 2
    ∃ δ > 0, ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K,
      E (k + 1) + (k : ℝ)⁻¹ * δ * (‖u k‖ ^ 2 + ‖g k‖ ^ 2) ≤ E k := by
  dsimp only
  let a := α - 1
  let u := fun k : ℕ => ((k : ℝ) - α) • (x k - x (k - 1))
  let g := fun k : ℕ => x k + (k : ℝ)⁻¹ • u k - p k
  have ha : 0 < a := by dsimp [a]; linarith
  have hβa : β < a ^ 2 := by dsimp [a]; nlinarith only [hβ]
  let m := (a + β / a) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hβdiv : β / a < a := (div_lt_iff₀ ha).mpr (by simpa [pow_two] using hβa)
  have hma : m < a := by dsimp [m]; linarith
  have hβm : β / a < m := by dsimp [m]; linarith
  have hmg : β ^ 2 / m < a * β := by
    apply (div_lt_iff₀ hm).mpr
    have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hβm) hβpos
    nlinarith only [h]
  let δ := min (a - m) (a * β - β ^ 2 / m)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hma) (sub_pos.mpr hmg)
  have hδu : δ ≤ a - m := min_le_left _ _
  have hδg : δ ≤ a * β - β ^ 2 / m := min_le_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (max a (max (a ^ 2 / δ) (2 * β ^ 2 / δ)))
  refine ⟨δ, hδ, N + 1, by omega, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNk : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
  have hka : a ≤ (k : ℝ) := le_trans (le_max_left _ _) (hN.le.trans hNk)
  have hku : a ^ 2 / δ ≤ (k : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hN.le.trans hNk))
  have hkg : 2 * β ^ 2 / δ ≤ (k : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hN.le.trans hNk))
  have hs : 0 ≤ 1 - a * (k : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact sub_nonneg.mpr ((div_le_iff₀ hkpos).mpr (by simpa using hka))
  have hu : a ^ 2 * (k : ℝ)⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hkpos).mpr (by simpa [mul_comm] using (div_le_iff₀ hδ).mp hku)
  have hg : 2 * β ^ 2 * (k : ℝ)⁻¹ ≤ δ := by
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hkpos).mpr (by simpa [mul_comm] using (div_le_iff₀ hδ).mp hkg)
  let y := x k + (k : ℝ)⁻¹ • u k
  have hy : x k + (1 - α / k) • (x k - x (k - 1)) = y := by
    dsimp [y, u]
    rw [smul_smul]
    congr 2
    field_simp
  have hμ : 0 < c * (k : ℝ) ^ r := by positivity
  have hgraph := (hiter k hk1).1
  rw [hy] at hgraph
  have hgdef : g k = y - p k := rfl
  have hmono := hA _ hgraph 0 hz
  rw [sub_zero, ← hgdef, real_inner_smul_left] at hmono
  have hinner : 0 ≤ ⟪g k, p k - z⟫_ℝ :=
    nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hμ)
  have hvec : x k - z + (k : ℝ)⁻¹ • u k = g k + (p k - z) := by
    dsimp [g]
    abel
  have hfirm : ‖g k‖ ^ 2 ≤ ⟪g k, x k - z + (k : ℝ)⁻¹ • u k⟫_ℝ := by
    rw [hvec, inner_add_right, real_inner_self_eq_norm_sq]
    linarith
  have hx := (hiter k hk1).2
  rw [hy] at hx
  have hx' : x (k + 1) = y - (β * (k : ℝ)⁻¹ * (k : ℝ)⁻¹) • g k := by
    rw [hx, hgdef]
    have heq : β / (k : ℝ) ^ 2 = β * (k : ℝ)⁻¹ * (k : ℝ)⁻¹ := by field_simp
    rw [heq]
    module
  have hu' : u (k + 1) = (1 - a * (k : ℝ)⁻¹) • (u k - (β * (k : ℝ)⁻¹) • g k) := by
    change ((↑(k + 1) : ℝ) - α) • (x (k + 1) - x (k + 1 - 1)) = _
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hx']
    dsimp only [y, a]
    match_scalars <;> field_simp [hkpos.ne'] <;> ring
  have hv' : a • (x (k + 1) - z) + u (k + 1) =
      a • (x k - z) + u k - (β * (k : ℝ)⁻¹) • g k := by
    rw [hx', hu']
    dsimp only [y]
    module
  change ‖a • (x (k + 1) - z) + u (k + 1)‖ ^ 2 + ‖u (k + 1)‖ ^ 2 +
    (k : ℝ)⁻¹ * δ * (‖u k‖ ^ 2 + ‖g k‖ ^ 2) ≤ ‖a • (x k - z) + u k‖ ^ 2 + ‖u k‖ ^ 2
  rw [hv', hu']
  exact inertial_energy_step (x k - z) (u k) (g k) ha hβpos (inv_nonneg.mpr hkpos.le) hm hs
    (by linarith only [hu, hδu]) (by linarith only [hg, hδg]) hfirm

open scoped BigOperators

private theorem inertial_energy_block (E D : ℕ → ℝ) {δ : ℝ} {K : ℕ}
    (hD : ∀ k, 0 ≤ D k) (hδ : 0 < δ)
    (hstep : ∀ k ≥ K, E (k + 1) + (k : ℝ)⁻¹ * δ * D k ≤ E k)
    {k : ℕ} (hk : K ≤ k) (hkp : 0 < k) :
    (∀ n, (∑ i ∈ Finset.range n, ((k + i : ℕ) : ℝ)⁻¹ * δ * D (k + i)) ≤
      E k - E (k + n)) ∧
    ∃ i < k, D (k + i) ≤ 2 * (E k - E (k + k)) / δ := by
  have hsum (n : ℕ) : (∑ i ∈ Finset.range n, ((k + i : ℕ) : ℝ)⁻¹ * δ * D (k + i)) ≤
      E k - E (k + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      linarith only [ih, hstep (k + n) (by omega)]
  refine ⟨hsum, ?_⟩
  by_contra! h
  have hkreal : 0 < (k : ℝ) := by exact_mod_cast hkp
  have hgap : 0 ≤ E k - E (k + k) :=
    le_trans (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (hD (k + i))) (hsum k)
  have heach (i : ℕ) (hi : i ∈ Finset.range k) :
      (E k - E (k + k)) / k < ((k + i : ℕ) : ℝ)⁻¹ * δ * D (k + i) := by
    have hil := Finset.mem_range.mp hi
    have hki : 0 < ((k + i : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + i by omega)
    have hkid : ((k + i : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show k + i ≤ 2 * k by omega)
    have hval := (div_lt_iff₀ hδ).mp (h i hil)
    rw [mul_assoc, mul_comm (((k + i : ℕ) : ℝ)⁻¹), ← div_eq_mul_inv]
    apply (lt_div_iff₀ hki).mpr
    have hgap' : 0 ≤ (E k - E (k + k)) / k := by positivity
    refine (mul_le_mul_of_nonneg_left hkid hgap').trans_lt ?_
    calc
      (E k - E (k + k)) / (k : ℝ) * (2 * (k : ℝ)) =
          2 * (E k - E (k + k)) := by field_simp [hkreal.ne']
      _ < _ := by simpa [mul_comm] using hval
  have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hkp⟩
  have hstrict := Finset.sum_lt_sum_of_nonempty hne (fun i hi => heach i hi)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
  have heq : (k : ℝ) * ((E k - E (k + k)) / k) = E k - E (k + k) := by
    field_simp [hkreal.ne']
  rw [heq] at hstrict
  exact (not_lt_of_ge (hsum k)) hstrict

private theorem inertial_energy_limit (E : ℕ → ℝ) (K : ℕ)
    (hE : ∀ k, 0 ≤ E k) (hstep : ∀ k ≥ K, E (k + 1) ≤ E k) :
    ∃ l, Tendsto E atTop (nhds l) := by
  have htail (i : ℕ) (hi : K ≤ i) (n : ℕ) : E (i + n) ≤ E i := by
    induction n with
    | zero => simp
    | succ n ih =>
      exact (hstep (i + n) (by omega)).trans ih
  refine ⟨_, Real.tendsto_atTop_csInf_of_antitoneOn_bddBelow_nat_Ici (k := K) ?_ ?_⟩
  · intro i hi j _ hij
    obtain ⟨n, rfl⟩ := Nat.le.dest hij
    exact htail i hi n
  · exact ⟨0, by rintro _ ⟨k, _, rfl⟩; exact hE k⟩

private theorem inertial_block_displacement {H : Type*} [PseudoMetricSpace H]
    (v : ℕ → H) (E D : ℕ → ℝ) {δ : ℝ} {K : ℕ}
    (hδ : 0 < δ) (hstep : ∀ k ≥ K, E (k + 1) + (k : ℝ)⁻¹ * δ * D k ≤ E k)
    (hmove : ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ k ≥ K,
      dist (v (k + 1)) (v k) ≤ (k : ℝ)⁻¹ * (ε + B * D k))
    {l : ℝ} (hlim : Tendsto E atTop (nhds l))
    {j : ℕ → ℕ} (hj : ∀ᶠ k in atTop, k ≤ j k ∧ j k ≤ k + k) :
    Tendsto (fun k => dist (v (j k)) (v k)) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let ε₂ := ε / 2
  have hε₂ : 0 < ε₂ := by dsimp [ε₂]; positivity
  obtain ⟨B, hB, hm⟩ := hmove ε₂ hε₂
  have hmstep (n : ℕ) (hn : K ≤ n) :
      dist (v (n + 1)) (v n) ≤ (n : ℝ)⁻¹ * ε₂ + B / δ * (E n - E (n + 1)) := by
    have hb := mul_le_mul_of_nonneg_left (hstep n hn) (div_nonneg hB hδ.le)
    have heq : (B / δ) * δ = B := div_mul_cancel₀ _ hδ.ne'
    calc
      _ ≤ (n : ℝ)⁻¹ * (ε₂ + B * D n) := hm n hn
      _ = (n : ℝ)⁻¹ * ε₂ + (B / δ) * ((n : ℝ)⁻¹ * δ * D n) := by
        calc
          _ = (n : ℝ)⁻¹ * ε₂ + (n : ℝ)⁻¹ * ((B / δ) * δ) * D n := by rw [heq]; ring
          _ = _ := by ring
      _ ≤ _ := by linarith only [hb]
  have hbound (k : ℕ) (hk : K ≤ k) (hkpos : 0 < (k : ℝ)) (n : ℕ) :
      dist (v (k + n)) (v k) ≤ (n : ℝ) * ((k : ℝ)⁻¹ * ε₂) +
        B / δ * (E k - E (k + n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hki : (k : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast (show k ≤ k + n by omega)
      have hti := mul_le_mul_of_nonneg_right (inv_anti₀ hkpos hki) hε₂.le
      have hh := (dist_triangle (v (k + n + 1)) (v (k + n)) (v k)).trans
        (add_le_add (hmstep (k + n) (by omega)) ih)
      push_cast
      rw [← Nat.add_assoc]
      linarith only [hh, hti]
  have hjtop : Tendsto j atTop atTop :=
    tendsto_atTop_mono' _ (hj.mono fun _ h => h.1) tendsto_id
  have hlim' : Tendsto (fun k => B / δ * (E k - E (j k))) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hlim.sub (hlim.comp hjtop))
  have hevent := hlim'.eventually_lt_const hε₂
  rw [← eventually_atTop]
  filter_upwards [hj, hevent, eventually_ge_atTop (max K 1)] with k hk hsmall hlarge
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hn : (↑(j k - k) : ℝ) ≤ k := by exact_mod_cast (show j k - k ≤ k by omega)
  have hb := hbound k (by omega) hkpos (j k - k)
  rw [Nat.add_sub_of_le hk.1] at hb
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hcast := mul_le_mul_of_nonneg_right hn (show 0 ≤ (k : ℝ)⁻¹ * ε₂ by positivity)
  have hx : (k : ℝ) * ((k : ℝ)⁻¹ * ε₂) = ε₂ := by
    rw [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
  rw [hx] at hcast
  dsimp [ε₂] at *
  linarith only [hb, hcast, hsmall]

/-- Weak convergence and the increment bound for the relaxed inertial resolvent iteration. -/
theorem relaxed_inertial_resolvent_convergence {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : SetValuedOperator H H) (x p : ℕ → H)
    (α β c r : ℝ) (hα : 3 ≤ α) (hβpos : 0 < β) (hβ : β < α * (α - 2)) (hr : 2 ≤ r) (hc : 0 < c)
    (hA : A.IsMaximalMonotone) (hzero : A.zeros.Nonempty)
    (hiter : ∀ k : ℕ, 1 ≤ k →
      let ρ := β / (k : ℝ)^2
      let μ := c * (k : ℝ)^r
      let y := x k + (1 - α / k) • (x k - x (k - 1))
      (p k, μ⁻¹ • (y - p k)) ∈ A.graph ∧ x (k + 1) = (1 - ρ) • y + ρ • p k) :
    ∃ z ∈ A.zeros, (∀ q : H →L[ℝ] ℝ, Filter.Tendsto (fun k => q (x k)) Filter.atTop (nhds (q z))) ∧
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => ‖x (k + 1) - x k‖) (fun k => 1 / (k : ℝ)) := by
  obtain ⟨z₀, hz₀⟩ := hzero
  let U := fun k : ℕ => ((k : ℝ) - α) • (x k - x (k - 1))
  let E := fun k : ℕ => ‖(α - 1) • (x k - z₀) + U k‖ ^ 2 + ‖U k‖ ^ 2
  let G := fun k : ℕ => x k + (k : ℝ)⁻¹ • U k - p k
  let D := fun k : ℕ => ‖U k‖ ^ 2 + ‖G k‖ ^ 2
  obtain ⟨δ, hδ, K, hK, henergy⟩ :=
    inertial_orbit_energy A x p α β c r hα hβpos hβ hc hA.1 hiter z₀ hz₀
  change ∀ k ≥ K, E (k + 1) + (k : ℝ)⁻¹ * δ * D k ≤ E k at henergy
  have hstep (k : ℕ) (hk : K ≤ k) : E (k + 1) ≤ E k :=
    le_trans (le_add_of_nonneg_right (by positivity)) (henergy k hk)
  have hEbound (n : ℕ) : E (K + n) ≤ E K := by
    induction n with
    | zero => simp
    | succ n ih => exact (hstep (K + n) (by omega)).trans ih
  have hU (k : ℕ) (hk : K ≤ k) : ‖U k‖ ≤ E K + 1 := by
    have he : E k ≤ E K := by
      simpa only [Nat.add_sub_of_le hk] using hEbound (k - K)
    have hsq : ‖U k‖ ^ 2 ≤ E k := le_add_of_nonneg_left (sq_nonneg _)
    nlinarith only [hsq, he, sq_nonneg (‖U k‖ - 1)]
  have hrate : Asymptotics.IsBigO atTop (fun k : ℕ => ‖x (k + 1) - x k‖)
      (fun k => 1 / (k : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * α)
    refine Asymptotics.isBigO_iff.mpr ⟨2 * (E K + 1), ?_⟩
    filter_upwards [eventually_ge_atTop (max (K + 1) (N + 1))] with k hk
    have hk1 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast (show N ≤ k by omega)
    have hαk : (k : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) - α := by
      push_cast
      linarith
    have hnorm := hU (k + 1) (by omega)
    dsimp only [U] at hnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hαk),
      Nat.add_sub_cancel] at hnorm
    have hle := (mul_le_mul_of_nonneg_right hαk (norm_nonneg _)).trans hnorm
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [mul_one_div]
    apply (le_div_iff₀ hk1).mpr
    nlinarith only [hle]
  suffices hweak : ∃ z ∈ A.zeros, ∀ q : H →L[ℝ] ℝ,
      Tendsto (fun k => q (x k)) atTop (nhds (q z)) by
    obtain ⟨z, hz, hq⟩ := hweak
    exact ⟨z, hz, hq, hrate⟩
  have hD (k : ℕ) : 0 ≤ D k := by dsimp [D]; positivity
  obtain ⟨l, hl⟩ := inertial_energy_limit E K (by intro k; dsimp [E]; positivity) hstep
  -- A block from k to 2k has harmonic weight bounded below, so the
  -- vanishing energy drop gives a point with both quantities small.
  have hselect (k : ℕ) : ∃ j : ℕ, 1 ≤ j ∧ (K ≤ k →
      k ≤ j ∧ j ≤ k + k ∧ D j ≤ 2 * (E k - E (k + k)) / δ) := by
    by_cases hk : K ≤ k
    · obtain ⟨i, hi, hsmall⟩ :=
        (inertial_energy_block E D hD hδ henergy hk (by omega)).2
      exact ⟨k + i, by omega, fun _ => ⟨by omega, by omega, hsmall⟩⟩
    · exact ⟨1, le_rfl, fun h => (hk h).elim⟩
  choose j hj using hselect
  have hj_event : ∀ᶠ k in atTop, k ≤ j k ∧ j k ≤ k + k ∧
      D (j k) ≤ 2 * (E k - E (k + k)) / δ :=
    (eventually_ge_atTop K).mono fun k hk => (hj k).2 hk
  have hj_top : Tendsto j atTop atTop :=
    tendsto_atTop_mono' _ (hj_event.mono fun _ h => h.1) tendsto_id
  have hdouble : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ k + k by omega) tendsto_id
  have hgap : Tendsto (fun k => 2 * (E k - E (k + k)) / δ) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (hl.sub (hl.comp hdouble)) |>.div_const δ
  have hsmall : Tendsto (fun k => D (j k)) atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun k => hD (j k))
      (hj_event.mono fun _ h => h.2.2) hgap
  have hsmall_norm (f : ℕ → H) (hf : ∀ k, ‖f k‖ ^ 2 ≤ D (j k)) :
      Tendsto (fun k => ‖f k‖) atTop (nhds 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun k => Real.le_sqrt_of_sq_le (hf k))
    simpa using hsmall.sqrt
  have hUj := hsmall_norm (fun k => U (j k)) (fun k => le_add_of_nonneg_right (sq_nonneg _))
  have hGj := hsmall_norm (fun k => G (j k)) (fun k => le_add_of_nonneg_left (sq_nonneg _))
  have hk_inv (k : ℕ) (hk : 1 ≤ k) : (k : ℝ)⁻¹ ≤ 1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)
  have hy (k : ℕ) (hk : 1 ≤ k) :
      x k + (1 - α / k) • (x k - x (k - 1)) = x k + (k : ℝ)⁻¹ • U k := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    dsimp [U]
    rw [smul_smul]
    congr 2
    field_simp
  have hmove : ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ k ≥ K,
      dist (x (k + 1)) (x k) ≤ (k : ℝ)⁻¹ * (ε + B * D k) := by
    intro ε hε
    let C := max 1 β
    refine ⟨C ^ 2 / ε, by positivity, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := by omega
    let t := (k : ℝ)⁻¹
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ 1 := hk_inv k hk1
    have hiter' := (hiter k hk1).2
    rw [hy k hk1] at hiter'
    have hvel : x (k + 1) - x k = t • U k - (β * t * t) • G k := by
      rw [hiter']
      have heq : β / (k : ℝ) ^ 2 = β * t * t := by dsimp [t]; field_simp
      rw [heq]
      dsimp [G, t]
      module
    rw [dist_eq_norm, hvel]
    have hC1 : 1 ≤ C := le_max_left _ _
    have hCβ : β ≤ C := le_max_right _ _
    have hYoung (s : ℝ) : C * s ≤ ε / 2 + (C ^ 2 / ε) * s ^ 2 := by
      have h : C * s ≤ (ε ^ 2 / 2 + C ^ 2 * s ^ 2) / ε :=
        (le_div_iff₀ hε).mpr (by nlinarith only [sq_nonneg (ε - C * s), sq_nonneg (C * s)])
      convert h using 1
      field_simp [hε.ne']
    have hβt : β * t ≤ C := (mul_le_of_le_one_right hβpos.le ht1).trans hCβ
    calc
      _ ≤ ‖t • U k‖ + ‖(β * t * t) • G k‖ := norm_sub_le _ _
      _ = t * (‖U k‖ + (β * t) * ‖G k‖) := by
        rw [norm_smul t (U k), norm_smul (β * t * t) (G k), Real.norm_of_nonneg ht,
          Real.norm_of_nonneg (show 0 ≤ β * t * t by positivity)]
        ring
      _ ≤ t * (ε + (C ^ 2 / ε) * D k) := by
        apply mul_le_mul_of_nonneg_left _ ht
        have hu := mul_le_mul_of_nonneg_right hC1 (norm_nonneg (U k))
        have hg := mul_le_mul_of_nonneg_right hβt (norm_nonneg (G k))
        dsimp [D]
        linarith only [hu, hg, hYoung ‖U k‖, hYoung ‖G k‖]
  have hxmove := inertial_block_displacement x E D hδ henergy hmove hl
    (hj_event.mono fun _ h => ⟨h.1, h.2.1⟩)
  have hclose (f g : ℕ → H) (hfg : Tendsto (fun k => dist (f k) (g k)) atTop (nhds 0))
      (q : H →L[ℝ] ℝ) : Tendsto (fun k => dist (q (f k)) (q (g k))) atTop (nhds 0) := by
    refine squeeze_zero (g := fun k => ‖q‖ * dist (f k) (g k))
      (fun _ => dist_nonneg) (fun k => ?_) ?_
    · change dist (q (f k)) (q (g k)) ≤ ‖q‖ * dist (f k) (g k)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact q.le_opNorm _
    · simpa using (tendsto_const_nhds (x := ‖q‖)).mul hfg
  let V := fun k : ℕ => (c * ((j k : ℕ) : ℝ) ^ r)⁻¹ • G (j k)
  have hgraph (k : ℕ) : V k ∈ A (p (j k)) := by
    have hk := (hj k).1
    have hm := (hiter (j k) hk).1
    rw [hy (j k) hk] at hm
    exact hm
  have hV : Tendsto V atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k => c⁻¹ * ‖G (j k)‖) (fun k => ?_) ?_
    · have hpow : 1 ≤ ((j k : ℕ) : ℝ) ^ r := by
        have hbase : 1 ≤ ((j k : ℕ) : ℝ) := by exact_mod_cast (hj k).1
        simpa using Real.rpow_le_rpow_of_exponent_le hbase (show (0 : ℝ) ≤ r by linarith)
      have hμ : c ≤ c * ((j k : ℕ) : ℝ) ^ r := by
        simpa using mul_le_mul_of_nonneg_left hpow hc.le
      dsimp [V]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hμ) (norm_nonneg _)
    · simpa using (tendsto_const_nhds (x := c⁻¹)).mul hGj
  have hpx : Tendsto (fun k => dist (x (j k)) (p (j k))) atTop (nhds 0) := by
    have hmajor : Tendsto (fun k => ‖G (j k)‖ + ‖U (j k)‖) atTop (nhds 0) := by
      simpa using hGj.add hUj
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hmajor
    have heq : x (j k) - p (j k) = G (j k) - ((j k : ℕ) : ℝ)⁻¹ • U (j k) := by
      dsimp [G]
      abel
    rw [dist_eq_norm, heq]
    refine (norm_sub_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hk_inv _ (hj k).1)
  have hdist (z : H) (hz : z ∈ A.zeros) :
      ∃ l : ℝ, Tendsto (fun k => ‖x (j k) - z‖) atTop (nhds l) := by
    let a := α - 1
    have ha : 0 < a := by dsimp [a]; linarith
    let F := fun k : ℕ => ‖a • (x k - z) + U k‖ ^ 2 + ‖U k‖ ^ 2
    obtain ⟨ε, hε, J, _, hs⟩ :=
      inertial_orbit_energy A x p α β c r hα hβpos hβ hc hA.1 hiter z hz
    have hs' (k : ℕ) (hk : J ≤ k) : F (k + 1) ≤ F k :=
      (le_add_of_nonneg_right (by positivity)).trans (hs k hk)
    obtain ⟨l', hl'⟩ := inertial_energy_limit F J (by intro k; dsimp [F]; positivity) hs'
    have hsq : Tendsto (fun k => ‖a • (x (j k) - z) + U (j k)‖ ^ 2)
        atTop (nhds l') := by
      have h := (hl'.comp hj_top).sub (hUj.pow 2)
      simpa [F, Function.comp_def] using h
    have hN : Tendsto (fun k => ‖a • (x (j k) - z) + U (j k)‖) atTop (nhds (√l')) := by
      simpa using hsq.sqrt
    have hNo : Tendsto (fun k => ‖a • (x (j k) - z)‖) atTop (nhds (√l')) := by
      apply hN.congr_dist
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hUj
      rw [Real.dist_eq]
      simpa only [add_sub_cancel_left] using
        abs_norm_sub_norm_le (a • (x (j k) - z) + U (j k)) (a • (x (j k) - z))
    refine ⟨(√l') / a, ?_⟩
    simpa [norm_smul, Real.norm_of_nonneg ha.le, ha.ne'] using hNo.div_const a
  have hcluster (z : H)
      (hz : IsSequentialClusterPt (fun k => toWeakSpace ℝ H (x (j k))) (toWeakSpace ℝ H z)) :
      z ∈ A.zeros := by
    obtain ⟨φ, hφ, hφlim⟩ := hz
    have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hweakp : Tendsto (fun k => toWeakSpace ℝ H (p (j (φ k)))) atTop
        (nhds (toWeakSpace ℝ H z)) := by
      apply (weakConvergence_iff_forall_tendsto_inner_right _ _).mpr
      intro y
      let q := innerSL ℝ y
      have h := (weakConvergence_iff_forall_tendsto_inner_right _ _).mp hφlim y
      have hq : Tendsto (fun k => q (x (j (φ k)))) atTop (nhds (q z)) := by
        simpa only [q, innerSL_apply_apply, real_inner_comm y] using h
      have hp := hq.congr_dist ((hclose _ _ hpx q).comp hφtop)
      simpa only [q, innerSL_apply_apply, real_inner_comm y, Function.comp_def] using hp
    exact maximal_monotone_graph_weak_strong_closed A hA
      (fun k => p (j (φ k))) (V ∘ φ) z 0 hweakp (hV.comp hφtop)
      (fun k => hgraph (φ k))
  obtain ⟨z, hz, hxj⟩ := opial_lemma (C := A.zeros) ⟨z₀, hz₀⟩ (x ∘ j) hdist hcluster
  -- The displacement estimate transfers weak convergence to the full orbit.
  refine ⟨z, hz, fun q => ?_⟩
  let y := (InnerProductSpace.toDual ℝ H).symm q
  have h := (weakConvergence_iff_forall_tendsto_inner_right _ _).mp hxj y
  have hqy (u : H) : ⟪u, y⟫_ℝ = q u := by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hq : Tendsto (fun k => q (x (j k))) atTop (nhds (q z)) := by
    simpa only [hqy, Function.comp_def] using h
  exact hq.congr_dist (hclose _ _ hxmove q)
