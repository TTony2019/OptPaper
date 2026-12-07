import Mathlib
import TheoremLib.Attouch_Bot_Csetnek_Closed_loop_damping_2023.items.thm_7

open ERealFunction

private lemma proximal_residual_mem_subdifferential (φ : ℝ → ℝ) (h : ℝ)
    (proxφ : ℝ → ℝ) (hh : 0 < h) (hconvex : ConvexOn ℝ Set.univ φ)
    (hprox : ∀ q, IsMinOn (fun p => φ p + |q - p| ^ 2 / (2 * h)) Set.univ (proxφ q))
    (q : ℝ) :
    h⁻¹ * (q - proxφ q) ∈ subdifferential (fun x => (φ x : EReal)) (proxφ q) := by
  rw [ERealFunction.mem_subdifferential_iff]
  intro y
  apply EReal.coe_le_coe_iff.mpr
  change (h⁻¹ * (q - proxφ q)) * (y - proxφ q) + φ (proxφ q) ≤ φ y
  let p := proxφ q
  have hbound (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      φ p + (y - p) * ((q - p) / h) ≤ φ y + t * (y - p) ^ 2 / (2 * h) := by
    have hmin : φ p + |q - p| ^ 2 / (2 * h) ≤
        φ (p + t * (y - p)) + |q - (p + t * (y - p))| ^ 2 / (2 * h) :=
      hprox q (Set.mem_univ _)
    have hconv := hconvex.2 (show p ∈ Set.univ by simp) (show y ∈ Set.univ by simp)
      (show 1 - t ≥ 0 by linarith) (show t ≥ 0 by linarith) (by linarith)
    have hφ : φ (p + t * (y - p)) ≤ (1 - t) * φ p + t * φ y := by
      calc
        φ (p + t * (y - p)) = φ ((1 - t) • p + t • y) := by
          congr 1
          ring
        _ ≤ (1 - t) • φ p + t • φ y := hconv
        _ = (1 - t) * φ p + t * φ y := by rfl
    rw [sq_abs, sq_abs] at hmin
    have hquad : (q - (p + t * (y - p))) ^ 2 / (2 * h) =
        (q - p) ^ 2 / (2 * h) +
          t * (-(y - p) * ((q - p) / h) + t * (y - p) ^ 2 / (2 * h)) := by
      field_simp [hh.ne']
      ring
    rw [hquad] at hmin
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ ht0
    nlinarith [hmin, hφ]
  have hseq (n : ℕ) :
      φ p + (y - p) * ((q - p) / h) ≤ φ y + ((1 : ℝ) / (n + 1)) * (y - p) ^ 2 / (2 * h) := by
    apply hbound
    · positivity
    · simpa [one_div] using (inv_le_one₀ (a := (n : ℝ) + 1) (by positivity)).2
        (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
  have htend : Filter.Tendsto
      (fun n : ℕ => φ y + ((1 : ℝ) / (n + 1)) * (y - p) ^ 2 / (2 * h))
      Filter.atTop (nhds (φ y)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1))
        Filter.atTop (nhds 0) := by
      simpa only [one_div, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
    convert (tendsto_const_nhds.add ((hinv.mul tendsto_const_nhds).div_const (2 * h))) using 1
    simp [p]
  have hlim : φ p + (y - p) * ((q - p) / h) ≤ φ y :=
    ge_of_tendsto' htend hseq
  dsimp [p] at hlim ⊢
  convert hlim using 1
  field_simp [hh.ne']
  ring

/-- The scalar subgradient condition for a convergent sequence of proximal iterates. -/
theorem coercive_semialgebraic_kl_remark (f φ : ℝ → ℝ) (x : ℕ → ℝ) (xInf : ℝ)
    (hC2 : ContDiff ℝ 2 f) (hcoercive : ∀ M : ℝ, ∃ R : ℝ, ∀ y, R ≤ |y| → M ≤ f y)
    (hgrad_lipschitz : ∃ L : NNReal, LipschitzWith L (deriv f))
    (hdamping : IsDampingPotential φ)
    (hlimit : Filter.Tendsto x Filter.atTop (nhds xInf))
    (hgenerated : ∃ h : ℝ, 0 < h ∧ ∃ proxφ : ℝ → ℝ,
      (∀ q, IsMinOn (fun p => φ p + |q - p| ^ 2 / (2 * h)) Set.univ (proxφ q)) ∧
      ∀ n, x (n + 2) = x (n + 1) + h * proxφ ((x (n + 1) - x n) / h - h * deriv f (x (n + 1)))) :
    ∃ u ∈ subdifferential (fun x => (φ x : EReal)) 0, deriv f xInf + u = 0 := by
  rcases hgenerated with ⟨h, hh, proxφ, hprox, hupdate⟩
  let q : ℕ → ℝ := fun n => (x (n + 1) - x n) / h - h * deriv f (x (n + 1))
  let p : ℕ → ℝ := fun n => proxφ (q n)
  let v : ℕ → ℝ := fun n => h⁻¹ * (q n - p n)
  have hsub (n : ℕ) : v n ∈ subdifferential (fun z => (φ z : EReal)) (p n) := by
    simpa [v, p] using proximal_residual_mem_subdifferential φ h proxφ hh hdamping.2.1 hprox (q n)
  have hx1 : Filter.Tendsto (fun n : ℕ => x (n + 1)) Filter.atTop (nhds xInf) := by
    simpa using hlimit.comp (Filter.tendsto_add_atTop_nat 1)
  have hx2 : Filter.Tendsto (fun n : ℕ => x (n + 2)) Filter.atTop (nhds xInf) := by
    simpa using hlimit.comp (Filter.tendsto_add_atTop_nat 2)
  have hdiff : Filter.Tendsto (fun n : ℕ => x (n + 2) - x (n + 1))
      Filter.atTop (nhds 0) := by
    simpa using hx2.sub hx1
  have hp_eq (n : ℕ) : p n = (x (n + 2) - x (n + 1)) / h := by
    dsimp [p, q]
    have hu := hupdate n
    apply (eq_div_iff hh.ne').2
    linarith
  have hp : Filter.Tendsto p Filter.atTop (nhds 0) := by
    have := hdiff.div_const h
    convert this using 1
    · ext n
      exact hp_eq n
    · simp
  have hderiv_cont : Continuous (deriv f) := hC2.continuous_deriv (by norm_num)
  have hderiv : Filter.Tendsto (fun n : ℕ => deriv f (x (n + 1)))
      Filter.atTop (nhds (deriv f xInf)) := by
    simpa using (hderiv_cont.tendsto xInf).comp hx1
  have hq : Filter.Tendsto q Filter.atTop (nhds (-h * deriv f xInf)) := by
    have hquot : Filter.Tendsto (fun n : ℕ => (x (n + 1) - x n) / h)
        Filter.atTop (nhds 0) := by
      have hdiff' : Filter.Tendsto (fun n : ℕ => x (n + 1) - x n)
          Filter.atTop (nhds 0) := by
        simpa using hx1.sub hlimit
      simpa only [zero_div] using hdiff'.div_const h
    simpa [q] using hquot.sub (tendsto_const_nhds.mul hderiv)
  have hv : Filter.Tendsto v Filter.atTop (nhds (-deriv f xInf)) := by
    have hraw := (hq.sub hp).const_mul h⁻¹
    convert hraw using 1
    all_goals simp
    all_goals field_simp [hh.ne']
  have hφp : Filter.Tendsto (fun n : ℕ => φ (p n)) Filter.atTop (nhds (φ 0)) := by
    exact hdamping.1.tendsto 0 |>.comp hp
  have hlimit_subgrad : -deriv f xInf ∈ subdifferential (fun z => (φ z : EReal)) 0 := by
    rw [ERealFunction.mem_subdifferential_iff]
    intro w
    apply EReal.coe_le_coe_iff.mpr
    simp only [sub_zero]
    change (-deriv f xInf) * w + φ 0 ≤ φ w
    have hineq (n : ℕ) : φ (p n) + v n * (w - p n) ≤ φ w := by
      have hs := hsub n
      rw [ERealFunction.mem_subdifferential_iff] at hs
      have := hs w
      have hinner : inner ℝ (w - p n) (v n) = v n * (w - p n) := by rfl
      rw [hinner] at this
      exact EReal.coe_le_coe_iff.mp (by simpa [add_comm] using this)
    have hleft : Filter.Tendsto (fun n : ℕ => φ (p n) + v n * (w - p n))
        Filter.atTop (nhds (φ 0 + (-deriv f xInf) * w)) := by
      simpa using hφp.add (hv.mul (tendsto_const_nhds.sub hp))
    simpa [add_comm] using le_of_tendsto' hleft hineq
  exact ⟨-deriv f xInf, hlimit_subgrad, by ring⟩
