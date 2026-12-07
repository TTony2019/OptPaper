import Mathlib
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.def_1
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.algo_3
import TheoremLib.Attouch_Adly_First_order_inertial_algorithms_involving_dry_friction_damping_2021.items.thm_1

open ERealFunction

private theorem nf_quadratic_nonneg {A B u v : ℝ} (hA : 0 ≤ A) (hBA : B ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (A / 2) * u ^ 2 - B * u * v + (A / 2) * v ^ 2 := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsquare : 0 ≤ (A / 2) * (u - v) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hcross : B * u * v ≤ A * u * v := by gcongr
  nlinarith

private theorem nf_raw_to_energy {A B h r u v F : ℝ} (hA : 0 ≤ A) (hBA : B ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hraw : (2 * A) * v ^ 2 - 2 * B * u * v + 2 * h * r * v + 2 * F ≤ 0) :
    A * v ^ 2 / 2 - A * u ^ 2 / 2 + h * r * v + F ≤ 0 := by
  have hquad : 0 ≤ A * u ^ 2 - 2 * B * u * v + A * v ^ 2 := by
    nlinarith [nf_quadratic_nonneg hA hBA hu hv]
  nlinarith only [hraw, hquad]

private theorem nf_tendsto_of_summable_successive_norm {H : Type*}
    [NormedAddCommGroup H] [CompleteSpace H] (x : ℕ → H)
    (hs : Summable (fun k => ‖x (k + 1) - x k‖)) :
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) := by
  have hdist : Summable (fun k => dist (x k) (x k.succ)) := by
    simpa [dist_eq_norm, Nat.succ_eq_add_one, norm_sub_rev] using hs
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

private theorem nf_convexSubdifferential_closed_strong {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {phi : H → ℝ}
    (hcont : Continuous phi) {xn un : ℕ → H} {x u : H}
    (hxn : Filter.Tendsto xn Filter.atTop (nhds x))
    (hun : Filter.Tendsto un Filter.atTop (nhds u))
    (hmem : ∀ n, un n ∈ subdifferential (fun x => (phi x : EReal)) (xn n)) :
    u ∈ subdifferential (fun x => (phi x : EReal)) x := by
  rw [subdifferential]
  intro y
  have hxn' : Filter.Tendsto (fun n => y - xn n) Filter.atTop (nhds (y - x)) :=
    (continuous_const.sub continuous_id : Continuous fun z : H => y - z).tendsto x |>.comp hxn
  have hinter : Filter.Tendsto (fun n => inner ℝ (un n) (y - xn n)) Filter.atTop
      (nhds (inner ℝ u (y - x))) :=
    continuous_inner.tendsto (u, y - x) |>.comp (hun.prodMk_nhds hxn')
  have hright : Filter.Tendsto (fun n => phi (xn n) + inner ℝ (un n) (y - xn n))
      Filter.atTop (nhds (phi x + inner ℝ u (y - x))) :=
    (hcont.tendsto x |>.comp hxn).add hinter
  have hreal : phi x + inner ℝ u (y - x) ≤ phi y :=
    le_of_tendsto_of_tendsto hright
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => phi y) Filter.atTop (nhds (phi y)))
      (Filter.Eventually.of_forall fun n => by
        have hmem' : (phi y : EReal) ≥ (phi (xn n) : EReal) +
            (inner ℝ (un n) (y - xn n) : EReal) := by
          have hn := hmem n y
          change (inner ℝ (y - xn n) (un n) : EReal) + (phi (xn n) : EReal) ≤ (phi y : EReal) at hn
          rw [real_inner_comm, add_comm] at hn
          exact hn
        exact_mod_cast hmem')
  change (inner ℝ (y - x) u : EReal) + (phi x : EReal) ≤ (phi y : EReal)
  simpa [real_inner_comm, add_comm, ← EReal.coe_add] using hreal

/-- Finite length and equilibrium conclusion for the extrapolated-gradient IPGDF scheme. -/
theorem ipgdf_nf_finite_length {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x y : ℕ → H) (phi f : H → ℝ) (grad : H → H) (r h gamma L : ℝ)
    (hgrad : ∀ z, HasGradientAt f (grad z) z) (hr : 0 < r) (hphi0 : phi 0 = 0)
    (_hphi_convex : ConvexOn ℝ Set.univ phi)
    (hphi_df : ∀ v : H, r * ‖v‖ ≤ phi v) (hphi_cont : Continuous phi)
    (hpos : 0 < h) (hgamma : 0 < gamma) (hL : 0 < L)
    (hLip : LipschitzWith ⟨L, hL.le⟩ grad) (hstep : h < 2 * gamma / (3 * L))
    (hlower : ∃ c, ∀ z, c ≤ f z)
    (hy : ∀ k, y k = x (k + 1) + (1 / (1 + h * gamma)) • (x (k + 1) - x k))
    (hscheme : ∀ k : ℕ,
      -(h⁻¹ ^ 2) • (x (k + 2) - 2 • x (k + 1) + x k)
        - (gamma / h) • (x (k + 2) - x (k + 1)) - grad (y k)
          ∈ subdifferential (fun x => (phi x : EReal)) (h⁻¹ • (x (k + 2) - x (k + 1))))
    (E1 : ℝ) (hE1 : E1 = (1 / (2 * h ^ 2)) * (1 + h * gamma - L * h ^ 2 / 2) *
      ‖x 1 - x 0‖ ^ 2 + f (x 1) - sInf (Set.range f)) :
    Summable (fun k => ‖x (k + 1) - x k‖) ∧
    ∃ xInf, Filter.Tendsto x Filter.atTop (nhds xInf) ∧
      (∑' k, ‖x (k + 2) - x (k + 1)‖) ≤ r⁻¹ * E1 ∧
      -grad xInf ∈ subdifferential (fun x => (phi x : EReal)) 0 := by
  let d : ℕ → H := fun k => x (k + 1) - x k
  let X : ℕ → H := fun k => h⁻¹ • d k
  let a : ℕ → H := fun k => d (k + 1) - d k
  let A : ℝ := 1 + h * gamma - L * h ^ 2 / 2
  let B : ℝ := 1 + L * h ^ 2 / (1 + h * gamma)
  let E : ℕ → ℝ := fun k => (1 / 2 : ℝ) * A * ‖X k‖ ^ 2 + f (x (k + 1)) - sInf (Set.range f)
  have hh0 : h ≠ 0 := ne_of_gt hpos
  have hden : 0 < 1 + h * gamma := by positivity
  have hbounded : BddBelow (Set.range f) := by
    rcases hlower with ⟨c, hc⟩
    exact ⟨c, by rintro _ ⟨z, rfl⟩; exact hc z⟩
  have hinf (z : H) : sInf (Set.range f) ≤ f z := csInf_le hbounded ⟨z, rfl⟩
  have hdiff : Differentiable ℝ f := fun z => (hgrad z).differentiableAt
  have hfderiv : ∀ z, HasFDerivAt f (innerSL ℝ (grad z)) z := fun z => (hgrad z).hasFDerivAt
  have hcoef : 0 ≤ B ∧ B ≤ A := by
    have hmul : 3 * h * L < 2 * gamma := by
      field_simp [hL.ne'] at hstep
      nlinarith [hstep]
    have hmul' : (3 * h * L) * (h * gamma) < (2 * gamma) * (h * gamma) :=
      mul_lt_mul_of_pos_right hmul (mul_pos hpos hgamma)
    constructor
    · dsimp [B]; positivity
    · dsimp [A, B]
      field_simp [hden.ne']
      ring_nf at hmul hmul' ⊢
      nlinarith [hmul, hmul']
  have hdX (k : ℕ) : d k = h • X k := by
    dsimp [d, X]
    rw [smul_smul]
    field_simp [hh0]
    simp
  have ha (k : ℕ) : a k = x (k + 2) - 2 • x (k + 1) + x k := by
    dsimp [a, d]
    abel
  have hE_nonneg (k : ℕ) : 0 ≤ E k := by
    dsimp [E]
    have hA : 0 ≤ A := le_trans hcoef.1 hcoef.2
    have hkin : 0 ≤ (1 / 2 : ℝ) * A * ‖X k‖ ^ 2 := by positivity
    linarith [hinf (x (k + 1))]
  have hE0 : E 0 = E1 := by
    dsimp [E, A, X, d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    calc
      (1 / 2 : ℝ) * (1 + h * gamma - L * h ^ 2 / 2) * (h⁻¹ * ‖x 1 - x 0‖) ^ 2 +
          f (x 1) - sInf (Set.range f) =
          (1 / (2 * h ^ 2)) * (1 + h * gamma - L * h ^ 2 / 2) * ‖x 1 - x 0‖ ^ 2 +
            f (x 1) - sInf (Set.range f) := by field_simp [hh0]
      _ = E1 := hE1.symm
  have henergy (k : ℕ) : E (k + 1) - E k + r * ‖d (k + 1)‖ ≤ 0 := by
    have hm := hscheme k
    have hq : phi (X (k + 1)) ≤
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) := by
      rw [subdifferential] at hm
      have hmi := hm 0
      change (inner ℝ (0 - h⁻¹ • (x (k + 2) - x (k + 1)))
        (-(h⁻¹ ^ 2) • (x (k + 2) - 2 • x (k + 1) + x k) - (gamma / h) • (x (k + 2) - x (k + 1)) - grad (y k)) : EReal) +
        (phi (h⁻¹ • (x (k + 2) - x (k + 1))) : EReal) ≤ (phi 0 : EReal) at hmi
      rw [real_inner_comm, add_comm] at hmi
      norm_cast at hmi
      simpa [X, d, ha, hphi0, Nat.add_assoc] using hmi
    have hfric : r * ‖d (k + 1)‖ ≤ h *
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans (hphi_df _) hq) hpos.le
      have hnorm : ‖d (k + 1)‖ = h * ‖X (k + 1)‖ := by
        rw [hdX, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith
    have hnorm (j : ℕ) : ‖d j‖ = h * ‖X j‖ := by
      rw [hdX, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hdesc := descent_lemma f grad L hL.le hLip hdiff hfderiv (x (k + 1)) (x (k + 2))
    have hdesc' : f (x (k + 2)) - f (x (k + 1)) ≤
        inner ℝ (grad (y k)) (d (k + 1)) + L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ +
          L / 2 * ‖d (k + 1)‖ ^ 2 := by
      have hinner : inner ℝ (grad (x (k + 1)) - grad (y k)) (d (k + 1)) ≤
          L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ := by
        calc
          inner ℝ (grad (x (k + 1)) - grad (y k)) (d (k + 1)) ≤
              ‖grad (x (k + 1)) - grad (y k)‖ * ‖d (k + 1)‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖x (k + 1) - y k‖) * ‖d (k + 1)‖ := by gcongr; exact hLip.norm_sub_le _ _
          _ = L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ := by
            rw [show x (k + 1) - y k = (-(1 / (1 + h * gamma))) • d k by
              rw [hy]
              dsimp [d]
              module]
            rw [norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by positivity : 0 < 1 / (1 + h * gamma))]
            field_simp [hden.ne']
      have hbase : f (x (k + 2)) - f (x (k + 1)) ≤
          inner ℝ (grad (x (k + 1))) (d (k + 1)) + L / 2 * ‖d (k + 1)‖ ^ 2 := by
        dsimp [d]
        norm_num [Nat.add_assoc] at hdesc ⊢
        linarith
      rw [show grad (x (k + 1)) = grad (y k) + (grad (x (k + 1)) - grad (y k)) by abel] at hbase
      rw [inner_add_left] at hbase
      linarith
    have hscalar : h * inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) =
        -inner ℝ (X (k + 1) - X k) (X (k + 1)) - gamma * h * ‖X (k + 1)‖ ^ 2 -
          inner ℝ (grad (y k)) (d (k + 1)) := by
      have hXX : X (k + 1) - X k = h⁻¹ • a k := by
        dsimp [X, a]
        rw [smul_sub]
        module
      rw [hXX, hdX (k + 1)]
      simp only [inner_sub_left, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, real_inner_self_eq_norm_sq]
      field_simp [hh0]
    have hinert : inner ℝ (X (k + 1) - X k) (X (k + 1)) =
        (1 / 2 : ℝ) * ‖X (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖X k‖ ^ 2 +
          (1 / 2 : ℝ) * ‖X (k + 1) - X k‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (X k) (X (k + 1))]
      ring
    have hcross : L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ =
        (L * h ^ 2 / (1 + h * gamma)) * ‖X k‖ * ‖X (k + 1)‖ := by
      rw [hnorm k, hnorm (k + 1)]
      ring
    have hdamp : L / 2 * ‖d (k + 1)‖ ^ 2 = L * h ^ 2 / 2 * ‖X (k + 1)‖ ^ 2 := by
      rw [hnorm (k + 1)]
      ring
    have hraw2 : (2 + 2 * h * gamma - L * h ^ 2) * ‖X (k + 1)‖ ^ 2 -
        2 * B * ‖X k‖ * ‖X (k + 1)‖ + 2 * h * r * ‖X (k + 1)‖ +
          2 * (f (x (k + 2)) - f (x (k + 1))) ≤ 0 := by
      rw [hnorm (k + 1)] at hfric
      have hdelta : (‖X (k + 1)‖ - ‖X k‖) ^ 2 ≤ ‖X (k + 1) - X k‖ ^ 2 := by
        have ht := abs_norm_sub_norm_le (X (k + 1)) (X k)
        calc
          (‖X (k + 1)‖ - ‖X k‖) ^ 2 = |‖X (k + 1)‖ - ‖X k‖| ^ 2 := (sq_abs _).symm
          _ ≤ ‖X (k + 1) - X k‖ ^ 2 :=
            (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr ht
      have hcombined : h * r * ‖X (k + 1)‖ +
          (f (x (k + 2)) - f (x (k + 1))) ≤
          -inner ℝ (X (k + 1) - X k) (X (k + 1)) - gamma * h * ‖X (k + 1)‖ ^ 2 -
            inner ℝ (grad (y k)) (d (k + 1)) +
            (inner ℝ (grad (y k)) (d (k + 1)) +
              L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ + L / 2 * ‖d (k + 1)‖ ^ 2) := by
        linarith only [hfric, hscalar, hdesc']
      rw [hinert, hcross, hdamp] at hcombined
      dsimp [B]
      nlinarith only [hcombined, hdelta]
    have hscalar_energy := nf_raw_to_energy
      (A := A) (B := B) (h := h) (r := r) (u := ‖X k‖) (v := ‖X (k + 1)‖)
      (F := f (x (k + 2)) - f (x (k + 1)))
      (le_trans hcoef.1 hcoef.2) hcoef.2 (norm_nonneg _) (norm_nonneg _) (by
        convert hraw2 using 1
        dsimp [A]
        ring)
    rw [hnorm (k + 1)]
    dsimp [E, A] at hscalar_energy ⊢
    linarith only [hscalar_energy]
  /-
    have hm := hscheme k
    have hq : phi (X (k + 1)) ≤
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) := by
      rw [subdifferential] at hm
      have hmi := hm 0
      change (inner ℝ (0 - h⁻¹ • (x (k + 2) - x (k + 1)))
        (-(h⁻¹ ^ 2) • (x (k + 2) - 2 • x (k + 1) + x k) - (gamma / h) • (x (k + 2) - x (k + 1)) - grad (y k)) : EReal) +
        (phi (h⁻¹ • (x (k + 2) - x (k + 1))) : EReal) ≤ (phi 0 : EReal) at hmi
      rw [real_inner_comm, add_comm] at hmi
      norm_cast at hmi
      simpa [X, d, ha, hphi0, Nat.add_assoc] using hmi
    have hfric : r * ‖d (k + 1)‖ ≤ h *
        inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans (hphi_df _) hq) hpos.le
      have hnorm : ‖d (k + 1)‖ = h * ‖X (k + 1)‖ := by
        rw [hdX, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      nlinarith
    have hnorm (j : ℕ) : ‖d j‖ = h * ‖X j‖ := by
      rw [hdX, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hdesc := descent_lemma f grad L hL.le hLip hdiff hfderiv (x (k + 1)) (x (k + 2))
    have hdesc' : f (x (k + 2)) - f (x (k + 1)) ≤
        inner ℝ (grad (y k)) (d (k + 1)) + L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ +
          L / 2 * ‖d (k + 1)‖ ^ 2 := by
      have hinner : inner ℝ (grad (x (k + 1)) - grad (y k)) (d (k + 1)) ≤
          L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ := by
        calc
          inner ℝ (grad (x (k + 1)) - grad (y k)) (d (k + 1)) ≤
              ‖grad (x (k + 1)) - grad (y k)‖ * ‖d (k + 1)‖ := real_inner_le_norm _ _
          _ ≤ (L * ‖x (k + 1) - y k‖) * ‖d (k + 1)‖ := by gcongr; exact hLip.norm_sub_le _ _
          _ = L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ := by
            rw [show x (k + 1) - y k = (-(1 / (1 + h * gamma))) • d k by
              rw [hy]
              dsimp [d]
              module]
            rw [norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (by positivity : 0 < 1 / (1 + h * gamma))]
            field_simp [hden.ne']
      have hbase : f (x (k + 2)) - f (x (k + 1)) ≤
          inner ℝ (grad (x (k + 1))) (d (k + 1)) + L / 2 * ‖d (k + 1)‖ ^ 2 := by
        dsimp [d]
        norm_num [Nat.add_assoc] at hdesc ⊢
        linarith
      rw [show grad (x (k + 1)) = grad (y k) + (grad (x (k + 1)) - grad (y k)) by abel] at hbase
      rw [inner_add_left] at hbase
      linarith
    have hscalar : h * inner ℝ (-(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)) (X (k + 1)) =
        -inner ℝ (X (k + 1) - X k) (X (k + 1)) - gamma * h * ‖X (k + 1)‖ ^ 2 -
          inner ℝ (grad (y k)) (d (k + 1)) := by
      have hXX : X (k + 1) - X k = h⁻¹ • a k := by
        dsimp [X, a]
        rw [smul_sub]
        module
      rw [hXX, hdX (k + 1)]
      simp only [inner_sub_left, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, real_inner_self_eq_norm_sq]
      field_simp [hh0]
    have hinert : inner ℝ (X (k + 1) - X k) (X (k + 1)) =
        (1 / 2 : ℝ) * ‖X (k + 1)‖ ^ 2 - (1 / 2 : ℝ) * ‖X k‖ ^ 2 +
          (1 / 2 : ℝ) * ‖X (k + 1) - X k‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (X k) (X (k + 1))]
      ring
    have hraw : A * ‖X (k + 1)‖ ^ 2 - B * ‖X k‖ * ‖X (k + 1)‖ +
        h * r * ‖X (k + 1)‖ + f (x (k + 2)) - f (x (k + 1)) ≤ 0 := by
      have hcross : L / (1 + h * gamma) * ‖d k‖ * ‖d (k + 1)‖ =
          (L * h ^ 2 / (1 + h * gamma)) * ‖X k‖ * ‖X (k + 1)‖ := by
        rw [hnorm k, hnorm (k + 1)]
        ring
      have hdamp : L / 2 * ‖d (k + 1)‖ ^ 2 = L * h ^ 2 / 2 * ‖X (k + 1)‖ ^ 2 := by
        rw [hnorm (k + 1)]
        ring
      have hrem : 0 ≤ gamma * h - L * h ^ 2 / 2 := by
        dsimp [A, B] at hcoef
        have : 0 ≤ (1 + h * gamma) * (gamma * h - L * h ^ 2 / 2) := by
          nlinarith [hcoef.2]
        exact nonneg_of_mul_nonneg_left this hden
      dsimp [A, B]
      nlinarith [hfric, hscalar, hinert, hdesc', hcross, hdamp]
    have hqnonneg := nf_quadratic_nonneg (le_trans hcoef.1 hcoef.2) hcoef.2 (norm_nonneg _) (norm_nonneg _)
    dsimp [E]
    linarith [hnorm (k + 1)]
  -/
  have htel (N : ℕ) : E N + ∑ k ∈ Finset.range N, r * ‖d (k + 1)‖ ≤ E 0 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [henergy N]
  have hsum (N : ℕ) : ∑ k ∈ Finset.range N, ‖d (k + 1)‖ ≤ E1 / r := by
    have ht := htel N
    rw [← Finset.mul_sum, hE0] at ht
    apply (le_div_iff₀ hr).mpr
    linarith [hE_nonneg N]
  have hsd1 : Summable (fun k => ‖d (k + 1)‖) := summable_of_sum_range_le (fun _ => norm_nonneg _) hsum
  have hsd : Summable (fun k => ‖d k‖) := (summable_nat_add_iff (f := fun k => ‖d k‖) 1).mp hsd1
  have htsum : (∑' k, ‖d (k + 1)‖) ≤ E1 / r := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hsum
  obtain ⟨xInf, hxInf⟩ := nf_tendsto_of_summable_successive_norm x (by simpa [d] using hsd)
  have hd0 : Filter.Tendsto d Filter.atTop (nhds (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Summable.tendsto_atTop_zero hsd
  have hshift : Filter.Tendsto (fun k : ℕ => k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k => Nat.le_succ k) Filter.tendsto_id
  have hd1 : Filter.Tendsto (fun k : ℕ => d (k + 1)) Filter.atTop (nhds (0 : H)) := hd0.comp hshift
  have hX1 : Filter.Tendsto (fun k : ℕ => X (k + 1)) Filter.atTop (nhds (0 : H)) := by
    simpa [X] using ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => h⁻¹) Filter.atTop (nhds h⁻¹)).smul hd1)
  have hxshift : Filter.Tendsto (fun k : ℕ => x (k + 1)) Filter.atTop (nhds xInf) := hxInf.comp hshift
  have hyLim : Filter.Tendsto y Filter.atTop (nhds xInf) := by
    have ht := hxshift.add ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => 1 / (1 + h * gamma)) Filter.atTop
      (nhds (1 / (1 + h * gamma)))).smul hd0)
    have hy' : y = fun k => x (k + 1) + (1 / (1 + h * gamma)) • d k := by
      funext k
      simpa [d] using hy k
    rw [hy']
    simpa using ht
  have ha0 : Filter.Tendsto a Filter.atTop (nhds (0 : H)) := by
    simpa [a] using hd1.sub hd0
  let u : ℕ → H := fun k => -(h⁻¹ ^ 2) • a k - (gamma / h) • d (k + 1) - grad (y k)
  have hu : Filter.Tendsto u Filter.atTop (nhds (-grad xInf)) := by
    have hg := hLip.continuous.tendsto xInf |>.comp hyLim
    have ht := (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => -(h⁻¹ ^ 2)) Filter.atTop (nhds (-(h⁻¹ ^ 2)))).smul ha0).sub
      (((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => gamma / h) Filter.atTop (nhds (gamma / h))).smul hd1).add hg))
    convert ht using 1
    · ext k; simp [u]; abel
    · simp
  have hmem : ∀ k, u k ∈ subdifferential (fun x => (phi x : EReal)) (X (k + 1)) := by
    intro k
    simpa [u, X, d, a, ha, Nat.add_assoc] using hscheme k
  have hcrit := nf_convexSubdifferential_closed_strong hphi_cont hX1 hu hmem
  refine ⟨?_, xInf, hxInf, ?_, hcrit⟩
  · simpa [d] using hsd
  · simpa [d, div_eq_inv_mul, mul_comm] using htsum
