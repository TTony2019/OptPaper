import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_def_2

private theorem moreau_prox_value_finite_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (ell : ℝ)
    (M : ExtendedMoreauData H Φ ell) (x : H) :
    Φ (M.prox x) ≠ ⊤ ∧ Φ (M.prox x) ≠ ⊥ := by
  obtain ⟨w, hw⟩ := M.proper.2
  have hwtop : Φ w ≠ ⊤ := by
    exact ne_of_lt (by simpa [ERealFunction.mem_dom_iff] using hw)
  constructor
  · intro htop
    have h := M.prox_is_argmin x w
    have hrhs : Φ w + ↑((2 * ell)⁻¹ * ‖x - w‖ ^ 2) ≠ ⊤ :=
      EReal.add_ne_top hwtop (EReal.coe_ne_top _)
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
    exact hrhs (top_unique h)
  · exact M.proper.1 _

private theorem moreau_envelope_eq_prox_value_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (ell : ℝ)
    (M : ExtendedMoreauData H Φ ell) (x : H) :
    M.envelope x = Φ (M.prox x) + ↑((2 * ell)⁻¹ * ‖x - M.prox x‖ ^ 2) := by
  let Q : H → EReal := fun ξ => Φ ξ + ↑((2 * ell)⁻¹ * ‖x - ξ‖ ^ 2)
  have hmin : IsMinOn Q Set.univ (M.prox x) := by
    intro ξ _
    exact M.prox_is_argmin x ξ
  rw [M.envelope_eq x]
  simpa [Q, Set.image_univ] using
    (ERealFunction.eq_sInf_image_of_isMinOn (f := Q) (C := Set.univ)
      (x := M.prox x) trivial hmin).symm

private theorem moreau_prox_supporting_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (ell : ℝ)
    (M : ExtendedMoreauData H Φ ell) (x u : H) :
    Φ (M.prox x) + ↑(inner ℝ (ell⁻¹ • (x - M.prox x)) (u - M.prox x)) ≤ Φ u := by
  by_cases hu_top : Φ u = ⊤
  · rw [hu_top]
    simp
  have hz := moreau_prox_value_finite_local Φ ell M x
  have hmin : ∀ w, Φ (M.prox x) + ((‖M.prox x - x‖ ^ 2 / (2 * ell) : ℝ) : EReal) ≤
      Φ w + ((‖w - x‖ ^ 2 / (2 * ell) : ℝ) : EReal) := by
    intro w
    simpa [div_eq_mul_inv, mul_comm, norm_sub_rev] using M.prox_is_argmin x w
  by_contra h
  push Not at h
  let z := M.prox x
  let d : H := u - z
  let gap : ℝ := (Φ z).toReal + inner ℝ (ell⁻¹ • (x - z)) d - (Φ u).toReal
  have hgap : 0 < gap := by
    dsimp [gap, d]
    rw [← EReal.coe_toReal hu_top (M.proper.1 u),
      ← EReal.coe_toReal hz.1 (M.proper.1 z)] at h
    have h' : (Φ u).toReal < (Φ z).toReal +
        inner ℝ (ell⁻¹ • (x - z)) (u - z) := by exact_mod_cast h
    linarith
  let C : ℝ := ‖d‖ ^ 2 / (2 * ell)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact div_nonneg (sq_nonneg _) (le_of_lt (mul_pos (by norm_num) M.parameter_pos))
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
  have hconv := M.convex z u (1 - t) t h1t_nonneg (le_of_lt ht) (by ring)
  have hcombE : Φ z + ((‖z - x‖ ^ 2 / (2 * ell) : ℝ) : EReal) ≤
      ((↑(1 - t) : EReal) * Φ z + (↑t : EReal) * Φ u) +
        ((‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ell) : ℝ) : EReal) :=
    (hmin ((1 - t) • z + t • u)).trans (add_le_add_left hconv _)
  have hcomb : (Φ z).toReal + ‖z - x‖ ^ 2 / (2 * ell) ≤
      (1 - t) * (Φ z).toReal + t * (Φ u).toReal +
        ‖(1 - t) • z + t • u - x‖ ^ 2 / (2 * ell) := by
    have hprod_z_top : (↑(1 - t) : EReal) * Φ z ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by exact_mod_cast h1t_nonneg), Or.inl (EReal.coe_ne_top _), Or.inr hz.1⟩
    have hprod_u_top : (↑t : EReal) * Φ u ≠ ⊤ :=
      (EReal.mul_ne_top _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inl (by positivity), Or.inl (EReal.coe_ne_top _), Or.inr hu_top⟩
    have hprod_z_bot : (↑(1 - t) : EReal) * Φ z ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (M.proper.1 z), Or.inl (EReal.coe_ne_top _), Or.inl (by exact_mod_cast h1t_nonneg)⟩
    have hprod_u_bot : (↑t : EReal) * Φ u ≠ ⊥ :=
      (EReal.mul_ne_bot _ _).mpr ⟨Or.inl (EReal.coe_ne_bot _),
        Or.inr (M.proper.1 u), Or.inl (EReal.coe_ne_top _), Or.inl (by positivity)⟩
    have hsum_top : (↑(1 - t) : EReal) * Φ z + (↑t : EReal) * Φ u ≠ ⊤ :=
      EReal.add_ne_top hprod_z_top hprod_u_top
    have hsum_bot : (↑(1 - t) : EReal) * Φ z + (↑t : EReal) * Φ u ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨hprod_z_bot, hprod_u_bot⟩
    have hh := EReal.toReal_le_toReal hcombE
      (EReal.add_ne_bot_iff.mpr ⟨M.proper.1 z, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hsum_top (EReal.coe_ne_top _))
    rw [EReal.toReal_add hz.1 (M.proper.1 z) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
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
    ring_nf
  have hlinear : inner ℝ (ell⁻¹ • (x - z)) d = - inner ℝ (z - x) d / ell := by
    rw [inner_smul_left]
    have hxz : x - z = -(z - x) := by module
    rw [hxz, inner_neg_left]
    rw [div_eq_mul_inv]
    rw [starRingEnd_apply, star_trivial]
    ring_nf
  have hdescent : 0 ≤ -gap + t * C := by
    rw [hnorm] at hcomb
    dsimp [gap, C]
    rw [hlinear]
    have hell : ell ≠ 0 := ne_of_gt M.parameter_pos
    field_simp [hell] at hcomb ⊢
    ring_nf at hcomb ⊢
    nlinarith
  linarith

private theorem moreau_prox_firm_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Φ : H → EReal) (ell : ℝ)
    (M : ExtendedMoreauData H Φ ell) (x y : H) :
    ‖M.prox x - M.prox y‖ ^ 2 ≤ inner ℝ (x - y) (M.prox x - M.prox y) := by
  let p := M.prox x
  let q := M.prox y
  have hp := moreau_prox_value_finite_local Φ ell M x
  have hq := moreau_prox_value_finite_local Φ ell M y
  have hxp := moreau_prox_supporting_local Φ ell M x q
  have hyq := moreau_prox_supporting_local Φ ell M y p
  change Φ p + ↑(inner ℝ (ell⁻¹ • (x - p)) (q - p)) ≤ Φ q at hxp
  change Φ q + ↑(inner ℝ (ell⁻¹ • (y - q)) (p - q)) ≤ Φ p at hyq
  have hxp' := EReal.toReal_le_toReal hxp
    (EReal.add_ne_bot_iff.mpr ⟨hp.2, EReal.coe_ne_bot _⟩) hq.1
  have hyq' := EReal.toReal_le_toReal hyq
    (EReal.add_ne_bot_iff.mpr ⟨hq.2, EReal.coe_ne_bot _⟩) hp.1
  rw [EReal.toReal_add hp.1 hp.2 (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hxp'
  rw [EReal.toReal_add hq.1 hq.2 (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at hyq'
  norm_num at hxp' hyq'
  have hs : inner ℝ (ell⁻¹ • (x - p)) (q - p) +
      inner ℝ (ell⁻¹ • (y - q)) (p - q) ≤ 0 := by linarith
  have hid : inner ℝ (ell⁻¹ • (x - p)) (q - p) +
      inner ℝ (ell⁻¹ • (y - q)) (p - q) =
      ell⁻¹ * (‖p - q‖ ^ 2 - inner ℝ (x - y) (p - q)) := by
    rw [inner_smul_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    rw [inner_sub_left, inner_sub_right, inner_sub_left, inner_sub_right,
      real_inner_comm q p, real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real]
    repeat rw [inner_sub_left]
    repeat rw [inner_sub_right]
    repeat rw [real_inner_self_eq_norm_sq]
    rw [real_inner_comm q p]
    ring
  rw [hid] at hs
  have hinv : 0 < ell⁻¹ := inv_pos.mpr M.parameter_pos
  nlinarith

/-- Classical identities for a Moreau envelope. -/
theorem moreau_envelope_identities {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (Φ : H → EReal) (ell : ℝ) (M : ExtendedMoreauData H Φ ell) :
    sInf (Set.range M.envelope) = sInf (Set.range Φ) ∧
    {x | M.envelope x = sInf (Set.range M.envelope)} = {x | Φ x = sInf (Set.range Φ)} ∧
    (∀ x, M.envelope x = Φ (M.prox x) + ↑((2 * ell)⁻¹ * ‖x - M.prox x‖^2)) ∧
    (∀ x, M.gradient x = ell⁻¹ • (x - M.prox x)) ∧
    ∀ x y, ‖M.gradient x - M.gradient y‖ ≤ ell⁻¹ * ‖x - y‖ := by
  have hquad : ∀ x z : H, (0 : EReal) ≤ ↑((2 * ell)⁻¹ * ‖x - z‖ ^ 2) := by
    intro x z
    exact_mod_cast mul_nonneg (le_of_lt (inv_pos.mpr (mul_pos (by norm_num) M.parameter_pos)))
      (sq_nonneg ‖x - z‖)
  have hform : ∀ x : H, M.envelope x =
      Φ (M.prox x) + ↑((2 * ell)⁻¹ * ‖x - M.prox x‖ ^ 2) :=
    moreau_envelope_eq_prox_value_local Φ ell M
  have hbelow : ∀ x : H, sInf (Set.range Φ) ≤ M.envelope x := by
    intro x
    calc
      sInf (Set.range Φ) ≤ Φ (M.prox x) := sInf_le ⟨M.prox x, rfl⟩
      _ ≤ Φ (M.prox x) + ↑((2 * ell)⁻¹ * ‖x - M.prox x‖ ^ 2) :=
        le_add_of_nonneg_right (hquad x (M.prox x))
      _ = M.envelope x := (hform x).symm
  have habove : ∀ x : H, M.envelope x ≤ Φ x := by
    intro x
    rw [M.envelope_eq x]
    calc
      sInf (Set.range fun ξ : H => Φ ξ + ↑((2 * ell)⁻¹ * ‖x - ξ‖ ^ 2)) ≤
          Φ x + ↑((2 * ell)⁻¹ * ‖x - x‖ ^ 2) := sInf_le ⟨x, rfl⟩
      _ = Φ x := by simp
  have hinf : sInf (Set.range M.envelope) = sInf (Set.range Φ) := by
    apply le_antisymm
    · refine le_sInf ?_
      rintro _ ⟨x, rfl⟩
      exact (sInf_le (s := Set.range M.envelope) ⟨x, rfl⟩).trans (habove x)
    · refine le_sInf ?_
      rintro _ ⟨x, rfl⟩
      exact hbelow x
  have harg : {x | M.envelope x = sInf (Set.range M.envelope)} =
      {x | Φ x = sInf (Set.range Φ)} := by
    ext x
    constructor
    · intro hx
      change M.envelope x = sInf (Set.range M.envelope) at hx
      have hx' : M.envelope x = sInf (Set.range Φ) := by simpa [hinf] using hx
      let p := M.prox x
      have hpfin := moreau_prox_value_finite_local Φ ell M x
      have hphi : Φ p = sInf (Set.range Φ) := by
        apply le_antisymm
        · calc
            Φ p ≤ M.envelope x := by
              rw [hform x]
              exact le_add_of_nonneg_right (hquad x p)
            _ = sInf (Set.range Φ) := hx'
        · exact sInf_le ⟨p, rfl⟩
      have hzero : ell⁻¹ * (1 / 2) * ‖x - p‖ ^ 2 = 0 := by
        have he : Φ p + ↑((2 * ell)⁻¹ * ‖x - p‖ ^ 2) = Φ p := by
          rw [← hform x, hx', hphi]
        have he' := congrArg EReal.toReal he
        rw [EReal.toReal_add hpfin.1 hpfin.2 (EReal.coe_ne_top _) (EReal.coe_ne_bot _)] at he'
        dsimp [p] at he'
        norm_num at he'
        rw [← EReal.coe_mul, EReal.toReal_mul, EReal.toReal_coe] at he'
        rw [← EReal.coe_pow, EReal.toReal_coe] at he'
        linarith
      have hxp : x = p := by
        have hinv : 0 < ell⁻¹ := inv_pos.mpr M.parameter_pos
        have hsq : ‖x - p‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x - p‖, hzero]
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      change Φ x = sInf (Set.range Φ)
      simpa [hxp] using hphi
    · intro hx
      change Φ x = sInf (Set.range Φ) at hx
      change M.envelope x = sInf (Set.range M.envelope)
      rw [hinf]
      apply le_antisymm
      · calc M.envelope x ≤ Φ x := habove x
             _ = sInf (Set.range Φ) := hx
      · exact hbelow x
  have hlip : ∀ x y : H, ‖M.gradient x - M.gradient y‖ ≤ ell⁻¹ * ‖x - y‖ := by
    intro x y
    let p := M.prox x
    let q := M.prox y
    have hfirm := moreau_prox_firm_local Φ ell M x y
    change ‖p - q‖ ^ 2 ≤ inner ℝ (x - y) (p - q) at hfirm
    have hres_sq : ‖(x - y) - (p - q)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real]
      nlinarith
    have hres : ‖(x - y) - (p - q)‖ ≤ ‖x - y‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hres_sq
    have hgrad : M.gradient x - M.gradient y = ell⁻¹ • ((x - y) - (p - q)) := by
      rw [M.gradient_eq, M.gradient_eq]
      dsimp [p, q]
      module
    rw [hgrad, norm_smul, Real.norm_of_nonneg (le_of_lt (inv_pos.mpr M.parameter_pos))]
    exact mul_le_mul_of_nonneg_left hres (le_of_lt (inv_pos.mpr M.parameter_pos))
  exact ⟨hinf, harg, hform, M.gradient_eq, hlip⟩
