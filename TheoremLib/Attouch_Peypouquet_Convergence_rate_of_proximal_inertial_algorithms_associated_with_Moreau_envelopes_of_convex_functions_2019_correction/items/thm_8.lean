import Mathlib
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.algo_3
import TheoremLib.Attouch_Peypouquet_Convergence_rate_of_proximal_inertial_algorithms_associated_with_Moreau_envelopes_of_convex_functions_2019_correction.items.ext_thm_3

open ERealFunction Filter
open scoped Pointwise Topology

private abbrev RIPGAProduct (H : Type*) := WithLp 2 (H × H)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private noncomputable def ripgaQuadratic (ell : ℝ) (w : RIPGAProduct H) : ℝ :=
  (2 * ell)⁻¹ * ‖w.fst - w.snd‖^2

private noncomputable def ripgaPenalty (Ψ : H → Set.Ioi (⊥ : EReal)) (ell : ℝ) :
    RIPGAProduct H → Set.Ioi (⊥ : EReal) :=
  (fun w => (⟨(ripgaQuadratic ell w : EReal), EReal.bot_lt_coe _⟩ : Set.Ioi (⊥ : EReal))) +
    fun w => Ψ w.snd

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private theorem ripgaPenalty_apply (Ψ : H → Set.Ioi (⊥ : EReal)) (ell : ℝ)
    (w : RIPGAProduct H) :
    (ripgaPenalty Ψ ell w : EReal) = (ripgaQuadratic ell w : EReal) + (Ψ w.snd : EReal) :=
  rfl

omit [CompleteSpace H] in
private theorem ripgaPenalty_mem (Ψ : H → Set.Ioi (⊥ : EReal)) (hΨ : Ψ ∈ Γ₀(H))
    (ell : ℝ) (hell : 0 < ell) : ripgaPenalty Ψ ell ∈ Γ₀(RIPGAProduct H) := by
  let P := RIPGAProduct H
  let fst : P →L[ℝ] H := WithLp.fstL 2 ℝ H H
  let snd : P →L[ℝ] H := WithLp.sndL 2 ℝ H H
  let Q (w : P) : Set.Ioi (⊥ : EReal) :=
    ⟨(ripgaQuadratic ell w : EReal), EReal.bot_lt_coe _⟩
  let G (w : P) := Ψ (snd w)
  have hQdom (w : P) : w ∈ effectiveDomain Q :=
    mem_effectiveDomain_iff.mpr (EReal.coe_lt_top _)
  obtain ⟨z, hz⟩ := (mem_gammaZero_iff.mp hΨ).2.1
  have hGdom (w : P) : w ∈ effectiveDomain G ↔ snd w ∈ effectiveDomain Ψ :=
    Iff.rfl
  have hQconv : _root_.ConvexOn ℝ Set.univ (ripgaQuadratic ell : P → ℝ) := by
    have hnorm : _root_.ConvexOn ℝ Set.univ (fun u : H => ‖u‖^2) :=
      convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
    change _root_.ConvexOn ℝ Set.univ (fun w : P => (2 * ell)⁻¹ * ‖fst w - snd w‖^2)
    simpa only [Set.preimage_univ, Function.comp_def, smul_eq_mul,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.sub_apply] using
      (hnorm.comp_linearMap (fst - snd).toLinearMap).smul
        (inv_nonneg.mpr (show 0 ≤ 2 * ell by positivity))
  have hQ : Q ∈ Γ₀(P) := by
    rw [mem_gammaZero_iff]
    refine ⟨?_, ⟨⟨0, hQdom 0⟩, subset_rfl, ?_⟩⟩
    · change LowerSemicontinuous (fun w : P => (ripgaQuadratic ell w : EReal))
      apply (continuous_coe_real_ereal.comp _).lowerSemicontinuous
      change Continuous (fun w : P => (2 * ell)⁻¹ * ‖fst w - snd w‖^2)
      fun_prop
    · intro u _ v _ a ha ha1
      change (↑(ripgaQuadratic ell (a • u + (1 - a) • v)) : EReal) ≤
        (↑a : EReal) * ↑(ripgaQuadratic ell u) + (↑(1-a) : EReal) * ↑(ripgaQuadratic ell v)
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (hQconv.2 (Set.mem_univ u) (Set.mem_univ v)
        ha.le (sub_nonneg.mpr ha1.le) (by ring))
  have hG : G ∈ Γ₀(P) := by
    have h := mem_gammaZero_iff.mp hΨ
    rw [mem_gammaZero_iff]
    refine ⟨h.1.comp snd.continuous, ⟨⟨WithLp.toLp 2 (z, z), hz⟩, subset_rfl, ?_⟩⟩
    intro u hu v hv a ha ha1
    simpa only [G, map_add, map_smul] using h.2.2.2 ((hGdom u).1 hu)
      ((hGdom v).1 hv) ha ha1
  exact pointwiseAdd_mem_gammaZero Q G hQ hG ⟨WithLp.toLp 2 (z, z), hQdom _, hz⟩

private theorem ripgaProx_subgradient (Ψ : H → Set.Ioi (⊥ : EReal)) (hΨ : Ψ ∈ Γ₀(H))
    (ell s : ℝ) (hell : 0 < ell) (hs : 0 < s)
    (a b u v : H)
    (hu : u = (ell / (ell + s)) • a + (s / (ell + s)) • v)
    (hv : ∃ hγ : 0 < s * (ell + s) / (ell + 2 * s),
      v = scaledProximityOperator Ψ hΨ ⟨_, hγ⟩
        ((s / (ell + 2 * s)) • a + ((ell + s) / (ell + 2 * s)) • b)) :
    s⁻¹ • (WithLp.toLp 2 (a, b) - WithLp.toLp 2 (u, v) : RIPGAProduct H) ∈
      subdifferential (ripgaPenalty Ψ ell) (WithLp.toLp 2 (u, v)) := by
  obtain ⟨hγ, hv⟩ := hv
  let γ : PosReal := ⟨s * (ell + s) / (ell + 2 * s), hγ⟩
  let w := (s / (ell + 2 * s)) • a + ((ell + s) / (ell + 2 * s)) • b
  have hres := scaledProximityOperator_residual_mem hΨ γ w
  change v = scaledProximityOperator Ψ hΨ γ w at hv
  rw [← hv] at hres
  have hsum : ell + s ≠ 0 := ne_of_gt (by positivity)
  have hsum' : ell + 2 * s ≠ 0 := ne_of_gt (by positivity)
  have hfirst : s⁻¹ • (a - u) = ell⁻¹ • (u - v) := by
    rw [hu]
    match_scalars <;> (field_simp [hs.ne', hell.ne', hsum]; ring)
  have hsecond : (γ : ℝ)⁻¹ • (w - v) = s⁻¹ • (b - v) + ell⁻¹ • (u - v) := by
    rw [hu]
    dsimp [γ, w]
    match_scalars <;> field_simp [hs.ne', hell.ne', hsum, hsum'] <;> ring
  rw [hsecond] at hres
  rw [mem_subdifferential_iff]
  intro q
  let d := u - v
  let e := q.fst - q.snd - d
  let r := ell⁻¹ • d
  let t := s⁻¹ • (b - v)
  have hψ := (mem_subdifferential_iff Ψ v _).mp hres q.snd
  change (↑(inner ℝ (q.snd - v) (t + r)) : EReal) + (Ψ v : EReal) ≤
    (Ψ q.snd : EReal) at hψ
  have hinner : inner ℝ (q.fst - u) r + inner ℝ (q.snd - v) t =
      inner ℝ e r + inner ℝ (q.snd - v) (t + r) := by
    have he : e = (q.fst - u) - (q.snd - v) := by dsimp [e, d]; abel
    rw [he, inner_add_right]
    simp only [inner_sub_left]
    ring
  have hquad : inner ℝ e r + (2 * ell)⁻¹ * ‖d‖^2 ≤ ripgaQuadratic ell q := by
    have he : q.fst - q.snd = d + e := by dsimp [e]; abel
    dsimp only [ripgaQuadratic, r]
    rw [he, norm_add_sq_real, real_inner_smul_right, real_inner_comm e d, mul_inv]
    norm_num
    linarith only [mul_nonneg (inv_nonneg.mpr hell.le) (sq_nonneg ‖e‖)]
  change (↑(inner ℝ (q - WithLp.toLp 2 (u, v))
    (s⁻¹ • (WithLp.toLp 2 (a, b) - WithLp.toLp 2 (u, v)))) : EReal) +
      (ripgaPenalty Ψ ell (WithLp.toLp 2 (u, v)) : EReal) ≤ (ripgaPenalty Ψ ell q : EReal)
  rw [ripgaPenalty_apply, ripgaPenalty_apply]
  have hcoord : inner ℝ (q - WithLp.toLp 2 (u, v))
      (s⁻¹ • (WithLp.toLp 2 (a, b) - WithLp.toLp 2 (u, v)) : RIPGAProduct H) =
      inner ℝ (q.fst - u) r + inner ℝ (q.snd - v) t := by
    change inner ℝ (q.fst - u) (s⁻¹ • (a - u)) + inner ℝ (q.snd - v) t = _
    rw [hfirst]
  rw [hcoord, hinner]
  change (↑(inner ℝ e r + inner ℝ (q.snd - v) (t + r)) : EReal) +
    (↑((2 * ell)⁻¹ * ‖d‖^2) + (Ψ v : EReal)) ≤
    ↑(ripgaQuadratic ell q) + (Ψ q.snd : EReal)
  calc
    _ = (↑(inner ℝ e r + (2 * ell)⁻¹ * ‖d‖^2) : EReal) +
        (↑(inner ℝ (q.snd - v) (t + r)) + (Ψ v : EReal)) := by
      simp only [EReal.coe_add]
      ac_rfl
    _ ≤ _ := add_le_add (EReal.coe_le_coe_iff.mpr hquad) hψ

private theorem ripga_prox_finite (Ψ : H → Set.Ioi (⊥ : EReal)) (hΨ : Ψ ∈ Γ₀(H))
    (γ : PosReal) (w : H) : (Ψ (scaledProximityOperator Ψ hΨ γ w) : EReal) ≠ ⊤ := by
  obtain ⟨z, hz⟩ := (mem_gammaZero_iff.mp hΨ).2.1
  have h := (mem_subdifferential_iff Ψ _ _).mp
    (scaledProximityOperator_residual_mem hΨ γ w) z
  change (↑(inner ℝ (z - scaledProximityOperator Ψ hΨ γ w)
    ((γ : ℝ)⁻¹ • (w - scaledProximityOperator Ψ hΨ γ w))) : EReal) +
      (Ψ (scaledProximityOperator Ψ hΨ γ w) : EReal) ≤ (Ψ z : EReal) at h
  intro htop
  rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h
  exact (mem_effectiveDomain_iff.mp hz).ne (top_unique h)

/-- The RIPGA-1 convergence statement (Theorem 1.6.1). -/
theorem ripga1_convergence
    (x y ξ η : ℕ → H) (α s ell L : ℝ)
    (Ψ : H → Set.Ioi (⊥ : EReal)) (Φ : H → ℝ) (gradient : H → H)
    (hΨ : Ψ ∈ Γ₀(H)) (hΦ : ConvexOn ℝ Set.univ Φ) (_hΦsmooth : ContDiff ℝ 1 Φ)
    (hL : ∀ u v, ‖gradient u - gradient v‖ ≤ L * ‖u - v‖)
    (hs : 0 < s) (hell : 0 < ell) (hLpos : 0 ≤ L) (hsL : s * L ≤ 1)
    (hmin : ∃ z, ∀ v, (Φ z : EReal) + (Ψ z : EReal) ≤ (Φ v : EReal) + (Ψ v : EReal))
    (hgen : RIPGA1 x y ξ η α s ell Φ Ψ hΨ gradient) (hα : 3 < α) :
    let F (u : H) : EReal := (Φ u : EReal) + (Ψ u : EReal)
    ∃ z, (∀ v, F z ≤ F v) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun k => f (x k)) atTop (𝓝 (f z))) ∧
      (∀ f : H →L[ℝ] ℝ, Tendsto (fun k => f (y k)) atTop (𝓝 (f z))) ∧
      (∀ᶠ k in atTop, F (y k) ≠ ⊤) ∧
      Tendsto (fun k : ℕ => (k : ℝ)^2 * ((F (y k)).toReal - (F z).toReal)) atTop (𝓝 0) := by
  let P := RIPGAProduct H
  let snd : P →L[ℝ] H := WithLp.sndL 2 ℝ H H
  let f (w : P) := Φ (snd w)
  let g := ripgaPenalty Ψ ell
  let grad (w : P) : P := WithLp.toLp 2 (0, gradient (snd w))
  let Z (k : ℕ) : P := WithLp.toLp 2 (x k, y k)
  let F (u : H) : EReal := (Φ u : EReal) + (Ψ u : EReal)
  have hg : g ∈ Γ₀(P) := ripgaPenalty_mem Ψ hΨ ell hell
  have hconv : ConvexOn ℝ Set.univ f := by
    simpa [f, Function.comp_def] using hΦ.comp_linearMap snd.toLinearMap
  have hgrad (w : P) : HasGradientAt f (grad w) w := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    have h := (hgen.gradient_eq (snd w)).hasFDerivAt.comp w snd.hasFDerivAt
    convert h using 1
    ext d
    change inner ℝ (0 : H) d.fst + inner ℝ (gradient (snd w)) d.snd =
      inner ℝ (gradient (snd w)) (snd d)
    rw [inner_zero_left, zero_add]
    rfl
  have hLip (u v : P) : ‖grad u - grad v‖ ≤ L * ‖u - v‖ := by
    have h : grad u - grad v = WithLp.toLp 2 (0, gradient (snd u) - gradient (snd v)) := by
      change WithLp.toLp 2 ((0 : H) - 0, gradient (snd u) - gradient (snd v)) = _
      rw [sub_zero]
    rw [h, WithLp.norm_toLp_snd]
    exact (hL _ _).trans (mul_le_mul_of_nonneg_left
      (WithLp.norm_snd_le H (u - v)) hLpos)
  let step : PosReal := ⟨s, hs⟩
  have hiter (k : ℕ) (hk : 0 < k) :
      let W := Z k + (1 - α / (k : ℝ)) • (Z k - Z (k - 1))
      Z (k + 1) = scaledProximityOperator g hg step (W - s • grad W) := by
    let W := Z k + (1 - α / (k : ℝ)) • (Z k - Z (k - 1))
    have hW : W = WithLp.toLp 2 (ξ k, η k) := by
      rw [hgen.xi_eq k hk, hgen.eta_eq k hk]
      rfl
    change Z (k + 1) = scaledProximityOperator g hg step (W - s • grad W)
    rw [hW]
    have hw : WithLp.toLp 2 (ξ k, η k) - s • grad (WithLp.toLp 2 (ξ k, η k)) =
        WithLp.toLp 2 (ξ k, η k - s • gradient (η k)) := by
      change WithLp.toLp 2 (ξ k - s • (0 : H), η k - s • gradient (η k)) = _
      rw [smul_zero, sub_zero]
    rw [hw]
    have hsub := ripgaProx_subgradient Ψ hΨ ell s hell hs
      (ξ k) (η k - s • gradient (η k)) (x (k + 1)) (y (k + 1))
      (hgen.x_update k hk) ⟨hgen.gamma_pos, hgen.y_update k hk⟩
    apply (eq_proximityOperator_iff_sub_mem_subdifferential
      (smul_mem_gammaZero g hg step) _ _).mpr
    rw [subdifferential_posReal_smul_eq_smul]
    change _ ∈ s • (subdifferential g (Z (k + 1)))
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
    exact hsub
  have henergy (w : P) :
      (f w : EReal) + (g w : EReal) = F w.snd + (ripgaQuadratic ell w : EReal) := by
    rw [ripgaPenalty_apply]
    dsimp only [F, f]
    change (Φ w.snd : EReal) + (↑(ripgaQuadratic ell w) + (Ψ w.snd : EReal)) = _
    ac_rfl
  have hquad (w : P) : 0 ≤ ripgaQuadratic ell w :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg _)
  have hdiag (v : H) : ripgaQuadratic ell (WithLp.toLp 2 (v, v)) = 0 := by
    change (2 * ell)⁻¹ * ‖v - v‖^2 = 0
    simp
  have hProdMin : ∃ w : P, ∀ u : P,
      (f w : EReal) + (g w : EReal) ≤ (f u : EReal) + (g u : EReal) := by
    obtain ⟨z, hz⟩ := hmin
    refine ⟨WithLp.toLp 2 (z, z), fun u => ?_⟩
    rw [henergy, henergy, hdiag, EReal.coe_zero, add_zero]
    exact (hz u.snd).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (hquad u)))
  obtain ⟨w, hwmin, hweak, hrate⟩ :=
    inertial_proximal_gradient_convergence f g hg grad Z α L step hα hLpos hsL
      hconv hgrad hLip hiter hProdMin
  have hminside (v : H) : F w.snd ≤ F v := by
    have h := hwmin (WithLp.toLp 2 (v, v))
    rw [henergy, henergy, hdiag, EReal.coe_zero, add_zero] at h
    exact (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (hquad w))).trans h
  have hFfinite (v : H) (hv : (Ψ v : EReal) ≠ ⊤) :
      F v = ↑(Φ v + (Ψ v : EReal).toReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hv (ne_of_gt (Ψ v).2)]
  have hstarfinite : (Ψ w.snd : EReal) ≠ ⊤ := by
    obtain ⟨v, hv⟩ := (mem_gammaZero_iff.mp hΨ).2.1
    have h := hminside v
    rw [hFfinite v (mem_effectiveDomain_iff.mp hv).ne] at h
    intro htop
    have heq : F w.snd = ⊤ := by
      dsimp only [F]
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    rw [heq] at h
    exact EReal.coe_ne_top _ (top_unique h)
  have hquadw : ripgaQuadratic ell w = 0 := by
    have h := hwmin (WithLp.toLp 2 (w.snd, w.snd))
    rw [henergy, henergy, hdiag, EReal.coe_zero, add_zero] at h
    change F w.snd + ↑(ripgaQuadratic ell w) ≤ F w.snd at h
    rw [hFfinite _ hstarfinite, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    linarith [hquad w]
  have hsame : w.fst = w.snd := by
    dsimp [ripgaQuadratic] at hquadw
    have hcoef : (2 * ell)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hsq : ‖w.fst - w.snd‖ ^ 2 = 0 := (mul_eq_zero.mp hquadw).resolve_left hcoef
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hsq]))
  have htail : ∀ᶠ k : ℕ in atTop, (Ψ (y k) : EReal) ≠ ⊤ := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [hgen.y_update n (by omega)]
    exact ripga_prox_finite Ψ hΨ _ _
  have henergyRate : Tendsto (fun k : ℕ => (k : ℝ)^2 *
      (((f (Z k) : EReal) + (g (Z k) : EReal)).toReal -
        ((f w : EReal) + (g w : EReal)).toReal)) atTop (𝓝 0) := hrate
  refine ⟨w.snd, hminside, ?_, ?_, ?_, ?_⟩
  · intro q
    have h := hweak (q.comp (WithLp.fstL 2 ℝ H H))
    change Tendsto (fun k => q (x k)) atTop (𝓝 (q w.fst)) at h
    rwa [hsame] at h
  · intro q
    exact hweak (q.comp snd)
  · filter_upwards [htail] with k hk
    change F (y k) ≠ ⊤
    rw [hFfinite _ hk]
    exact EReal.coe_ne_top _
  · apply squeeze_zero' _ _ henergyRate
    · filter_upwards [htail] with k hk
      have h := hminside (y k)
      rw [hFfinite _ hstarfinite, hFfinite _ hk, EReal.coe_le_coe_iff] at h
      change 0 ≤ (k : ℝ)^2 * ((F (y k)).toReal - (F w.snd).toReal)
      rw [hFfinite _ hstarfinite, hFfinite _ hk, EReal.toReal_coe, EReal.toReal_coe]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h)
    · filter_upwards [htail] with k hk
      rw [henergy, henergy, hquadw, EReal.coe_zero, add_zero]
      change (k : ℝ)^2 * ((F (y k)).toReal - (F w.snd).toReal) ≤
        (k : ℝ)^2 * ((F (y k) + ↑(ripgaQuadratic ell (Z k))).toReal - (F w.snd).toReal)
      rw [hFfinite _ hk, ← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
      exact mul_le_mul_of_nonneg_left (by linarith [hquad (Z k)]) (sq_nonneg _)

end
