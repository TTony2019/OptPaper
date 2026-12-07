import Mathlib
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.thm_4
import TheoremLib.Attouch_Balhag_Chbani_Riahi_Hessian_Driven_Inertial_Dynamics_2022.items.ext_def_4

namespace AttouchBalhagChbaniRiahi2022

set_option maxHeartbeats 1000000

private theorem model_convex_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → ℝ)
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f) (u v : H) :
    f u - f v ≤ inner ℝ (gradient f u) (u - v) := by
  let L : ℝ → H := AffineMap.lineMap u v
  have hline : ConvexOn ℝ Set.univ (fun s : ℝ => f (L s)) := by
    simpa only [L, Function.comp_apply, Set.preimage_univ] using
      hconv.comp_affineMap (AffineMap.lineMap u v)
  have hLderiv : HasDerivAt L (v - u) 0 := by
    convert (hasDerivAt_const (x := (0 : ℝ)) u).add
      ((hasDerivAt_id 0).smul_const (v - u)) using 1
    · ext s
      simp [L, AffineMap.lineMap_apply_module']
      module
    · simp
  have hderiv : HasDerivAt (fun s : ℝ => f (L s))
      (inner ℝ (gradient f u) (v - u)) 0 := by
    have hfL : HasFDerivAt f (innerSL ℝ (gradient f u)) (L 0) := by
      convert (hdf u).hasFDerivAt using 1
      ext w
      exact inner_gradient_left (hdf u)
      simp [L, AffineMap.lineMap_apply_module']
    simpa [L, AffineMap.lineMap_apply_module'] using hfL.comp_hasDerivAt 0 hLderiv
  have hslope := hline.le_slope_of_hasDerivAt (show (0 : ℝ) ∈ Set.univ by simp)
    (show (1 : ℝ) ∈ Set.univ by simp) zero_lt_one hderiv
  simp [slope, L, AffineMap.lineMap_apply_module'] at hslope
  have hinter : inner ℝ (gradient f u) (v - u) = -inner ℝ (gradient f u) (u - v) := by
    rw [inner_sub_right, inner_sub_right]
    ring
  rw [hinter] at hslope
  linarith

private theorem model_pGamma_deriv (t₀ : ℝ) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Set.Ici t₀)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (pGamma t₀ γ) (γ t * pGamma t₀ γ t) (Set.Ici t₀) t := by
  have hc : Continuous (fun u : ℝ => γ (max u t₀)) :=
    hγ.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u t₀)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t₀ t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : Set.EqOn (fun s => ∫ u in t₀..s, γ u)
      (fun s => ∫ u in t₀..s, γ (max u t₀)) (Set.Ici t₀) := by
    intro s hs
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hs] at hu
    exact congrArg γ (max_eq_left hu.1).symm
  have hI : HasDerivWithinAt (fun s => ∫ u in t₀..s, γ u) (γ t) (Set.Ici t₀) t := by
    simpa only [max_eq_left (Set.mem_Ici.mp ht)] using
      hd.hasDerivWithinAt.congr heq (heq ht)
  simpa [pGamma, mul_comm] using hI.exp

/-- A negative value of the derivative energy would bound the damping away from zero.
Its second derivative would then force its first derivative to become positive. -/
private theorem model_damping_slope {t₀ a : ℝ} {γ : ℝ → ℝ} (ha : 0 < a)
    (hγ : ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hγ₀ : ∀ t ∈ Set.Ici t₀, 0 ≤ γ t) (hmono : AntitoneOn γ (Set.Ici t₀))
    (hγ₂ : ∀ t ∈ Set.Ici t₀,
      2 * a ^ 2 * γ t ^ 3 ≤ derivWithin (derivWithin γ (Set.Ici t₀)) (Set.Ici t₀) t)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    a * γ t ^ 2 ≤ -derivWithin γ (Set.Ici t₀) t := by
  let I := Set.Ici t₀
  let d := derivWithin γ I
  let F := fun s => d s ^ 2 - a ^ 2 * γ s ^ 4
  have hγd := hγ.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdd := (hγ.derivWithin (uniqueDiffOn_Ici t₀)
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero
  have hd_nonpos (s : ℝ) : d s ≤ 0 := hmono.derivWithin_nonpos
  have hF' (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt F (2 * d s * (derivWithin d I s - 2 * a ^ 2 * γ s ^ 3)) I s := by
    convert ((hdd s hs).hasDerivWithinAt.pow 2).sub
      (((hγd s hs).hasDerivWithinAt.pow 4).const_mul (a ^ 2)) using 1
    dsimp [d]
    ring
  have hFmono : AntitoneOn F I := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    · exact fun s hs => (hF' s hs).continuousWithinAt
    · exact fun s hs => (hF' s (interior_subset hs)).differentiableWithinAt.mono interior_subset
    · intro s hs
      have hmem : s ∈ I := interior_subset hs
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs),
        (hF' s hmem).derivWithin (uniqueDiffOn_Ici t₀ s hmem)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hd_nonpos s])
        (sub_nonneg.mpr (hγ₂ s hmem))
  have hFnonneg : 0 ≤ F t := by
    by_contra! hneg
    let δ := ((-F t) / a ^ 2) ^ (1 / 4 : ℝ)
    have hbase : 0 < (-F t) / a ^ 2 := div_pos (neg_pos.mpr hneg) (sq_pos_of_pos ha)
    have hδ : 0 < δ := Real.rpow_pos_of_pos hbase _
    have hδpow : δ ^ (4 : ℕ) = (-F t) / a ^ 2 := by
      dsimp [δ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      norm_num
    have hbound (s : ℝ) (hs : t ≤ s) : δ ≤ γ s := by
      have hmem : s ∈ I := le_trans ht hs
      have hF := hFmono ht hmem hs
      change d s ^ 2 - a ^ 2 * γ s ^ 4 ≤ F t at hF
      have hpow : δ ^ (4 : ℕ) ≤ γ s ^ (4 : ℕ) := by
        rw [hδpow, div_le_iff₀ (sq_pos_of_pos ha)]
        linarith only [hF, sq_nonneg (d s)]
      exact (pow_le_pow_iff_left₀ hδ.le (hγ₀ s hmem) (by norm_num)).mp hpow
    let c := 2 * a ^ 2 * δ ^ 3
    have hc : 0 < c := by dsimp [c]; positivity
    have hacc (s : ℝ) (hs : s ∈ Set.Ici t) : c ≤ derivWithin d I s :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hbound s hs) 3)
        (by positivity)).trans (hγ₂ s (Set.mem_Ici.mpr (le_trans ht hs)))
    let G := fun s => d s - c * s
    have hG' (s : ℝ) (hs : s ∈ Set.Ici t) :
        HasDerivWithinAt G (derivWithin d I s - c) (Set.Ici t) s := by
      have hd := (hdd s (Set.mem_Ici.mpr (le_trans ht hs))).hasDerivWithinAt.mono
        (show Set.Ici t ⊆ I from fun _ hu => Set.mem_Ici.mpr (le_trans ht hu))
      simpa [G] using hd.sub ((hasDerivWithinAt_id s (Set.Ici t)).const_mul c)
    have hGmono : MonotoneOn G (Set.Ici t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici t)
      · exact fun s hs => (hG' s hs).continuousWithinAt
      · exact fun s hs => (hG' s (interior_subset hs)).differentiableWithinAt.mono interior_subset
      · intro s hs
        have hmem := interior_subset hs
        rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs),
          (hG' s hmem).derivWithin (uniqueDiffOn_Ici t s hmem)]
        exact sub_nonneg.mpr (hacc s hmem)
    let T := t + (1 - d t) / c
    have hT : t ≤ T := le_add_of_nonneg_right (div_nonneg (by linarith [hd_nonpos t]) hc.le)
    have hle := hGmono (Set.self_mem_Ici : t ∈ Set.Ici t) hT hT
    change d t - c * t ≤ d T - c * T at hle
    have hT_eq : c * T = c * t + 1 - d t := by
      dsimp [T]
      field_simp [hc.ne']
      ring
    rw [hT_eq] at hle
    linarith [hd_nonpos T]
  change 0 ≤ d t ^ 2 - a ^ 2 * γ t ^ 4 at hFnonneg
  have hsq : (a * γ t ^ 2) ^ 2 ≤ (-d t) ^ 2 := by nlinarith only [hFnonneg]
  exact (sq_le_sq₀ (by positivity) (neg_nonneg.mpr (hd_nonpos t))).mp hsq

/-- The model rate, using the zero-Hessian form of the Section 4 energy. -/
theorem theorem_5_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t₀ c₀ p₀ r : ℝ) (f : H → ℝ) (x : ℝ → H) (γ : ℝ → ℝ)
    (hγ_model : (∀ t ∈ Set.Ici t₀, 0 ≤ γ t) ∧ AntitoneOn γ (Set.Ici t₀) ∧
      ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (hc₀ : 0 < c₀) (hp₀ : 0 ≤ p₀) (hr : 0 < r ∧ r ≤ 1 / 3)
    (h44 : ∀ t ∈ Set.Ici t₀, 2 * (min 0 (p₀ - r)) ^ 2 * γ t ^ 3 ≤
      derivWithin (derivWithin γ (Set.Ici t₀)) (Set.Ici t₀) t)
    (hf : ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f) (z : H)
    (hz : z ∈ Optimization.argminSet f) (hx : IsModel43 t₀ c₀ p₀ f x γ) :
    HasRate (fun t => f (x t) - Optimization.minimumValue f)
      (fun t => (pGamma t₀ γ t) ^ (-(2 * r + p₀))) := by
  let I := Set.Ici t₀
  let d := derivWithin γ I
  let e := derivWithin d I
  let q := p₀ - r
  let k := 1 + q
  let p := pGamma t₀ γ
  let b := modelCoefficient t₀ c₀ p₀ γ
  let θ := fun t => p t ^ (-2 * q)
  let W := fun t => c₀ * p t ^ (2 * r + p₀)
  let σ := fun t => k * γ t
  let ξ₀ := fun t => k * (q * γ t ^ 2 - d t)
  let ξ := fun t => θ t * ξ₀ t
  let A := fun t => θ t * σ t ^ 2 + ξ t
  let K := fun t => θ t * σ t
  let y := fun t => x t - z
  let v := derivWithin x I
  let g := fun t => gradient f (x t)
  let gap := fun t => f (x t) - f z
  let E := fun t => W t * gap t + A t / 2 * ‖y t‖ ^ 2 +
    K t * inner ℝ (y t) (v t) + θ t / 2 * ‖v t‖ ^ 2
  obtain ⟨hγ₀, hmono, hγ⟩ := hγ_model
  have hu := uniqueDiffOn_Ici t₀
  have hγd := hγ.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hdd := (hγ.derivWithin hu
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero
  have hxd := hx.2.1.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hvd : DifferentiableOn ℝ v I := by
    have h := (hx.2.1.fderivWithin hu
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero
    simpa only [fderivWithin_derivWithin] using h.clm_apply (differentiableOn_const (1 : ℝ))
  have hk : 0 < k := by dsimp [k, q]; linarith [hr.2]
  have hq_bound : -(1 / 3 : ℝ) ≤ q := by dsimp [q]; linarith [hr.2]
  have hbW (t : ℝ) : θ t * b t = W t := by
    have hp : 0 < p t := Real.exp_pos _
    change p t ^ (-2 * q) * (c₀ * p t ^ (3 * p₀)) = c₀ * p t ^ (2 * r + p₀)
    rw [mul_left_comm, ← Real.rpow_add hp]
    congr 2
    dsimp [q]
    ring
  have hcoeff (t : ℝ) (ht : t ∈ I) :
      0 ≤ ξ₀ t ∧
        0 ≤ 2 * q * (1 + 2 * q) * γ t ^ 3 - (2 + 6 * q) * γ t * d t + e t := by
    have hd : d t ≤ 0 := hmono.derivWithin_nonpos
    have hgt := hγ₀ t ht
    have h44t := h44 t ht
    change 2 * (min 0 q) ^ 2 * γ t ^ 3 ≤ e t at h44t
    by_cases hq : 0 ≤ q
    · rw [min_eq_left hq] at h44t
      have he : 0 ≤ e t := by simpa using h44t
      have hfirst : 0 ≤ 2 * q * (1 + 2 * q) * γ t ^ 3 := by positivity
      have hsecond : (2 + 6 * q) * γ t * d t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hd
      exact ⟨mul_nonneg hk.le (sub_nonneg.mpr (hd.trans (by positivity))),
        add_nonneg (sub_nonneg.mpr (hsecond.trans hfirst)) he⟩
    · have hq' : q < 0 := lt_of_not_ge hq
      have hslope := model_damping_slope (a := -q) (neg_pos.mpr hq') hγ hγ₀ hmono
        (fun s hs => by
          have hh := h44 s hs
          change 2 * (min 0 q) ^ 2 * γ s ^ 3 ≤ e s at hh
          rw [min_eq_right hq'.le, ← neg_sq] at hh
          exact hh) ht
      change -q * γ t ^ 2 ≤ -d t at hslope
      rw [min_eq_right hq'.le] at h44t
      refine ⟨mul_nonneg hk.le (by linarith only [hslope]), ?_⟩
      have hterm := mul_nonneg (mul_nonneg (show 0 ≤ 2 + 6 * q by linarith) hgt)
        (show 0 ≤ q * γ t ^ 2 - d t by linarith only [hslope])
      nlinarith only [hterm, h44t]
  have hp_pow (a t : ℝ) (ht : t ∈ I) :
      HasDerivWithinAt (fun s => p s ^ a) (a * γ t * p t ^ a) I t := by
    have hp : 0 < p t := Real.exp_pos _
    have h := (model_pGamma_deriv t₀ γ hγ.continuousOn ht).rpow_const (p := a) (Or.inl hp.ne')
    convert h using 1
    change a * γ t * p t ^ a = γ t * p t * a * p t ^ (a - 1)
    rw [Real.rpow_sub_one hp.ne']
    field_simp [hp.ne']
  have hE (t : ℝ) (ht : t ∈ I) : ∃ E' : ℝ, HasDerivWithinAt E E' I t ∧ E' ≤ 0 := by
    have hθ' : HasDerivWithinAt θ (-2 * q * γ t * θ t) I t := hp_pow (-2 * q) t ht
    have hW' : HasDerivWithinAt W ((2 * r + p₀) * γ t * W t) I t := by
      convert (hp_pow (2 * r + p₀) t ht).const_mul c₀ using 1
      dsimp [W]
      ring
    have hγ' : HasDerivWithinAt γ (d t) I t := (hγd t ht).hasDerivWithinAt
    have hσ' : HasDerivWithinAt σ (k * d t) I t := hγ'.const_mul k
    have hξ₀' : HasDerivWithinAt ξ₀ (k * (2 * q * γ t * d t - e t)) I t := by
      convert ((((hγ'.pow 2).const_mul q).sub (hdd t ht).hasDerivWithinAt).const_mul k) using 1
      change _ = k * (q * ((2 : ℕ) * γ t ^ (2 - 1) * d t) - e t)
      norm_num only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
      ring
    have hA' : HasDerivWithinAt A
        (-(θ t * k * (2 * q * (1 + 2 * q) * γ t ^ 3 -
          (2 + 6 * q) * γ t * d t + e t))) I t := by
      convert (hθ'.mul (hσ'.pow 2)).add (hθ'.mul hξ₀') using 1
      simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      dsimp only [σ, ξ₀, k]
      ring
    have hK' : HasDerivWithinAt K (K t * γ t - A t) I t := by
      convert hθ'.mul hσ' using 1
      dsimp only [A, K, σ, ξ, ξ₀, k]
      ring
    have hx' : HasDerivWithinAt x (v t) I t := (hxd t ht).hasDerivWithinAt
    have hy' : HasDerivWithinAt y (v t) I t := hx'.sub_const z
    have hv' : HasDerivWithinAt v (-γ t • v t - b t • g t) I t := by
      have hode := (hx.2.2 t ht).2.2
      have heq : derivWithin v I t = -γ t • v t - b t • g t := by
        change derivWithin v I t + γ t • v t + b t • g t = 0 at hode
        exact eq_sub_of_add_eq (eq_sub_of_add_eq hode) |>.trans (by rw [neg_smul]; abel)
      rw [← heq]
      exact (hvd t ht).hasDerivWithinAt
    have hgap' : HasDerivWithinAt gap (inner ℝ (g t) (v t)) I t := by
      have h := (hf.2 (x t)).hasFDerivAt.comp_hasDerivWithinAt t hx'
      simpa only [gap, g, Function.comp_apply, ← inner_gradient_left (hf.2 (x t))] using
        h.sub_const (f z)
    have hE' : HasDerivWithinAt E _ I t :=
      (((hW'.mul hgap').add ((hA'.div_const 2).mul hy'.norm_sq)).add
        (hK'.mul (hy'.inner ℝ hv'))).add ((hθ'.div_const 2).mul hv'.norm_sq)
    refine ⟨_, hE', ?_⟩
    have hgt := hγ₀ t ht
    have hθ_nonneg : 0 ≤ θ t := Real.rpow_nonneg (Real.exp_pos _).le _
    have hW_nonneg : 0 ≤ W t := mul_nonneg hc₀.le (Real.rpow_nonneg (Real.exp_pos _).le _)
    have hgap_nonneg : 0 ≤ gap t := sub_nonneg.mpr (hz (x t))
    have hsupport := model_convex_gap f hf.1 hf.2 (x t) z
    change gap t ≤ inner ℝ (g t) (y t) at hsupport
    have hgap_term := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ W t * σ t from mul_nonneg hW_nonneg (mul_nonneg hk.le hgt))
      (sub_nonpos.mpr hsupport)
    have hdiss := mul_nonneg (mul_nonneg
      (show 0 ≤ 1 - 3 * r by linarith [hr.2]) (mul_nonneg hgt hW_nonneg)) hgap_nonneg
    have hanchor := mul_nonneg (mul_nonneg (mul_nonneg hθ_nonneg hk.le)
      (hcoeff t ht).2) (real_inner_self_nonneg (x := y t))
    simp only [inner_sub_right, real_inner_smul_right, ← real_inner_self_eq_norm_sq]
    rw [← real_inner_comm (y t) (g t), ← real_inner_comm (v t) (g t)]
    dsimp only [K, σ, k] at ⊢ hgap_term hanchor
    have hid : 2 * r + p₀ = 3 * r + q := by dsimp [q]; ring
    rw [hid]
    have hg_cancel := congrArg (fun s => s * inner ℝ (g t) (v t)) (hbW t)
    have hs_cancel := congrArg (fun s => s * ((1 + q) * γ t) *
      inner ℝ (g t) (y t)) (hbW t)
    dsimp only at hg_cancel hs_cancel
    nlinarith only [hgap_term, hdiss, hanchor, hg_cancel, hs_cancel]
  have hE_mono : AntitoneOn E I := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    · intro t ht
      obtain ⟨_, h, _⟩ := hE t ht
      exact h.continuousWithinAt
    · intro t ht
      obtain ⟨_, h, _⟩ := hE t (interior_subset ht)
      exact h.differentiableWithinAt.mono interior_subset
    · intro t ht
      have ht' := interior_subset ht
      obtain ⟨_, h, hle⟩ := hE t ht'
      rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht), h.derivWithin (hu t ht')]
      exact hle
  have hpoint (t : ℝ) (ht : t ∈ I) : W t * gap t ≤ E t := by
    have hθ_nonneg : 0 ≤ θ t := Real.rpow_nonneg (Real.exp_pos _).le _
    have hξ_nonneg : 0 ≤ ξ t := mul_nonneg hθ_nonneg (hcoeff t ht).1
    have hkin := mul_nonneg hθ_nonneg (sq_nonneg ‖v t + σ t • y t‖)
    have hpos := mul_nonneg hξ_nonneg (sq_nonneg ‖y t‖)
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right] at hkin hpos
    rw [← real_inner_comm (v t) (y t)] at hkin
    dsimp only [E, A, K]
    simp only [← real_inner_self_eq_norm_sq]
    nlinarith only [hkin, hpos]
  have hminimum : Optimization.minimumValue f = f z := by
    unfold Optimization.minimumValue
    apply IsLeast.csInf_eq
    refine ⟨⟨z, rfl⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hz w
  rw [HasRate, Asymptotics.isBigO_iff]
  refine ⟨E t₀ / c₀, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
  have hp : 0 < p t := Real.exp_pos _
  have hpow : 0 < p t ^ (2 * r + p₀) := Real.rpow_pos_of_pos hp _
  have hle := (hpoint t ht).trans (hE_mono Set.self_mem_Ici ht ht)
  change ‖f (x t) - Optimization.minimumValue f‖ ≤
    E t₀ / c₀ * ‖p t ^ (-(2 * r + p₀))‖
  rw [hminimum, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hz (x t))),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp _), Real.rpow_neg hp.le]
  rw [← div_eq_mul_inv, le_div_iff₀ hpow, le_div_iff₀ hc₀]
  dsimp only [W, gap] at hle
  linarith only [hle]

end AttouchBalhagChbaniRiahi2022
