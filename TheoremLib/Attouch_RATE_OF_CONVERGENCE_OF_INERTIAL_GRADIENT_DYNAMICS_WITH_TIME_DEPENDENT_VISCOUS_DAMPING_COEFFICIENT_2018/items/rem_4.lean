import TheoremLib.Attouch_RATE_OF_CONVERGENCE_OF_INERTIAL_GRADIENT_DYNAMICS_WITH_TIME_DEPENDENT_VISCOUS_DAMPING_COEFFICIENT_2018.items.def_5
import Mathlib

open Filter Topology

/-- Monotonicity on the damping domain controls the ordinary derivative at interior points. -/
lemma damping_deriv_nonpos_of_antitoneOn_Ici {γ : ℝ → ℝ} {t₀ u : ℝ}
    (hmono : AntitoneOn γ (Set.Ici t₀)) (hu : t₀ < u) : deriv γ u ≤ 0 := by
  have hwithin : derivWithin γ (Set.Ici t₀) u ≤ 0 := hmono.derivWithin_nonpos
  rwa [derivWithin_of_mem_nhds (Ici_mem_nhds hu)] at hwithin

/-- Remark 4: equality in `(H_{γ,r})` yields the reciprocal-time damping law. -/
theorem damping_tail_contDiffAt {γ : ℝ → ℝ} {n : ℕ∞} {A t : ℝ}
    (hregular : ContDiffOn ℝ n γ (Set.Ici A)) (ht : A < t) :
    ContDiffAt ℝ n γ t :=
  hregular.contDiffAt (Ici_mem_nhds ht)

/-- On a positive tail, the equality case of `(H_{γ,r})` has positive second derivative. -/
theorem damping_tail_second_deriv_pos {γ : ℝ → ℝ} {r t₀ A t : ℝ}
    (hr : 0 < r) (hpos : ∀ u, t₀ ≤ u → 0 < γ u)
    (hA : t₀ ≤ A) (hode : ∀ u, A ≤ u → deriv (deriv γ) u = 2 * r ^ 2 * γ u ^ 3)
    (ht : A < t) :
    0 < deriv (deriv γ) t := by
  have hγ : 0 < γ t := hpos t (hA.trans ht.le)
  rw [hode t ht.le]
  positivity

/-- A `C²` tail supplies the ordinary derivative of its first derivative at interior points. -/
theorem damping_tail_deriv_hasDerivAt {γ : ℝ → ℝ} {A t : ℝ}
    (hregular : ContDiffOn ℝ 2 γ (Set.Ici A)) (ht : A < t) :
    HasDerivAt (deriv γ) (deriv (deriv γ) t) t := by
  have hC : ContDiffAt ℝ 2 γ t := damping_tail_contDiffAt hregular ht
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ γ) t :=
    hC.fderiv_right (by norm_num)
  have happ : ContDiffAt ℝ 1 (fun x => fderiv ℝ γ x 1) t :=
    hfd.clm_apply contDiffAt_const
  simpa only [fderiv_apply_one_eq_deriv] using
    (happ.differentiableAt (by norm_num)).hasDerivAt

/-- Integrating the first-order equality on a positive smooth tail gives the reciprocal law. -/
theorem eventual_reciprocal_of_deriv_eq_neg_mul_sq (γ : ℝ → ℝ) (r A : ℝ)
    (hpos : ∀ t, A ≤ t → 0 < γ t)
    (hC1 : ContDiffOn ℝ 1 γ (Set.Ici A))
    (hfirst : ∀ t, A < t → deriv γ t = -r * (γ t)^2) :
    ∃ B c, ∀ t, B ≤ t → γ t = 1 / (r * t + c) := by
  let B : ℝ := A + 1
  let c : ℝ := (γ B)⁻¹ - r * B
  have hB : A < B := by dsimp [B]; linarith
  refine ⟨B, c, ?_⟩
  intro t ht
  have htA : A < t := hB.trans_le ht
  have hγB : γ B ≠ 0 := ne_of_gt (hpos B hB.le)
  have hγt : γ t ≠ 0 := ne_of_gt (hpos t htA.le)
  have hderiv : ∀ u, A < u → HasDerivAt γ (deriv γ u) u := by
    intro u hu
    exact ((damping_tail_contDiffAt hC1 hu).differentiableAt (by norm_num)).hasDerivAt
  have hzero : ∀ u, u ∈ Set.Ioi A →
      deriv (fun x => (γ x)⁻¹ - r * x) u = 0 := by
    intro u hu
    have hγu : γ u ≠ 0 := ne_of_gt (hpos u hu.le)
    have hinv := (hderiv u hu).inv hγu
    have hlin := (hasDerivAt_id u).const_mul r
    have hz := hinv.sub hlin
    change deriv (γ⁻¹ - fun x => r * id x) u = 0
    rw [hz.deriv]
    rw [hfirst u hu]
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ (fun x => (γ x)⁻¹ - r * x) (Set.Ioi A) := by
    intro u hu
    exact (hderiv u hu).inv (ne_of_gt (hpos u hu.le)) |>.sub
      ((hasDerivAt_id u).const_mul r) |>.differentiableAt.differentiableWithinAt
  have hconst := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hdiff hzero
    hB htA
  change γ t = 1 / (r * t + ((γ B)⁻¹ - r * B))
  have hq : (γ t)⁻¹ = r * t + ((γ B)⁻¹ - r * B) := by linarith
  rw [← hq]
  field_simp

/-- A positive antitone solution of the equality ODE tends to zero on its tail. -/
private theorem damping_tendsto_zero_of_tail_eq (γ : ℝ → ℝ) (r t₀ A : ℝ)
    (hr : 0 < r) (hpos : ∀ u, t₀ ≤ u → 0 < γ u)
    (hmono : AntitoneOn γ (Set.Ici t₀))
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici A)) (ht₀A : t₀ ≤ A)
    (hode : ∀ u, A ≤ u → deriv (deriv γ) u = 2 * r ^ 2 * γ u ^ 3) :
    Tendsto γ Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  by_contra h
  push Not at h
  let C : ℝ := A + 1
  let d : ℝ := 2 * r ^ 2 * ε ^ 3
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hlower : ∀ u, C ≤ u → ε ≤ γ u := by
    intro u hu
    obtain ⟨v, huv, hv⟩ := h (max C u)
    have hCv : C ≤ v := le_trans (le_max_left _ _) huv
    have huv' : u ≤ v := le_trans (le_max_right _ _) huv
    have hvpos : 0 < γ v := hpos v (ht₀A.trans (by dsimp [C] at hCv; linarith))
    rw [Real.dist_eq] at hv
    have hvg : ε ≤ γ v := by simpa [abs_of_pos hvpos] using hv
    have hu₀ : t₀ ≤ u := ht₀A.trans (by dsimp [C] at hu; linarith)
    exact hvg.trans (hmono hu₀ (hu₀.trans huv') huv')
  have hdd : ∀ u, C ≤ u → d ≤ deriv (deriv γ) u := by
    intro u hu
    have hcube : ε ^ 3 ≤ γ u ^ 3 :=
      pow_le_pow_left₀ hε.le (hlower u hu) 3
    have hcoef : 0 ≤ 2 * r ^ 2 := by positivity
    rw [hode u (by dsimp [C] at hu; linarith)]
    exact mul_le_mul_of_nonneg_left hcube hcoef
  have hderivreg : ContDiffOn ℝ 1 (deriv γ) (Set.Ioi A) := by
    apply (hreg.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi
    norm_num
  have hqmono : MonotoneOn (fun x : ℝ => deriv γ x - d * x) (Set.Ici C) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici C)
    · apply ContinuousOn.sub
      · exact hderivreg.continuousOn.mono (fun x hx => by
          change C ≤ x at hx
          exact lt_of_lt_of_le (by dsimp [C]; linarith) hx)
      · exact continuousOn_const.mul continuousOn_id
    · intro x hx
      have hxA : A < x := by
        rw [interior_Ici, Set.mem_Ioi] at hx
        dsimp [C] at hx
        linarith
      have hdx : DifferentiableAt ℝ (deriv γ) x :=
        (hderivreg.differentiableOn one_ne_zero x hxA).differentiableAt
          (isOpen_Ioi.mem_nhds hxA)
      exact (hdx.sub (differentiableAt_id.const_mul d)).differentiableWithinAt
    · intro x hx
      have hxC : C ≤ x := by
        rw [interior_Ici, Set.mem_Ioi] at hx
        linarith
      have hdx : DifferentiableAt ℝ (deriv γ) x := by
        have hx' : A < x := by dsimp [C] at hxC; linarith
        exact (hderivreg.differentiableOn one_ne_zero x hx').differentiableAt
          (isOpen_Ioi.mem_nhds hx')
      have hderivq : deriv (fun y : ℝ => deriv γ y - d * y) x = deriv (deriv γ) x - d := by
        have hcx : DifferentiableAt ℝ (fun y : ℝ => d * y) x := by fun_prop
        calc
          deriv (fun y : ℝ => deriv γ y - d * y) x =
              deriv (deriv γ) x - deriv (fun y : ℝ => d * y) x := by
                simpa only using (deriv_sub hdx hcx)
          _ = deriv (deriv γ) x - d := by
            rw [show deriv (fun y : ℝ => d * y) x = d by
              simpa using (hasDerivAt_id x).const_mul d |>.deriv]
      rw [hderivq]
      exact sub_nonneg.mpr (hdd x hxC)
  let U : ℝ := C + (|deriv γ C| / d + 1)
  have hUC : C ≤ U := by
    dsimp [U]
    have : 0 ≤ |deriv γ C| / d + 1 := by positivity
    linarith
  have hqU := hqmono (show C ∈ Set.Ici C by simp) hUC hUC
  have hderivpos : 0 < deriv γ U := by
    have hmul : d * (U - C) = |deriv γ C| + d := by
      dsimp [U]
      field_simp [ne_of_gt hd]
      ring
    have hcalc : 0 < deriv γ C + d * (U - C) := by
      rw [hmul]
      nlinarith [neg_le_abs (deriv γ C)]
    change deriv γ C - d * C ≤ deriv γ U - d * U at hqU
    linarith
  have ht₀U : t₀ < U := by
    have hAC : A < C := by dsimp [C]; linarith
    exact lt_of_le_of_lt ht₀A (hAC.trans_le hUC)
  exact (not_lt_of_ge (damping_deriv_nonpos_of_antitoneOn_Ici hmono ht₀U)) hderivpos

private theorem damping_energy_tail_constant (γ : ℝ → ℝ) (r A : ℝ)
    (hreg : ContDiffOn ℝ 2 γ (Set.Ici A))
    (hode : ∀ u, A ≤ u → deriv (deriv γ) u = 2 * r ^ 2 * γ u ^ 3) :
    ∃ K : ℝ, ∀ u, A < u → deriv γ u ^ 2 - r ^ 2 * γ u ^ 4 = K := by
  let E : ℝ → ℝ := fun u => deriv γ u ^ 2 - r ^ 2 * γ u ^ 4
  have hEderiv : ∀ u, u ∈ Set.Ioi A → deriv E u = 0 := by
    intro u hu
    have hγ := ((damping_tail_contDiffAt hreg hu).differentiableAt (by norm_num)).hasDerivAt
    have hγ' := damping_tail_deriv_hasDerivAt hreg hu
    have hE : HasDerivAt E
        (2 * deriv γ u * deriv (deriv γ) u - r ^ 2 * (4 * γ u ^ 3 * deriv γ u)) u := by
      dsimp [E]
      convert (hγ'.pow 2).sub ((hγ.pow 4).const_mul (r ^ 2)) using 1 ; ring
    rw [hE.deriv, hode u hu.le]
    ring
  have hEdiff : DifferentiableOn ℝ E (Set.Ioi A) := by
    intro u hu
    have hγ := ((damping_tail_contDiffAt hreg hu).differentiableAt (by norm_num)).hasDerivAt
    have hγ' := damping_tail_deriv_hasDerivAt hreg hu
    exact ((hγ'.pow 2).sub ((hγ.pow 4).const_mul (r ^ 2))).differentiableAt.differentiableWithinAt
  let B : ℝ := A + 1
  refine ⟨E B, ?_⟩
  intro u hu
  exact IsOpen.is_const_of_deriv_eq_zero isOpen_Ioi isPreconnected_Ioi hEdiff hEderiv
    hu (show B ∈ Set.Ioi A by
      change A < A + 1
      linarith)

/-- Remark 4: equality in `(H_{γ,r})` yields the reciprocal-time damping law. -/
theorem damping_equality_eventually_reciprocal (γ : ℝ → ℝ) (r t₀ : ℝ)
    (hr : 0 < r) (hr_upper : r ≤ 1 / 3) (hpos : ∀ t, t₀ ≤ t → 0 < γ t)
    (hmono : AntitoneOn γ (Set.Ici t₀))
    (hregular : ContDiffOn ℝ 2 γ (Set.Ici t₀))
    (heq : ∃ T, ∀ t, T ≤ t → deriv (deriv γ) t = 2 * r ^ 2 * γ t ^ 3) :
    ∃ T c, ∀ t, T ≤ t → γ t = 1 / (r * t + c) := by
  rcases heq with ⟨Teq, hode⟩
  let A : ℝ := max t₀ Teq + 1
  have ht₀A : t₀ ≤ A := by dsimp [A]; linarith [le_max_left t₀ Teq]
  have hTeqA : Teq ≤ A := by dsimp [A]; linarith [le_max_right t₀ Teq]
  have hApos : ∀ u, A ≤ u → 0 < γ u := fun u hu => hpos u (ht₀A.trans hu)
  have hAeq : ∀ u, A ≤ u → deriv (deriv γ) u = 2 * r ^ 2 * γ u ^ 3 :=
    fun u hu => hode u (hTeqA.trans hu)
  have hregA : ContDiffOn ℝ 2 γ (Set.Ici A) :=
    hregular.mono (fun u hu => ht₀A.trans hu)
  have hlim := damping_tendsto_zero_of_tail_eq γ r t₀ A hr hpos hmono hregA ht₀A hAeq
  obtain ⟨K, hK⟩ := damping_energy_tail_constant γ r A hregA hAeq
  have hKnonneg : 0 ≤ K := by
    by_contra hn
    have hKn : K < 0 := lt_of_not_ge hn
    have hpow : Tendsto (fun u : ℝ => r ^ 2 * γ u ^ 4) Filter.atTop (nhds 0) :=
      by simpa using ((hlim.pow 4).const_mul (r ^ 2))
    obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.1 hpow) (-K) (by linarith)
    let u : ℝ := max B (A + 1)
    have huB : B ≤ u := le_max_left _ _
    have huA : A < u := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hs : 0 ≤ deriv γ u ^ 2 := sq_nonneg _
    have hsmall := hB u huB
    rw [Real.dist_eq] at hsmall
    have hval := hK u huA
    nlinarith [abs_lt.mp hsmall |>.2]
  have hKnonpos : K ≤ 0 := by
    by_contra hn
    have hKp : 0 < K := lt_of_not_ge hn
    let δ : ℝ := Real.sqrt K
    have hδ : 0 < δ := Real.sqrt_pos.2 hKp
    have hδsq : δ ^ 2 = K := by dsimp [δ]; rw [Real.sq_sqrt (le_of_lt hKp)]
    let B : ℝ := A + 1
    have hderivbound : ∀ u, B ≤ u → deriv γ u ≤ -δ := by
      intro u hu
      have huA : A < u := by dsimp [B] at hu; linarith
      have hnonpos : deriv γ u ≤ 0 :=
        damping_deriv_nonpos_of_antitoneOn_Ici hmono (lt_of_le_of_lt ht₀A huA)
      have henergy := hK u huA
      have hfour : 0 ≤ r ^ 2 * γ u ^ 4 := mul_nonneg (sq_nonneg r) (pow_nonneg (hApos u (by linarith)).le 4)
      nlinarith [sq_nonneg (deriv γ u + δ), sq_nonneg (deriv γ u - δ)]
    have hpmono : AntitoneOn (fun u : ℝ => γ u + δ * u) (Set.Ici B) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici B)
      · apply ContinuousOn.add
        · exact hregA.continuousOn.mono (fun x hx => by
            change B ≤ x at hx
            exact (show A ≤ B by dsimp [B]; linarith).trans hx)
        · exact continuousOn_const.mul continuousOn_id
      · intro x hx
        have hxB : B < x := by simpa only [interior_Ici, Set.mem_Ioi] using hx
        have hxA : A < x := by dsimp [B] at hxB; linarith
        exact (((damping_tail_contDiffAt hregA hxA).differentiableAt (by norm_num)).hasDerivAt.add
          ((hasDerivAt_id x).const_mul δ)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hxB : B ≤ x := by rw [interior_Ici, Set.mem_Ioi] at hx; linarith
        have hxA : A < x := by dsimp [B] at hxB; linarith
        rw [show deriv (fun u : ℝ => γ u + δ * u) x = deriv γ x + δ by
          simpa using (((damping_tail_contDiffAt hregA hxA).differentiableAt (by norm_num)).hasDerivAt.add
            ((hasDerivAt_id x).const_mul δ)).deriv]
        linarith [hderivbound x hxB]
    let U : ℝ := B + γ B / δ + 1
    have hBA : A ≤ B := by dsimp [B]; linarith
    have hγB : 0 < γ B := hApos B hBA
    have hUB : B ≤ U := by
      dsimp [U]
      have : 0 ≤ γ B / δ + 1 := by positivity
      linarith
    have hanti := hpmono (by simp) hUB hUB
    have hmul : δ * (U - B) = γ B + δ := by
      dsimp [U]
      field_simp [ne_of_gt hδ]
      ring
    have hneg : γ U < 0 := by
      change γ U + δ * U ≤ γ B + δ * B at hanti
      rw [show δ * U = δ * B + δ * (U - B) by ring, hmul] at hanti
      linarith
    have hUA : A ≤ U := hBA.trans hUB
    exact (not_lt_of_ge (le_of_lt (hApos U hUA))) hneg
  have hKzero : K = 0 := le_antisymm hKnonpos hKnonneg
  have hfirst : ∀ u, A < u → deriv γ u = -r * (γ u) ^ 2 := by
    intro u hu
    have henergy := hK u hu
    have hnonpos : deriv γ u ≤ 0 :=
      damping_deriv_nonpos_of_antitoneOn_Ici hmono (lt_of_le_of_lt ht₀A hu)
    have hγu : 0 < γ u := hApos u hu.le
    have hbase : 0 < r * (γ u) ^ 2 := by positivity
    have hsquares : deriv γ u ^ 2 = (r * (γ u) ^ 2) ^ 2 := by
      rw [hKzero] at henergy
      nlinarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsquares with h | h
    · exfalso
      nlinarith
    · simpa [mul_assoc] using h
  have hC1 : ContDiffOn ℝ 1 γ (Set.Ici A) := hregA.of_le (by norm_num)
  exact eventual_reciprocal_of_deriv_eq_neg_mul_sq γ r A hApos hC1 hfirst
