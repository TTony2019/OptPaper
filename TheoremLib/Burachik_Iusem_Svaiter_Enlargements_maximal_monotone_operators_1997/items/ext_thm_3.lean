import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_10

private theorem psd_mulVec_eq_zero_of_quad_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = A)
    (hpsdA : ∀ q : Fin n → ℝ, 0 ≤ dotProduct q (A.mulVec q))
  {q : Fin n → ℝ} (hq : dotProduct q (A.mulVec q) = 0) : A.mulVec q = 0 := by
  have hherm : A.IsHermitian := by
    simpa [Matrix.IsHermitian] using hA
  have hpos : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm (by
    simpa using hpsdA)
  exact (hpos.dotProduct_mulVec_zero_iff q).mp (by simpa using hq)

private theorem jacobian_mulVec_eq_zero_of_symmPart_mulVec_eq_zero {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hpsd : ∀ x v, 0 ≤ dotProduct v ((J x + (J x).transpose).mulVec v))
    (hrank : ∀ x, (J x + (J x).transpose).rank = (J x).rank)
    (a : EuclideanSpace ℝ (Fin n)) {q : Fin n → ℝ} :
    (J a + (J a).transpose).mulVec q = 0 → (J a).mulVec q = 0 := by
  intro hq
  let A := J a
  let S := A + A.transpose
  have hAS : LinearMap.ker A.mulVecLin ≤ LinearMap.ker S.mulVecLin := by
    intro z hz
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    apply psd_mulVec_eq_zero_of_quad_eq_zero S (by simp [S, add_comm]) (hpsd a)
    change dotProduct z ((A + A.transpose).mulVec z) = 0
    have hz' : A.mulVec z = 0 := by simpa [A] using hz
    calc
      dotProduct z ((A + A.transpose).mulVec z) =
          dotProduct z (A.mulVec z) + dotProduct z (A.transpose.mulVec z) := by
            rw [Matrix.add_mulVec, dotProduct_add]
      _ = 0 + dotProduct z (Matrix.vecMul z A) := by
        rw [hz', Matrix.mulVec_transpose]
        simp
      _ = 0 := by
        rw [dotProduct_comm z (Matrix.vecMul z A), ← Matrix.dotProduct_mulVec, hz']
        simp
  have hdim : Module.finrank ℝ (LinearMap.ker A.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker S.mulVecLin) := by
    have hr : S.rank = A.rank := by simpa [A, S] using hrank a
    dsimp [Matrix.rank] at hr
    have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hS := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
    omega
  have hker : LinearMap.ker A.mulVecLin = LinearMap.ker S.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hAS hdim
  have : q ∈ LinearMap.ker S.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    simpa [A, S] using hq
  have : q ∈ LinearMap.ker A.mulVecLin := hker.symm ▸ this
  simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using this

private theorem inner_equiv_symm_eq_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm u)
      ((EuclideanSpace.equiv (Fin n) ℝ).symm v) = dotProduct u v := by
  change dotProduct v (star u) = dotProduct u v
  simp [dotProduct, mul_comm]

private theorem dotProduct_symmPart_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    dotProduct q ((A + A.transpose).mulVec q) = 2 * dotProduct q (A.mulVec q) := by
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_transpose]
  rw [dotProduct_comm q (Matrix.vecMul q A), ← Matrix.dotProduct_mulVec]
  ring

private theorem segment_pairing_deriv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hT : Differentiable ℝ T)
    (hJ : ∀ x v, (EuclideanSpace.equiv (Fin n) ℝ).symm ((J x).mulVec v) =
      fderiv ℝ T x ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    deriv (fun s : ℝ => inner ℝ (T (y + s • (x - y))) (x - y)) t =
      dotProduct ((EuclideanSpace.equiv (Fin n) ℝ) (x - y))
        ((J (y + t • (x - y))).mulVec ((EuclideanSpace.equiv (Fin n) ℝ) (x - y))) := by
  let d := x - y
  let dc := (EuclideanSpace.equiv (Fin n) ℝ) d
  have hseg : HasDerivAt (fun s : ℝ => y + s • d) d t := by
    convert (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const d) using 1 <;> simp
  have hcomp := (hT (y + t • d)).hasFDerivAt.comp_hasDerivAt t hseg
  have hinter := hcomp.inner ℝ (hasDerivAt_const t d)
  have hd : deriv (fun s : ℝ => inner ℝ (T (y + s • d)) d) t =
      inner ℝ (fderiv ℝ T (y + t • d) d) d := by
    simpa [Function.comp_def, inner_zero_right] using hinter.deriv
  have hdcoord : fderiv ℝ T (y + t • d) d =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ((J (y + t • d)).mulVec dc) := by
    simpa [dc] using (hJ (y + t • d) dc).symm
  have hdc : (EuclideanSpace.equiv (Fin n) ℝ).symm dc = d := by simp [dc]
  rw [show x - y = d by rfl, hd, hdcoord]
  calc
    inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm ((J (y + t • d)).mulVec dc)) d =
        inner ℝ ((EuclideanSpace.equiv (Fin n) ℝ).symm ((J (y + t • d)).mulVec dc))
          ((EuclideanSpace.equiv (Fin n) ℝ).symm dc) := by rw [hdc]
    _ = dotProduct ((J (y + t • d)).mulVec dc) dc :=
      inner_equiv_symm_eq_dotProduct _ _
    _ = dotProduct dc ((J (y + t • d)).mulVec dc) := dotProduct_comm _ _

private theorem eq_endpoints_of_fderiv_segment_eq_zero {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : Differentiable ℝ F) {x y : EuclideanSpace ℝ (Fin n)}
    (hdir : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ F (y + t • (x - y)) (x - y) = 0) : F x = F y := by
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  funext i
  let φ : ℝ → ℝ := fun t => (EuclideanSpace.equiv (Fin n) ℝ (F (y + t • (x - y)))) i
  have hφ : Differentiable ℝ φ := by
    dsimp [φ]
    fun_prop
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv φ t = 0 := by
    intro t ht
    have hseg : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) t := by
      convert (hasDerivAt_const t y).add ((hasDerivAt_id t).smul_const (x - y)) using 1 <;> simp
    have hcomp := (hF (y + t • (x - y))).hasFDerivAt.comp_hasDerivAt t hseg
    have hcoord := (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t hcomp
    have hi := (hasDerivAt_pi.mp hcoord) i
    simpa [φ, hdir t ht] using hi.deriv
  have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact hφ.continuous.continuousOn
    · exact hφ.differentiableOn
    · rw [interior_Icc]
      intro t ht
      simp [hderiv t ht]
  have hnegmono : MonotoneOn (fun t => - φ t) (Set.Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact hφ.neg.continuous.continuousOn
    · exact hφ.neg.differentiableOn
    · rw [interior_Icc]
      intro t ht
      simp [hderiv t ht]
  have h01 := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  have h10 := hnegmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  dsimp [φ] at h01 h10
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h01 h10
  change (F x).ofLp i = (F y).ofLp i
  linarith

private theorem segment_pairing_monotone {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hT : Differentiable ℝ T)
    (hJ : ∀ x v, (EuclideanSpace.equiv (Fin n) ℝ).symm ((J x).mulVec v) =
      fderiv ℝ T x ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
    (hpsd : ∀ x v, 0 ≤ dotProduct v ((J x + (J x).transpose).mulVec v))
    (x y : EuclideanSpace ℝ (Fin n)) :
    MonotoneOn (fun t : ℝ => inner ℝ (T (y + t • (x - y))) (x - y)) (Set.Icc 0 1) := by
  let d := x - y
  let dc := (EuclideanSpace.equiv (Fin n) ℝ) d
  let g : ℝ → ℝ := fun t => inner ℝ (T (y + t • d)) d
  have hgdiff : Differentiable ℝ g := by
    apply Differentiable.inner
    · apply hT.comp
      dsimp [d]
      fun_prop
    · fun_prop
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · exact hgdiff.continuous.continuousOn
  · exact hgdiff.differentiableOn
  · rw [interior_Icc]
    intro t ht
    rw [show (fun s : ℝ => inner ℝ (T (y + s • (x - y))) (x - y)) = g by rfl]
    rw [segment_pairing_deriv T J hT hJ x y t]
    have hquad := hpsd (y + t • d) dc
    rw [dotProduct_symmPart_mulVec (J (y + t • d)) dc] at hquad
    have heq : dotProduct dc ((J (y + t • d)).mulVec dc) =
        (1 / 2 : ℝ) * (2 * dotProduct dc ((J (y + t • d)).mulVec dc)) := by ring
    rw [heq]
    exact mul_nonneg (by norm_num) hquad

/-- External Jacobian criterion for paramonotonicity; a proof blueprint is available in the references. -/
theorem jacobian_paramonotonicity_criterion_external {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hT : Differentiable ℝ T)
    (hJ : ∀ x v, (EuclideanSpace.equiv (Fin n) ℝ).symm ((J x).mulVec v) =
      fderiv ℝ T x ((EuclideanSpace.equiv (Fin n) ℝ).symm v))
    (hpsd : ∀ x v, 0 ≤ dotProduct v ((J x + (J x).transpose).mulVec v))
    (hrank : ∀ x, (J x + (J x).transpose).rank = (J x).rank) :
    IsParamonotone (fun x ↦ {T x}) := by
  have hpair : ∀ x y : EuclideanSpace ℝ (Fin n),
      0 ≤ inner ℝ (T x - T y) (x - y) := by
    intro x y
    have hmono := segment_pairing_monotone T J hT hJ hpsd x y
    have h01 := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    rw [inner_sub_left]
    apply sub_nonneg.mpr
    simpa using h01
  constructor
  · rintro x y u hu v hv
    rw [Set.mem_singleton_iff] at hu hv
    subst u
    subst v
    exact hpair x y
  · rintro x y u v hu hv hzero
    rw [Set.mem_singleton_iff] at hu hv
    subst u
    subst v
    let d := x - y
    let dc := (EuclideanSpace.equiv (Fin n) ℝ) d
    let g : ℝ → ℝ := fun t => inner ℝ (T (y + t • d)) d
    have hmono : MonotoneOn g (Set.Icc 0 1) := segment_pairing_monotone T J hT hJ hpsd x y
    have hgends : g 0 = g 1 := by
      apply sub_eq_zero.mp
      dsimp [g, d]
      rw [zero_smul, add_zero, one_smul, add_sub_cancel, ← inner_sub_left]
      calc
        inner ℝ (T y - T x) (x - y) = - inner ℝ (T x - T y) (x - y) := by
          rw [← inner_neg_left]
          congr 1
          abel
        _ = 0 := by rw [hzero, neg_zero]
    have hgconst : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s = g 0 := by
      intro s hs
      apply le_antisymm
      · rw [hgends]
        exact hmono hs (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) hs.2
      · exact hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) hs hs.1
    have hJzero : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (J (y + t • d)).mulVec dc = 0 := by
      intro t ht
      have hmax : IsLocalMax g t := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [hgconst s ⟨le_of_lt hs.1, le_of_lt hs.2⟩,
          hgconst t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
      have hderiv0 : deriv g t = 0 := hmax.deriv_eq_zero
      have hdot : dotProduct dc ((J (y + t • d)).mulVec dc) = 0 := by
        rw [← segment_pairing_deriv T J hT hJ x y t]
        exact hderiv0
      have hquad : dotProduct dc (((J (y + t • d) + (J (y + t • d)).transpose).mulVec dc)) = 0 := by
        rw [dotProduct_symmPart_mulVec, hdot]
        norm_num
      have hsymm : (J (y + t • d) + (J (y + t • d)).transpose).transpose =
          J (y + t • d) + (J (y + t • d)).transpose := by
        simp [add_comm]
      have hszero := psd_mulVec_eq_zero_of_quad_eq_zero
        (J (y + t • d) + (J (y + t • d)).transpose) hsymm (hpsd (y + t • d)) hquad
      exact jacobian_mulVec_eq_zero_of_symmPart_mulVec_eq_zero J hpsd hrank (y + t • d) hszero
    have hdir : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        fderiv ℝ T (y + t • (x - y)) (x - y) = 0 := by
      intro t ht
      change fderiv ℝ T (y + t • d) d = 0
      have hdc : (EuclideanSpace.equiv (Fin n) ℝ).symm dc = d := by
        simp [dc]
      rw [← hdc]
      simpa [hJzero t ht] using (hJ (y + t • d) dc).symm
    have hxy : T x = T y := eq_endpoints_of_fderiv_segment_eq_zero hT hdir
    exact ⟨Set.mem_singleton_iff.mpr hxy, Set.mem_singleton_iff.mpr hxy.symm⟩
