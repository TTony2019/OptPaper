import Mathlib

open scoped BoundedContinuousFunction

theorem arzela_ascoli_compactness_criterion
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (T : ℝ) (_hT : 0 ≤ T)
    (K : Set H) (hK : IsCompact K) (F : Set (C(Set.Icc (0 : ℝ) T, H)))
    (hrange : ∀ f ∈ F, ∀ t, f t ∈ K)
    (hequicont : ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ f ∈ F, ∀ (s t : Set.Icc (0 : ℝ) T), |(s : ℝ) - (t : ℝ)| < delta →
        dist (f s) (f t) < eps) :
    IsCompact (closure F) := by
  letI : CompactSpace (Set.Icc (0 : ℝ) T) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) T) H
  let A : Set (Set.Icc (0 : ℝ) T →ᵇ H) := e '' F
  have hA_range : ∀ (g : Set.Icc (0 : ℝ) T →ᵇ H) (t : Set.Icc (0 : ℝ) T),
      g ∈ A → g t ∈ K := by
    intro g t hg
    rcases hg with ⟨f, hf, rfl⟩
    exact hrange f hf t
  have hA_uniform : UniformEquicontinuous ((↑) : A → Set.Icc (0 : ℝ) T → H) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro eps heps
    rcases hequicont eps heps with ⟨delta, hdelta_pos, hdelta⟩
    refine ⟨delta, hdelta_pos, ?_⟩
    intro s t hst a
    have hst' : |(s : ℝ) - (t : ℝ)| < delta := by
      simpa only [Real.dist_eq] using hst
    rcases a with ⟨g, f, hf, rfl⟩
    exact hdelta f hf s t hst'
  have hA_eqcont : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) T → H) :=
    hA_uniform.equicontinuous
  have hcompactA : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli K hK A hA_range hA_eqcont
  have hclosure : e.toHomeomorph '' closure F = closure A := by
    simpa [A] using e.toHomeomorph.image_closure F
  rw [← e.toHomeomorph.isCompact_image, hclosure]
  exact hcompactA
