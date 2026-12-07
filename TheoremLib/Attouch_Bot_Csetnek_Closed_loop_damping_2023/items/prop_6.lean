import Mathlib

/-- Equivalence of the second-order inclusion and the first-order system with auxiliary path u. -/
theorem adige_vgh_first_order_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (x v : ℝ → H) (f : H → ℝ) (gradf : H → H) (hessf : H → H →L[ℝ] H)
    (φ : H → EReal) (β : ℝ) (I : Set ℝ)
    (hgradf : ∀ y, HasGradientAt f (gradf y) y)
    (hhessf : ∀ y, HasFDerivAt gradf (hessf y) y)
    (hvelocity : ∀ t, HasDerivAt x (v t) t)
    (hacceleration : Differentiable ℝ v) :
    (∀ t ∈ I,
      let q := v t + β • gradf (x t)
      ∃ w : H, φ q ≠ ⊥ ∧ φ q ≠ ⊤ ∧
        (∀ y : H, (inner ℝ (y - q) w : EReal) + φ q ≤ φ y) ∧
        deriv v t + w + β • hessf (x t) (v t) + gradf (x t) = 0) ↔
    (∃ u : ℝ → H, (∀ t, v t + β • gradf (x t) - u t = 0) ∧
      ∀ t ∈ I, ∃ udot w, HasDerivAt u udot t ∧ φ (u t) ≠ ⊥ ∧ φ (u t) ≠ ⊤ ∧
        (∀ y : H, (inner ℝ (y - u t) w : EReal) + φ (u t) ≤ φ y) ∧
        udot + w + gradf (x t) = 0) := by
  let u₀ : ℝ → H := fun t ↦ v t + β • gradf (x t)
  have hu₀ (t : ℝ) :
      HasDerivAt u₀ (deriv v t + β • hessf (x t) (v t)) t :=
    (hacceleration t).hasDerivAt.add
      (((hhessf (x t)).comp_hasDerivAt t (hvelocity t)).const_smul β)
  constructor
  · intro hsecond
    refine ⟨u₀, fun t ↦ sub_self _, ?_⟩
    intro t ht
    obtain ⟨w, hbot, htop, hw, heq⟩ := hsecond t ht
    exact ⟨_, w, hu₀ t, hbot, htop, hw,
      by simpa [add_assoc, add_left_comm, add_comm] using heq⟩
  · rintro ⟨u, hrelation, hfirst⟩
    have hu : u = u₀ := funext fun t ↦ (sub_eq_zero.mp (hrelation t)).symm
    subst u
    intro t ht
    obtain ⟨udot, w, hudot, hbot, htop, hw, heq⟩ := hfirst t ht
    rw [hudot.unique (hu₀ t)] at heq
    exact ⟨w, hbot, htop, hw, by simpa [add_assoc, add_left_comm, add_comm] using heq⟩
