import TheoremLib.Attouch_Finite_convergence_of_proximal_gradient_inertial_algorithms_with_dry_friction_damping_2019.items.ext_def_1
import Mathlib

open scoped InnerProductSpace

open ERealFunction

namespace Attouch2019

/-- Strong-strong closedness of the graph of a proper lower semicontinuous
convex function's subdifferential. -/
theorem convexSubdifferential_closed_graph_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : H → EReal) (hproper : IsProper u)
    (hlsc : LowerSemicontinuous u) (_hconv : IsConvex u) :
    IsClosed {xp : H × H | xp.2 ∈ subdifferential u xp.1} := by
  have hepi := (lowerSemicontinuous_iff_isClosed_epigraph u).mp hlsc
  change IsClosed {xp : H × H | ∀ y : H,
    (⟪y - xp.1, xp.2⟫_ℝ : EReal) + u xp.1 ≤ u y}
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro y
  by_cases hy : u y = ⊤
  · simp [hy]
  · have hy_finite := EReal.coe_toReal hy (hproper.1 y)
    let q : H × H → ℝ := fun xp => (u y).toReal - ⟪y - xp.1, xp.2⟫_ℝ
    have hq : Continuous q :=
      continuous_const.sub ((continuous_const.sub continuous_fst).inner continuous_snd)
    have hset : {xp : H × H | (⟪y - xp.1, xp.2⟫_ℝ : EReal) + u xp.1 ≤ u y} =
        (fun xp : H × H => (xp.1, q xp)) ⁻¹' epigraph u := by
      ext xp
      change (⟪y - xp.1, xp.2⟫_ℝ : EReal) + u xp.1 ≤ u y ↔
        u xp.1 ≤ (((u y).toReal - ⟪y - xp.1, xp.2⟫_ℝ : ℝ) : EReal)
      rw [EReal.coe_sub, hy_finite, add_comm]
      exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).symm
    rw [hset]
    exact hepi.preimage (continuous_fst.prodMk hq)

/-- Real-valued version for callers using lower semicontinuity into `ℝ`. -/
theorem convexSubdifferential_closed_graph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u : H → ℝ) (_hproper : ∃ x, u x = u x)
    (hlsc : LowerSemicontinuous u) (_hconv : ConvexOn ℝ Set.univ u) :
    IsClosed {xp : H × H | xp.2 ∈ subdifferential u xp.1} := by
  change IsClosed {xp : H × H | ∀ y : H,
    (⟪y - xp.1, xp.2⟫_ℝ : EReal) + (u xp.1 : EReal) ≤ (u y : EReal)}
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro y
  let q : H × H → ℝ := fun xp => u xp.1 + ⟪y - xp.1, xp.2⟫_ℝ
  have hq_lsc : LowerSemicontinuous q := by
    apply LowerSemicontinuous.add
    · simpa [q, Function.comp_def] using
        hlsc.comp (continuous_fst : Continuous (Prod.fst : H × H → H))
    · exact
        (((continuous_const.sub continuous_fst : Continuous fun xp : H × H => y - xp.1).inner
          (continuous_snd : Continuous (Prod.snd : H × H → H))).lowerSemicontinuous)
  have hseteq :
      {xp : H × H | (⟪y - xp.1, xp.2⟫_ℝ : EReal) + (u xp.1 : EReal) ≤ (u y : EReal)} =
        {xp : H × H | q xp ≤ u y} := by
    ext xp
    norm_cast
    simp [q, add_comm]
  rw [hseteq]
  simpa [q] using hq_lsc.isClosed_preimage (u y)

end Attouch2019
