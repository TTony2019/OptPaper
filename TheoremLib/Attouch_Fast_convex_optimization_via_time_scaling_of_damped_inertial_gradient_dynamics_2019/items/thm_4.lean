import Mathlib
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_lem_1
import TheoremLib.Attouch_Fast_convex_optimization_via_time_scaling_of_damped_inertial_gradient_dynamics_2019.items.ext_def_2

namespace AttouchChbaniRiahi2019

open MeasureTheory
open scoped Topology

/-- The global well-posedness conclusion of Theorem 8.2. -/
theorem theorem_8_2
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (t0 : ℝ) (γ β : ℝ → ℝ) (Φ : H → ℝ) (gradΦ : H → H) (g : ℝ → H) (x0 v0 : H)
    (_hconvex : ConvexOn ℝ Set.univ Φ) (_hC1 : ContDiff ℝ 1 Φ)
    (_hgrad : ∀ x, HasGradientAt Φ (gradΦ x) x)
    (hLipschitz : ∃ L > 0, ∀ x y, ‖gradΦ x - gradΦ y‖ ≤ L * ‖x - y‖)
    (hγ : ∀ R, MeasureTheory.IntegrableOn γ (Set.Icc t0 R))
    (hβ : ∀ R, MeasureTheory.IntegrableOn β (Set.Icc t0 R))
    (hg : ∀ R, MeasureTheory.IntegrableOn g (Set.Icc t0 R))
    (_hβpos : ∀ t ≥ t0, 0 < β t) (_hγpos : ∀ t ≥ t0, 0 < γ t) :
    ∃! u : ℝ → H × H, u t0 = (x0, v0) ∧
      (∀ R ≥ t0, IntegrableOn
        (fun t => ((u t).2, g t - β t • gradΦ (u t).1 - γ t • (u t).2))
        (Set.Icc t0 R)) ∧
      (∀ t ≥ t0, u t = (x0, v0) +
        ∫ r in t0..t, ((u r).2, g r - β r • gradΦ (u r).1 - γ r • (u r).2)) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ici t0),
        HasDerivAt u ((u t).2, g t - β t • gradΦ (u t).1 - γ t • (u t).2) t) ∧
      (∀ t < t0, u t = 0) := by
  let F : ℝ → H × H → H × H := fun t u =>
    (u.2, g t - β t • gradΦ u.1 - γ t • u.2)
  rcases hLipschitz with ⟨L, hLpos, hgradLip⟩
  have hLnonneg : 0 ≤ L := hLpos.le
  have hsubset : ∀ R : ℝ,
      Set.Ici t0 ∩ Set.Icc (-R) R ⊆ Set.Icc t0 (max R t0) := by
    intro R t ht
    exact ⟨ht.1, le_max_of_le_left ht.2.2⟩
  have hFx : ∀ u R, MeasureTheory.IntegrableOn (fun t => F t u)
      (Set.Ici t0 ∩ Set.Icc (-R) R) := by
    rintro ⟨x, y⟩ R
    let S : Set ℝ := Set.Ici t0 ∩ Set.Icc (-R) R
    have hS : S ⊆ Set.Icc t0 (max R t0) := hsubset R
    have hgS := (hg (max R t0)).mono_set hS
    have hβS := (hβ (max R t0)).mono_set hS
    have hγS := (hγ (max R t0)).mono_set hS
    have hSfinite : MeasureTheory.volume S ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hS) measure_Icc_lt_top)
    have hy : MeasureTheory.IntegrableOn (fun _ : ℝ => y) S :=
      MeasureTheory.integrableOn_const hSfinite
    have hsecond : MeasureTheory.IntegrableOn
        (fun t => g t - β t • gradΦ x - γ t • y) S := by
      exact (hgS.sub (hβS.smul_const (gradΦ x))).sub (hγS.smul_const y)
    simpa [F, S] using hy.prodMk hsecond
  have hLip : ∃ K : ℝ → ℝ → ℝ,
      (∀ r ≥ 0, ∀ R, MeasureTheory.IntegrableOn (fun t => K t r)
        (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), Monotone (K t)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ u v,
        ‖F t u - F t v‖ ≤ K t (‖u‖ + ‖v‖) * ‖u - v‖) := by
    let K : ℝ → ℝ → ℝ := fun t _ => 1 + |β t| * L + |γ t|
    refine ⟨K, ?_, Filter.Eventually.of_forall (fun t => ?_),
      Filter.Eventually.of_forall (fun t => ?_)⟩
    · intro r hr R
      let S : Set ℝ := Set.Ici t0 ∩ Set.Icc (-R) R
      have hS : S ⊆ Set.Icc t0 (max R t0) := hsubset R
      have hβS := (hβ (max R t0)).mono_set hS
      have hγS := (hγ (max R t0)).mono_set hS
      have hSfinite : MeasureTheory.volume S ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hS) measure_Icc_lt_top)
      have hone : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) S :=
        MeasureTheory.integrableOn_const hSfinite
      simpa [K, S, mul_comm] using (hone.add (hβS.norm.const_mul L)).add hγS.norm
    · intro a b hab
      rfl
    · rintro ⟨x, y⟩ ⟨x', y'⟩
      have hdx : ‖x - x'‖ ≤ ‖(x, y) - (x', y')‖ := by
        simp
      have hdy : ‖y - y'‖ ≤ ‖(x, y) - (x', y')‖ := by
        simp
      have hKone : 1 ≤ K t (‖(x, y)‖ + ‖(x', y')‖) := by
        dsimp [K]
        nlinarith [abs_nonneg (β t), abs_nonneg (γ t),
          mul_nonneg (abs_nonneg (β t)) hLnonneg]
      have hfirst : ‖y - y'‖ ≤ K t (‖(x, y)‖ + ‖(x', y')‖) * ‖(x, y) - (x', y')‖ := by
        calc
          ‖y - y'‖ ≤ ‖(x, y) - (x', y')‖ := hdy
          _ ≤ K t (‖(x, y)‖ + ‖(x', y')‖) * ‖(x, y) - (x', y')‖ := by
            nlinarith [norm_nonneg ((x, y) - (x', y'))]
      have hsecond : ‖(g t - β t • gradΦ x - γ t • y) -
          (g t - β t • gradΦ x' - γ t • y')‖ ≤
          K t (‖(x, y)‖ + ‖(x', y')‖) * ‖(x, y) - (x', y')‖ := by
        have hgrad : ‖gradΦ x - gradΦ x'‖ ≤ L * ‖x - x'‖ := hgradLip x x'
        calc
          ‖(g t - β t • gradΦ x - γ t • y) -
              (g t - β t • gradΦ x' - γ t • y')‖ =
              ‖-(β t • (gradΦ x - gradΦ x')) - γ t • (y - y')‖ := by
                congr 1
                all_goals module
          _ ≤ ‖β t • (gradΦ x - gradΦ x')‖ + ‖γ t • (y - y')‖ := by
            calc
              ‖-(β t • (gradΦ x - gradΦ x')) - γ t • (y - y')‖ ≤
                  ‖-(β t • (gradΦ x - gradΦ x'))‖ + ‖γ t • (y - y')‖ := norm_sub_le _ _
              _ = ‖β t • (gradΦ x - gradΦ x')‖ + ‖γ t • (y - y')‖ := by rw [norm_neg]
          _ = |β t| * ‖gradΦ x - gradΦ x'‖ + |γ t| * ‖y - y'‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ |β t| * (L * ‖x - x'‖) + |γ t| * ‖y - y'‖ := by
            gcongr
          _ ≤ (|β t| * L + |γ t|) * ‖(x, y) - (x', y')‖ := by
            have hβpart : |β t| * (L * ‖x - x'‖) ≤
                (|β t| * L) * ‖(x, y) - (x', y')‖ := by
              calc
                |β t| * (L * ‖x - x'‖) ≤ |β t| * (L * ‖(x, y) - (x', y')‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hdx hLnonneg) (abs_nonneg _)
                _ = (|β t| * L) * ‖(x, y) - (x', y')‖ := by ring
            have hγpart : |γ t| * ‖y - y'‖ ≤
                |γ t| * ‖(x, y) - (x', y')‖ := by
              exact mul_le_mul_of_nonneg_left hdy (abs_nonneg _)
            nlinarith
          _ ≤ K t (‖(x, y)‖ + ‖(x', y')‖) * ‖(x, y) - (x', y')‖ := by
            have hK : |β t| * L + |γ t| ≤ K t (‖(x, y)‖ + ‖(x', y')‖) := by
              dsimp [K]
              linarith
            exact mul_le_mul_of_nonneg_right hK (norm_nonneg ((x, y) - (x', y')))
      simpa [F, Prod.norm_mk] using max_le hfirst hsecond
  have hGrowth : ∃ P : ℝ → ℝ,
      (∀ R, MeasureTheory.IntegrableOn P (Set.Ici t0 ∩ Set.Icc (-R) R)) ∧
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t0), ∀ u,
        ‖F t u‖ ≤ P t * (1 + ‖u‖) := by
    let C0 : ℝ := L * ‖x0‖ + ‖gradΦ x0‖
    let P : ℝ → ℝ := fun t => 1 + ‖g t‖ + |β t| * (L + C0) + |γ t|
    refine ⟨P, ?_, Filter.Eventually.of_forall (fun t => ?_)⟩
    · intro R
      let S : Set ℝ := Set.Ici t0 ∩ Set.Icc (-R) R
      have hS : S ⊆ Set.Icc t0 (max R t0) := hsubset R
      have hgS := (hg (max R t0)).mono_set hS
      have hβS := (hβ (max R t0)).mono_set hS
      have hγS := (hγ (max R t0)).mono_set hS
      have hSfinite : MeasureTheory.volume S ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (MeasureTheory.measure_mono hS) measure_Icc_lt_top)
      have hone : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) S :=
        MeasureTheory.integrableOn_const hSfinite
      simpa [P, S, mul_comm] using ((hone.add hgS.norm).add
        (hβS.norm.const_mul (L + C0))).add hγS.norm
    · rintro ⟨x, y⟩
      have hgradbound : ‖gradΦ x‖ ≤ L * ‖x‖ + C0 := by
        calc
          ‖gradΦ x‖ = ‖(gradΦ x - gradΦ x0) + gradΦ x0‖ := by
            congr 1
            module
          _ ≤ ‖gradΦ x - gradΦ x0‖ + ‖gradΦ x0‖ := by
            exact norm_add_le _ _
          _ ≤ L * ‖x - x0‖ + ‖gradΦ x0‖ :=
            add_le_add (hgradLip x x0) le_rfl
          _ ≤ L * (‖x‖ + ‖x0‖) + ‖gradΦ x0‖ :=
            by
              have hmul := mul_le_mul_of_nonneg_left (norm_sub_le x x0) hLnonneg
              nlinarith
          _ = L * ‖x‖ + C0 := by dsimp [C0]; ring
      have hPone : 1 ≤ P t := by
        dsimp [P]
        nlinarith [norm_nonneg (g t), abs_nonneg (β t), abs_nonneg (γ t),
          mul_nonneg (abs_nonneg (β t)) (by dsimp [C0]; positivity : 0 ≤ L + C0)]
      have hfirst : ‖y‖ ≤ P t * (1 + ‖(x, y)‖) := by
        have hy : ‖y‖ ≤ ‖(x, y)‖ := norm_snd_le (x, y)
        nlinarith [norm_nonneg ((x, y) : H × H)]
      have hsecond : ‖g t - β t • gradΦ x - γ t • y‖ ≤ P t * (1 + ‖(x, y)‖) := by
        have hx : ‖x‖ ≤ ‖(x, y)‖ := norm_fst_le (x, y)
        have hy : ‖y‖ ≤ ‖(x, y)‖ := norm_snd_le (x, y)
        have hβnonneg : 0 ≤ |β t| := abs_nonneg _
        have hγnonneg : 0 ≤ |γ t| := abs_nonneg _
        have hC0nonneg : 0 ≤ C0 := by dsimp [C0]; positivity
        calc
          ‖g t - β t • gradΦ x - γ t • y‖ ≤
              ‖g t‖ + |β t| * ‖gradΦ x‖ + |γ t| * ‖y‖ := by
                calc
                  ‖g t - β t • gradΦ x - γ t • y‖ ≤
                      ‖g t - β t • gradΦ x‖ + ‖γ t • y‖ := norm_sub_le _ _
                  _ ≤ ‖g t‖ + ‖β t • gradΦ x‖ + ‖γ t • y‖ := by
                    gcongr
                    exact norm_sub_le _ _
                  _ = ‖g t‖ + |β t| * ‖gradΦ x‖ + |γ t| * ‖y‖ := by
                    simp only [norm_smul, Real.norm_eq_abs]
          _ ≤ P t * (1 + ‖(x, y)‖) := by
            have hgradterm : |β t| * ‖gradΦ x‖ ≤
                |β t| * (L * ‖(x, y)‖ + C0) :=
              mul_le_mul_of_nonneg_left (hgradbound.trans
                (add_le_add (mul_le_mul_of_nonneg_left hx hLnonneg) le_rfl)) hβnonneg
            have hgammaterm : |γ t| * ‖y‖ ≤ |γ t| * ‖(x, y)‖ :=
              mul_le_mul_of_nonneg_left hy hγnonneg
            have hmain : ‖g t‖ + |β t| * (L * ‖(x, y)‖ + C0) +
                |γ t| * ‖(x, y)‖ ≤ P t * (1 + ‖(x, y)‖) := by
              dsimp [P]
              have hnormg : 0 ≤ ‖g t‖ := norm_nonneg _
              have hnormu : 0 ≤ ‖(x, y)‖ := norm_nonneg _
              have hmax : 0 ≤ max ‖x‖ ‖y‖ :=
                le_trans (norm_nonneg x) (le_max_left _ _)
              have hLC0 : 0 ≤ L + C0 := by dsimp [C0]; positivity
              have hLpos' : 0 ≤ L := hLnonneg
              nlinarith [mul_nonneg hβnonneg hLC0,
                mul_nonneg hβnonneg hC0nonneg,
                mul_nonneg hβnonneg hLpos',
                mul_nonneg hβnonneg hnormu,
                mul_nonneg hγnonneg hnormu,
                mul_nonneg hnormg hnormu,
                mul_nonneg hβnonneg hmax,
                mul_nonneg hγnonneg hmax,
                mul_nonneg hnormg hmax,
                mul_nonneg (mul_nonneg hβnonneg hLC0) hmax,
                mul_nonneg (mul_nonneg hβnonneg hLpos') hnormu,
                mul_nonneg (mul_nonneg hβnonneg hC0nonneg) hnormu]
            exact le_trans (by nlinarith) hmain
      simpa [F, Prod.norm_mk] using max_le hfirst hsecond
  obtain ⟨u, ⟨hu0, huInt, huRep, huOff⟩, huUnique⟩ :=
    caratheodory_existence_uniqueness t0 F t0 (x0, v0) hFx hLip hGrowth le_rfl
  refine ⟨u, ⟨hu0, huInt, huRep, ?_, huOff⟩, ?_⟩
  · exact caratheodory_integral_solution_ae_hasDerivAt t0 t0 F u (x0, v0) le_rfl huInt huRep
  · intro w hw
    exact huUnique w ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2⟩

end AttouchChbaniRiahi2019
