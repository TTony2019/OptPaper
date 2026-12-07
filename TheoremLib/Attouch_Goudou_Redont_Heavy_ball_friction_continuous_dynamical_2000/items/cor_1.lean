import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_5
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.thm_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_def_1

theorem hbf_bounded_trajectory_of_coercive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda g : ℝ) (hlambda : 0 < lambda) (hg : 0 < g)
    (hcoer : HBFIsCoercive data.Phi) :
    (∀ x0 v0 : H, ∃! x : ℝ → H, (∀ t, t ≤ 0 → x t = x0) ∧
      ContDiffOn ℝ 2 x (Set.Ici 0) ∧
      ∃ v a : ℝ → H, v 0 = v0 ∧ IsHBFSystemOn data lambda g x v a (Set.Ici 0)) ∧
    (∀ x v a : ℝ → H, IsHBFSystemOn data lambda g x v a (Set.Ici 0) →
      Bornology.IsBounded (x '' Set.Ici 0) ∧
      BddBelow (hbfEnergy data.Phi g x v '' Set.Ici 0) ∧
      ∃ E_inf : ℝ,
        (∀ s t, 0 ≤ s → s ≤ t → hbfEnergy data.Phi g x v t ≤ hbfEnergy data.Phi g x v s) ∧
        Filter.Tendsto (hbfEnergy data.Phi g x v) Filter.atTop (nhds E_inf) ∧
        BddAbove ((fun t : ℝ => ‖v t‖) '' Set.Ici 0) ∧
        MeasureTheory.IntegrableOn (fun t : ℝ => ‖v t‖ ^ 2) (Set.Ici 0) ∧
        Filter.Tendsto v Filter.atTop (nhds 0) ∧
        BddAbove ((fun t : ℝ => ‖a t‖) '' Set.Ici 0) ∧
        Filter.Tendsto a Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t => data.gradPhi (x t)) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun t => data.Phi (x t)) Filter.atTop (nhds (E_inf / g))) := by
  obtain ⟨hexists, hall⟩ := hbf_theorem_3_1 data lambda g hlambda hg
  refine ⟨hexists, ?_⟩
  intro x v a hsys
  obtain ⟨hbelow, E_inf, hmono, hlim, hvbound, hvsq, htail⟩ := hall x v a hsys
  let C : ℝ := data.Phi (x 0) + ‖v 0‖ ^ 2 / (2 * g)
  have hxbound : Bornology.IsBounded (x '' Set.Ici 0) := by
    refine (hcoer C).subset ?_
    rintro y ⟨t, ht, rfl⟩
    have hEt := hmono 0 t le_rfl ht
    have hEt' : (1 / 2 : ℝ) * ‖v t‖ ^ 2 + g * data.Phi (x t) ≤
        (1 / 2 : ℝ) * ‖v 0‖ ^ 2 + g * data.Phi (x 0) := by
      simpa [hbfEnergy] using hEt
    have hkin : 0 ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by positivity
    apply le_of_mul_le_mul_left _ hg
    calc
      g * data.Phi (x t) ≤ (1 / 2 : ℝ) * ‖v 0‖ ^ 2 + g * data.Phi (x 0) := by
        linarith
      _ = g * C := by
        dsimp [C]
        field_simp [ne_of_gt hg]
        ring
  exact ⟨hxbound, hbelow, E_inf, hmono, hlim, hvbound, hvsq, htail hxbound⟩
