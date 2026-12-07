import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.ext_thm_2

def hbfFirstOrderField {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) : H × H → H × H :=
  fun uv => (uv.2, -lambda • uv.2 - g • data.gradPhi uv.1)

/-- The state variable `Y(t) = (x(t), ẋ(t))` used in the first-order formulation. -/
def hbfStateMap {H : Type*} (x v : ℝ → H) : ℝ → H × H :=
  fun t => (x t, v t)

/-- The second-order HBF equation, written with position, velocity, and acceleration. -/
def IsHBFSecondOrderTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v a : ℝ → H) : Prop :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
    a t + lambda • v t + g • data.gradPhi (x t) = 0

/-- The componentwise meaning of `Ẏ = F(Y)` for a state curve in `H × H`. -/
def IsHBFFirstOrderTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (Y : ℝ → H × H) : Prop :=
  ∀ t,
    HasDerivAt (fun s => (Y s).1) (hbfFirstOrderField data lambda g (Y t)).1 t ∧
    HasDerivAt (fun s => (Y s).2) (hbfFirstOrderField data lambda g (Y t)).2 t

/-- The second-order equation and the first-order state equation are equivalent. -/
theorem hbfSecondOrder_iff_firstOrder {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda g : ℝ) (x v : ℝ → H) :
    IsHBFFirstOrderTrajectory data lambda g (hbfStateMap x v) ↔
      ∃ a, IsHBFSecondOrderTrajectory data lambda g x v a := by
  constructor
  · intro h
    let a : ℝ → H := fun t => -lambda • v t - g • data.gradPhi (x t)
    refine ⟨a, ?_⟩
    intro t
    have ht := h t
    have hx : HasDerivAt x (v t) t := by
      simpa [hbfStateMap, hbfFirstOrderField] using ht.1
    have hv : HasDerivAt v (a t) t := by
      simpa [a, hbfStateMap, hbfFirstOrderField] using ht.2
    refine ⟨hx, hv, ?_⟩
    simp only [a, neg_smul]
    abel
  · rintro ⟨a, h⟩ t
    rcases h t with ⟨hx, hv, heq⟩
    have heq' : a t + (lambda • v t + g • data.gradPhi (x t)) = 0 := by
      simpa [add_assoc] using heq
    have ha : a t = -lambda • v t - g • data.gradPhi (x t) := by
      calc
        a t = -(lambda • v t + g • data.gradPhi (x t)) :=
          (add_eq_zero_iff_eq_neg.mp heq')
        _ = -lambda • v t - g • data.gradPhi (x t) := by
          simp only [neg_smul]
          abel
    constructor
    · simpa [hbfStateMap, hbfFirstOrderField] using hx
    · simpa [hbfStateMap, hbfFirstOrderField, ha] using hv
