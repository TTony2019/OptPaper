import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_1
import TheoremLib.Attouch_Goudou_Redont_Heavy_ball_friction_continuous_dynamical_2000.items.def_2
import Foundation.Topology.Sequences

open Filter

/-! A pointed solution of the HBF equation on an open connected time domain. -/
def IsHBFStateSolutionOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) (lambda : ℝ) (y0 : H × H)
    (x v a : ℝ → H) (I : Set ℝ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ 0 ∈ I ∧ x 0 = y0.1 ∧ v 0 = y0.2 ∧
    ∀ t ∈ I, HasDerivAt x (v t) t ∧ HasDerivAt v (a t) t ∧
      a t + lambda • v t + data.gradPhi (x t) = 0

/-! Maximality is with respect to extension of the pointed solution. -/
def IsMaximalHBFStateSolutionOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (data : HBFSetup H) (lambda : ℝ) (y0 : H × H)
    (x v a : ℝ → H) (I : Set ℝ) : Prop :=
  IsHBFStateSolutionOn data lambda y0 x v a I ∧
    ∀ (z w b : ℝ → H) (J : Set ℝ),
      IsHBFStateSolutionOn data lambda y0 z w b J → I ⊆ J →
        (∀ t ∈ I, z t = x t ∧ w t = v t) → J ⊆ I

/-! A maximal HBF solution together with its uniqueness among maximal solutions. -/
structure UniqueMaximalHBFSolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (data : HBFSetup H) (lambda : ℝ) (y0 : H × H) where
  timeDomain : Set ℝ
  x : ℝ → H
  v : ℝ → H
  acceleration : ℝ → H
  isMaximal : IsMaximalHBFStateSolutionOn data lambda y0 x v acceleration timeDomain
  unique : ∀ (z w b : ℝ → H) (J : Set ℝ),
    IsMaximalHBFStateSolutionOn data lambda y0 z w b J →
      J = timeDomain ∧ (∀ t ∈ timeDomain, z t = x t) ∧
        (∀ t ∈ timeDomain, w t = v t)

/-! The strong omega-limit set consists of limits along times tending to `+∞`. -/
def omegaLimitSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (data : HBFSetup H) (lambda : ℝ) (y0 : H × H)
    (solution : UniqueMaximalHBFSolution data lambda y0) : Set H :=
  {z | ∃ t : ℕ → ℝ, Tendsto t Filter.atTop Filter.atTop ∧
    (∀ n, t n ∈ solution.timeDomain) ∧
    Tendsto (fun n => solution.x (t n)) Filter.atTop (nhds z)}

def criticalSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (data : HBFSetup H) : Set H := {x | data.gradPhi x = 0}
