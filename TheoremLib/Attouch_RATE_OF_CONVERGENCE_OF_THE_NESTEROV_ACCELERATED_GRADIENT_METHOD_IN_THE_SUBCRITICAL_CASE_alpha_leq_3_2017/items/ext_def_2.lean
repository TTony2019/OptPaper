import Mathlib

/-- Paper-style big-O at positive infinity. -/
def IsBigOAtTop (a b : ℝ → ℝ) (t0 : ℝ := 0) : Prop :=
  (∀ t ∈ Set.Ici t0, 0 ≤ a t) ∧ (∀ t ∈ Set.Ici t0, 0 ≤ b t) ∧
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ t0 ≤ T ∧ ∀ t, T ≤ t → a t ≤ C * b t

/-- Little-o via eventual bounds, which require a zero numerator at late zeros
of the denominator. -/
def IsLittleOAtTop (a b : ℝ → ℝ) (t0 : ℝ := 0) : Prop :=
  (∀ t ∈ Set.Ici t0, 0 ≤ a t) ∧ (∀ t ∈ Set.Ici t0, 0 ≤ b t) ∧
    Asymptotics.IsLittleO Filter.atTop a b

/-- Sequence version of paper-style big-O. -/
def IsSequenceBigO (a b : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧ (∀ k, 0 ≤ b k) ∧ ∃ C : ℝ, 0 < C ∧ ∃ N, ∀ k ≥ N, a k ≤ C * b k

/-- Sequence little-o with the same convention at zeros of the denominator. -/
def IsSequenceLittleO (a b : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ a k) ∧ (∀ k, 0 ≤ b k) ∧ Asymptotics.IsLittleO Filter.atTop a b
