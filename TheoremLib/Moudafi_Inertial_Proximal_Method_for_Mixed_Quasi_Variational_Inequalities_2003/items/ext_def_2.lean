import Mathlib

/-!
# Proper, convex, and lower semicontinuous bifunction w.r.t. the first argument

The paper defines a bifunction `φ(·,·) : H × H → ℝ ∪ {+∞}` that is proper,
convex, and lower semicontinuous with respect to the first argument.  We provide
two versions:

* **`EReal` variant (`IsProperInFirstArgEReal`, `IsConvexInFirstArgEReal`,
  `IsProperConvexLscInFirstArgEReal`)**
  — the faithful formalization matching the paper's `ℝ ∪ {+∞}` codomain.
  `IsProperInFirstArgEReal` is non‑trivial: the partial map `v ↦ φ(v, u)` must
  not be identically `⊤` (`+∞`) and never takes `⊥` (`-∞`).
  `IsConvexInFirstArgEReal` uses the extended-real convexity inequality directly,
  avoiding a nonexistent `ℝ`-scalar action on `EReal`.

* **`ℝ` variant (`IsProperInFirstArg`, `IsProperConvexLscInFirstArg`)**
  — a simplified version used by most formalizations that adopt `ℝ` as the
  codomain.  For `ℝ`‑valued functions properness is automatic (ℝ contains
  neither `+∞` nor `-∞`), so `IsProperInFirstArg` is trivially true.  This
  variant does **not** support extended‑real bifunctions such as indicator
  functions.  Prefer the `EReal` variant for full fidelity to the paper.
-/

open scoped InnerProductSpace

variable {H : Type _} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### EReal‑valued bifunctions (matches the paper's ℝ ∪ {+∞}) -/

/-- A bifunction `φ : H → H → EReal` is proper in its first argument if for each fixed
`u ∈ H`, the partial map `v ↦ φ(v, u)` is not identically `⊤` (`+∞`)
and never takes `⊥` (`-∞`). -/
def IsProperInFirstArgEReal (φ : H → H → EReal) : Prop :=
  ∀ u : H, (∃ v : H, φ v u ≠ ⊤) ∧ (∀ v : H, φ v u ≠ ⊥)

/-- A bifunction `φ : H → H → EReal` is convex in its first argument if each fixed
second argument gives an extended-real-valued convex function.  This is stated by
the Jensen inequality directly because `ConvexOn` for functions expects scalar
multiplication on the codomain, while `EReal` uses multiplication by real
coefficients coerced into `EReal`. -/
def IsConvexInFirstArgEReal (φ : H → H → EReal) : Prop :=
  ∀ u x y : H, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    φ (a • x + b • y) u ≤ (a : EReal) * φ x u + (b : EReal) * φ y u

/-- A bifunction `φ : H → H → EReal` is proper, convex and lower semicontinuous (lsc)
with respect to the first argument if for each fixed `u ∈ H`, the partial function
`v ↦ φ(v, u)` is proper, convex, and lower semicontinuous on `H`. -/
def IsProperConvexLscInFirstArgEReal (φ : H → H → EReal) : Prop :=
  IsProperInFirstArgEReal φ ∧ IsConvexInFirstArgEReal φ ∧
    ∀ u : H, LowerSemicontinuous (fun (v : H) ↦ φ v u)

/-! ### ℝ‑valued bifunctions (simplified; backward‑compatible) -/

/-- A bifunction `φ : H → H → ℝ` is proper in its first argument.  For `ℝ`‑valued
functions properness is automatic (ℝ contains neither `+∞` nor `-∞`), so this
predicate is trivially true.  It is kept for interface compatibility with the
paper's structure.  See `IsProperInFirstArgEReal` for the full definition. -/
def IsProperInFirstArg (_φ : H → H → ℝ) : Prop :=
  ∀ _u : H, True

/-- A bifunction `φ : H → H → ℝ` is proper, convex and lower semicontinuous (lsc)
with respect to the first argument if for each fixed `u ∈ H`, the partial function
`v ↦ φ(v, u)` is convex and lower semicontinuous on `H`.  (Properness is automatic
for `ℝ`‑valued functions.)  See `IsProperConvexLscInFirstArgEReal` for the full
definition matching the paper's `ℝ ∪ {+∞}` codomain. -/
def IsProperConvexLscInFirstArg (φ : H → H → ℝ) : Prop :=
  IsProperInFirstArg φ ∧ ∀ u : H, ConvexOn ℝ Set.univ (fun (v : H) ↦ φ v u) ∧
    LowerSemicontinuous (fun (v : H) ↦ φ v u)
