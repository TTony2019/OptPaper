import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic

/-!
# Crandall--Lions convergence rate for a monotone two-dimensional scheme

This file retains the explicit finite-difference scheme displayed in (3.8),
including its forward spatial differences. The convergence theorem below is a
smooth-solution restricted variant, not the full cited viscosity-solution result.
-/

namespace OsherSethian1988

noncomputable section

abbrev GridFunction := ℤ → ℤ → ℝ

/-- The forward difference in the first spatial coordinate. -/
def forwardDiffX (dx : ℝ) (u : GridFunction) : GridFunction :=
  fun j k => (u (j + 1) k - u j k) / dx

/-- The forward difference in the second spatial coordinate. -/
def forwardDiffY (dy : ℝ) (u : GridFunction) : GridFunction :=
  fun j k => (u j (k + 1) - u j k) / dy

/-- The rectangular collection of `x`-forward differences occurring in (3.8). -/
def xSlopeStencil (p q r s : ℕ) (dx : ℝ) (u : GridFunction) (j k : ℤ) :
    Fin (p + q + 1) → Fin (r + s + 2) → ℝ :=
  fun a b =>
    forwardDiffX dx u
      (j - (p : ℤ) + (a : ℕ))
      (k - (r : ℤ) + (b : ℕ))

/-- The rectangular collection of `y`-forward differences occurring in (3.8). -/
def ySlopeStencil (p q r s : ℕ) (dy : ℝ) (u : GridFunction) (j k : ℤ) :
    Fin (p + q + 2) → Fin (r + s + 1) → ℝ :=
  fun a b =>
    forwardDiffY dy u
      (j - (p : ℤ) + (a : ℕ))
      (k - (r : ℤ) + (b : ℕ))

/-- One update of the explicit scheme (3.8). -/
def schemeStep (p q r s : ℕ) (dx dy dt : ℝ)
    (g : (Fin (p + q + 1) → Fin (r + s + 2) → ℝ) →
      (Fin (p + q + 2) → Fin (r + s + 1) → ℝ) → ℝ)
    (u : GridFunction) : GridFunction :=
  fun j k => u j k - dt * g (xSlopeStencil p q r s dx u j k)
    (ySlopeStencil p q r s dy u j k)

/-- Monotonicity of the numerical scheme means order preservation of its
one-step update. -/
def IsMonotoneScheme (p q r s : ℕ) (dx dy dt : ℝ)
    (g : (Fin (p + q + 1) → Fin (r + s + 2) → ℝ) →
      (Fin (p + q + 2) → Fin (r + s + 1) → ℝ) → ℝ) : Prop :=
  ∀ u v : GridFunction,
    (∀ j k, u j k ≤ v j k) →
      ∀ j k, schemeStep p q r s dx dy dt g u j k ≤
        schemeStep p q r s dx dy dt g v j k

/-- A family of grid approximations has an `O(√dt)` convergence rate in the
max norm when it admits a limiting evolution and the error is uniformly
bounded by a constant times `√dt` on every bounded time interval. -/
def HasSqrtTimeStepMaxNormConvergenceRate
    (Psi : ℝ → ℕ → GridFunction) : Prop :=
  ∃ limitEvolution : ℝ → GridFunction,
    ∀ T > 0, ∃ C ≥ 0, ∃ delta > 0, ∀ dt > 0, dt < delta →
      ∀ n : ℕ, (n : ℝ) * dt ≤ T → ∀ j k : ℤ,
        |Psi dt n j k - limitEvolution ((n : ℝ) * dt) j k| ≤
          C * Real.sqrt dt

/-- Physical samples of a prescribed continuous-space evolution. -/
def sampledEvolution (u : ℝ → ℝ × ℝ → ℝ) (dx dy t : ℝ) : GridFunction :=
  fun j k => u t ((j : ℝ) * dx, (k : ℝ) * dy)

/-- First-order remainder with a globally Lipschitz actual derivative.
This deliberately uses the non-sharp constant needed by the scheme estimate. -/
lemma first_order_remainder (f : ℝ → ℝ) (M : NNReal)
    (hDiff : Differentiable ℝ f) (hLip : LipschitzWith M (deriv f))
    (a h : ℝ) (hh : 0 < h) :
    |f (a + h) - f a - h * deriv f a| ≤ (M : ℝ) * h ^ 2 := by
  let F : ℝ → ℝ := fun z => f z - z * deriv f a
  have hF : ∀ z, HasDerivAt F (deriv f z - deriv f a) z := by
    intro z
    simpa [F] using (hDiff z).hasDerivAt.sub ((hasDerivAt_id z).mul_const (deriv f a))
  have hb : ∀ z ∈ Set.Icc a (a + h), ‖deriv F z‖ ≤ (M : ℝ) * h := by
    intro z hz
    rw [(hF z).deriv, Real.norm_eq_abs]
    have hb := hLip.dist_le_mul z a
    simp only [Real.dist_eq] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z - a)]; linarith [hz.2]) M.coe_nonneg)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hF z).differentiableAt) hb (convex_Icc a (a + h))
    (show a ∈ Set.Icc a (a + h) from ⟨le_rfl, by linarith⟩)
    (show a + h ∈ Set.Icc a (a + h) from ⟨by linarith, le_rfl⟩)
  have hid : F (a + h) - F a = f (a + h) - f a - h * deriv f a := by dsimp [F]; ring
  rw [hid, Real.norm_eq_abs, show a + h - a = h by ring,
    Real.norm_eq_abs, abs_of_pos hh] at hm
  nlinarith

section SchemeHelpers

variable {p q r s : ℕ}
variable {g : (Fin (p + q + 1) → Fin (r + s + 2) → ℝ) →
  (Fin (p + q + 2) → Fin (r + s + 1) → ℝ) → ℝ}

/-- Forward slopes cancel constant shifts. -/
lemma schemeStep_add_const (dx dy dt : ℝ) (v : GridFunction) (c : ℝ) :
    schemeStep p q r s dx dy dt g (fun j k => v j k + c) =
      fun j k => schemeStep p q r s dx dy dt g v j k + c := by
  funext j k
  have hx : xSlopeStencil p q r s dx (fun j k => v j k + c) j k =
      xSlopeStencil p q r s dx v j k := by
    funext a b
    simp only [xSlopeStencil, forwardDiffX]
    congr 1
    ring
  have hy : ySlopeStencil p q r s dy (fun j k => v j k + c) j k =
      ySlopeStencil p q r s dy v j k := by
    funext a b
    simp only [ySlopeStencil, forwardDiffY]
    congr 1
    ring
  simp only [schemeStep, hx, hy]
  ring

/-- Order preservation and constant shifts propagate a uniform pointwise bound. -/
lemma schemeStep_uniform_stability (dx dy dt : ℝ)
    (hMono : IsMonotoneScheme p q r s dx dy dt g)
    (v w : GridFunction) (e : ℝ) (he : 0 ≤ e)
    (hError : ∀ j k, |v j k - w j k| ≤ e) :
    ∀ j k, |schemeStep p q r s dx dy dt g v j k -
      schemeStep p q r s dx dy dt g w j k| ≤ e := by
  intro j k
  have hu := hMono v (fun j k => w j k + e)
    (fun j k => by have := (abs_le.mp (hError j k)).2; linarith) j k
  have hl := hMono (fun j k => w j k + -e) v
    (fun j k => by have := (abs_le.mp (hError j k)).1; linarith) j k
  rw [schemeStep_add_const] at hu hl
  exact abs_le.mpr ⟨by dsimp at hl; linarith, by dsimp at hu; linarith⟩

private lemma forward_slope_error (f : ℝ → ℝ) (hDiff : Differentiable ℝ f)
    (a d c B : ℝ) (hd : 0 < d)
    (hb : ∀ z ∈ Set.Icc a (a + d), |deriv f z - c| ≤ B) :
    |(f (a + d) - f a) / d - c| ≤ B := by
  let F : ℝ → ℝ := fun z => f z - z * c
  have hF : ∀ z, HasDerivAt F (deriv f z - c) z := by
    intro z
    simpa [F] using (hDiff z).hasDerivAt.sub ((hasDerivAt_id z).mul_const c)
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hF z).differentiableAt)
    (fun z hz => by simpa only [(hF z).deriv, Real.norm_eq_abs] using hb z hz)
    (convex_Icc a (a + d))
    (show a ∈ Set.Icc a (a + d) from ⟨le_rfl, by linarith⟩)
    (show a + d ∈ Set.Icc a (a + d) from ⟨by linarith, le_rfl⟩)
  have hid : F (a + d) - F a = f (a + d) - f a - d * c := by dsimp [F]; ring
  rw [hid, Real.norm_eq_abs, show a + d - a = d by ring,
    Real.norm_eq_abs, abs_of_pos hd] at hm
  rw [show (f (a + d) - f a) / d - c = (f (a + d) - f a - d * c) / d by
    field_simp, abs_div, abs_of_pos hd]
  exact (div_le_iff₀ hd).mpr hm

private lemma coordinate_stencil_bound (i : ℤ) (m n a : ℕ)
    (ha : a ≤ m + n + 1) (d : ℝ) (hd : 0 < d) (z : ℝ)
    (hz : z ∈ Set.Icc ((((i - (m : ℤ) + (a : ℤ)) : ℤ) : ℝ) * d)
      ((((i - (m : ℤ) + (a : ℤ)) : ℤ) : ℝ) * d + d)) :
    |z - (i : ℝ) * d| ≤ (m + n + 2 : ℕ) * d := by
  have ha' : (a : ℝ) ≤ (m : ℝ) + n + 1 := by exact_mod_cast ha
  have hp := mul_le_mul_of_nonneg_right ha' hd.le
  simp only [Set.mem_Icc, Int.cast_add, Int.cast_sub, Int.cast_natCast] at hz
  push_cast
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hd.le,
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hd.le,
    mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hd.le]

/-- Each forward x slope is close to the actual x derivative at the grid centre.
The product metric on `ℝ × ℝ` is the maximum metric. -/
lemma xSlopeStencil_sampled_error (u : ℝ → ℝ × ℝ → ℝ) (Mx My : NNReal)
    (hXDiff : ∀ t y, Differentiable ℝ (fun x => u t (x, y)))
    (hXLip : ∀ t, LipschitzWith Mx
      (fun z : ℝ × ℝ => deriv (fun x => u t (x, z.2)) z.1))
    (dx dy t : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ)
    (a : Fin (p + q + 1)) (b : Fin (r + s + 2)) :
    |xSlopeStencil p q r s dx (sampledEvolution u dx dy t) j k a b -
      deriv (fun x => u t (x, (k : ℝ) * dy)) ((j : ℝ) * dx)| ≤
      max (Mx : ℝ) (My : ℝ) * (p + q + r + s + 4 : ℕ) * (dx + dy) := by
  let X : ℝ := ((j - (p : ℤ) + (a : ℕ) : ℤ) : ℝ) * dx
  let Y : ℝ := ((k - (r : ℤ) + (b : ℕ) : ℤ) : ℝ) * dy
  have hbound : ∀ z ∈ Set.Icc X (X + dx),
      |deriv (fun x => u t (x, Y)) z -
        deriv (fun x => u t (x, (k : ℝ) * dy)) ((j : ℝ) * dx)| ≤
        max (Mx : ℝ) (My : ℝ) * (p + q + r + s + 4 : ℕ) * (dx + dy) := by
    intro z hz
    have hx := coordinate_stencil_bound j p q (a : ℕ) (by omega) dx hdx z hz
    have hy := coordinate_stencil_bound k r s (b : ℕ) (by omega) dy hdy Y ⟨le_rfl, by dsimp [Y]; linarith⟩
    have hRx : ((p + q + 2 : ℕ) : ℝ) ≤ (p + q + r + s + 4 : ℕ) := by
      exact_mod_cast (show p + q + 2 ≤ p + q + r + s + 4 by omega)
    have hRy : ((r + s + 2 : ℕ) : ℝ) ≤ (p + q + r + s + 4 : ℕ) := by
      exact_mod_cast (show r + s + 2 ≤ p + q + r + s + 4 by omega)
    have hx' := hx.trans (mul_le_mul_of_nonneg_right hRx hdx.le)
    have hy' := hy.trans (mul_le_mul_of_nonneg_right hRy hdy.le)
    have hdist : dist (z, Y) ((j : ℝ) * dx, (k : ℝ) * dy) ≤
        (p + q + r + s + 4 : ℕ) * (dx + dy) := by
      simp only [Prod.dist_eq, Real.dist_eq]
      apply max_le
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p + q + r + s + 4 : ℕ) by positivity) hdy.le]
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p + q + r + s + 4 : ℕ) by positivity) hdx.le]
    have hb := (hXLip t).dist_le_mul (z, Y) ((j : ℝ) * dx, (k : ℝ) * dy)
    simp only [Real.dist_eq] at hb
    calc
      _ ≤ (Mx : ℝ) * dist (z, Y) ((j : ℝ) * dx, (k : ℝ) * dy) := hb
      _ ≤ (Mx : ℝ) * ((p + q + r + s + 4 : ℕ) * (dx + dy)) :=
        mul_le_mul_of_nonneg_left hdist Mx.coe_nonneg
      _ ≤ max (Mx : ℝ) (My : ℝ) * ((p + q + r + s + 4 : ℕ) * (dx + dy)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring
  have hb := forward_slope_error (fun x => u t (x, Y)) (hXDiff t Y) X dx
    (deriv (fun x => u t (x, (k : ℝ) * dy)) ((j : ℝ) * dx)) _ hdx hbound
  simpa only [xSlopeStencil, forwardDiffX, sampledEvolution,
    Int.cast_add, Int.cast_one, add_mul, one_mul, X, Y] using hb

/-- The corresponding bound for each forward y slope. -/
lemma ySlopeStencil_sampled_error (u : ℝ → ℝ × ℝ → ℝ) (Mx My : NNReal)
    (hYDiff : ∀ t x, Differentiable ℝ (fun y => u t (x, y)))
    (hYLip : ∀ t, LipschitzWith My
      (fun z : ℝ × ℝ => deriv (fun y => u t (z.1, y)) z.2))
    (dx dy t : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ)
    (a : Fin (p + q + 2)) (b : Fin (r + s + 1)) :
    |ySlopeStencil p q r s dy (sampledEvolution u dx dy t) j k a b -
      deriv (fun y => u t ((j : ℝ) * dx, y)) ((k : ℝ) * dy)| ≤
      max (Mx : ℝ) (My : ℝ) * (p + q + r + s + 4 : ℕ) * (dx + dy) := by
  let X : ℝ := ((j - (p : ℤ) + (a : ℕ) : ℤ) : ℝ) * dx
  let Y : ℝ := ((k - (r : ℤ) + (b : ℕ) : ℤ) : ℝ) * dy
  have hbound : ∀ z ∈ Set.Icc Y (Y + dy),
      |deriv (fun y => u t (X, y)) z -
        deriv (fun y => u t ((j : ℝ) * dx, y)) ((k : ℝ) * dy)| ≤
        max (Mx : ℝ) (My : ℝ) * (p + q + r + s + 4 : ℕ) * (dx + dy) := by
    intro z hz
    have hx := coordinate_stencil_bound j p q (a : ℕ) (by omega) dx hdx X ⟨le_rfl, by dsimp [X]; linarith⟩
    have hy := coordinate_stencil_bound k r s (b : ℕ) (by omega) dy hdy z hz
    have hRx : ((p + q + 2 : ℕ) : ℝ) ≤ (p + q + r + s + 4 : ℕ) := by
      exact_mod_cast (show p + q + 2 ≤ p + q + r + s + 4 by omega)
    have hRy : ((r + s + 2 : ℕ) : ℝ) ≤ (p + q + r + s + 4 : ℕ) := by
      exact_mod_cast (show r + s + 2 ≤ p + q + r + s + 4 by omega)
    have hx' := hx.trans (mul_le_mul_of_nonneg_right hRx hdx.le)
    have hy' := hy.trans (mul_le_mul_of_nonneg_right hRy hdy.le)
    have hdist : dist (X, z) ((j : ℝ) * dx, (k : ℝ) * dy) ≤
        (p + q + r + s + 4 : ℕ) * (dx + dy) := by
      simp only [Prod.dist_eq, Real.dist_eq]
      apply max_le
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p + q + r + s + 4 : ℕ) by positivity) hdy.le]
      · nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p + q + r + s + 4 : ℕ) by positivity) hdx.le]
    have hb := (hYLip t).dist_le_mul (X, z) ((j : ℝ) * dx, (k : ℝ) * dy)
    simp only [Real.dist_eq] at hb
    calc
      _ ≤ (My : ℝ) * dist (X, z) ((j : ℝ) * dx, (k : ℝ) * dy) := hb
      _ ≤ (My : ℝ) * ((p + q + r + s + 4 : ℕ) * (dx + dy)) :=
        mul_le_mul_of_nonneg_left hdist My.coe_nonneg
      _ ≤ max (Mx : ℝ) (My : ℝ) * ((p + q + r + s + 4 : ℕ) * (dx + dy)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  have hb := forward_slope_error (fun y => u t (X, y)) (hYDiff t X) Y dy
    (deriv (fun y => u t ((j : ℝ) * dx, y)) ((k : ℝ) * dy)) _ hdy hbound
  simpa only [ySlopeStencil, forwardDiffY, sampledEvolution,
    Int.cast_add, Int.cast_one, add_mul, one_mul, X, Y] using hb

/-- Lipschitz consistency converts the two finite stencil bounds to an H bound. -/
lemma sampled_hamiltonian_error (H : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) (L Mx My : NNReal)
    (hLip : LipschitzWith L (Function.uncurry g))
    (hConsistent : ∀ a b : ℝ, g (fun _ _ => a) (fun _ _ => b) = H a b)
    (hXDiff : ∀ t y, Differentiable ℝ (fun x => u t (x, y)))
    (hYDiff : ∀ t x, Differentiable ℝ (fun y => u t (x, y)))
    (hXLip : ∀ t, LipschitzWith Mx
      (fun z : ℝ × ℝ => deriv (fun x => u t (x, z.2)) z.1))
    (hYLip : ∀ t, LipschitzWith My
      (fun z : ℝ × ℝ => deriv (fun y => u t (z.1, y)) z.2))
    (dx dy t : ℝ) (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ) :
    |g (xSlopeStencil p q r s dx (sampledEvolution u dx dy t) j k)
        (ySlopeStencil p q r s dy (sampledEvolution u dx dy t) j k) -
      H (deriv (fun x => u t (x, (k : ℝ) * dy)) ((j : ℝ) * dx))
        (deriv (fun y => u t ((j : ℝ) * dx, y)) ((k : ℝ) * dy))| ≤
      (L : ℝ) * max (Mx : ℝ) (My : ℝ) *
        (p + q + r + s + 4 : ℕ) * (dx + dy) := by
  let B : ℝ := max (Mx : ℝ) (My : ℝ) * (p + q + r + s + 4 : ℕ) * (dx + dy)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let cx := deriv (fun x => u t (x, (k : ℝ) * dy)) ((j : ℝ) * dx)
  let cy := deriv (fun y => u t ((j : ℝ) * dx, y)) ((k : ℝ) * dy)
  have hx : dist (xSlopeStencil p q r s dx (sampledEvolution u dx dy t) j k)
      (fun _ _ => cx) ≤ B := by
    apply (dist_pi_le_iff hB).mpr
    intro a
    apply (dist_pi_le_iff hB).mpr
    intro b
    exact xSlopeStencil_sampled_error u Mx My hXDiff hXLip dx dy t hdx hdy j k a b
  have hy : dist (ySlopeStencil p q r s dy (sampledEvolution u dx dy t) j k)
      (fun _ _ => cy) ≤ B := by
    apply (dist_pi_le_iff hB).mpr
    intro a
    apply (dist_pi_le_iff hB).mpr
    intro b
    exact ySlopeStencil_sampled_error u Mx My hYDiff hYLip dx dy t hdx hdy j k a b
  have hb := hLip.dist_le_mul
    (xSlopeStencil p q r s dx (sampledEvolution u dx dy t) j k,
      ySlopeStencil p q r s dy (sampledEvolution u dx dy t) j k)
    ((fun _ _ => cx), (fun _ _ => cy))
  simp only [Function.uncurry, hConsistent, Real.dist_eq] at hb
  have hd : dist
      (xSlopeStencil p q r s dx (sampledEvolution u dx dy t) j k,
        ySlopeStencil p q r s dy (sampledEvolution u dx dy t) j k)
      ((fun _ _ => cx), (fun _ _ => cy)) ≤ B := by
    rw [Prod.dist_eq]
    exact max_le hx hy
  calc
    _ ≤ (L : ℝ) * _ := hb
    _ ≤ (L : ℝ) * B := mul_le_mul_of_nonneg_left hd L.coe_nonneg
    _ = _ := by dsimp [B]; ring

/-- Temporal remainder, spatial consistency and the PDE give a local defect.
The defect is a conclusion to prove, never an assumed consistency identity. -/
lemma sampled_local_defect (H : ℝ → ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ)
    (L Mt Mx My : NNReal) (lamX lamY : ℝ)
    (hLamX : 0 < lamX) (hLamY : 0 < lamY)
    (hLip : LipschitzWith L (Function.uncurry g))
    (hConsistent : ∀ a b : ℝ, g (fun _ _ => a) (fun _ _ => b) = H a b)
    (hTimeDiff : ∀ z, Differentiable ℝ (fun t => u t z))
    (hXDiff : ∀ t y, Differentiable ℝ (fun x => u t (x, y)))
    (hYDiff : ∀ t x, Differentiable ℝ (fun y => u t (x, y)))
    (hTimeLip : ∀ z, LipschitzWith Mt (deriv (fun t => u t z)))
    (hXLip : ∀ t, LipschitzWith Mx
      (fun z : ℝ × ℝ => deriv (fun x => u t (x, z.2)) z.1))
    (hYLip : ∀ t, LipschitzWith My
      (fun z : ℝ × ℝ => deriv (fun y => u t (z.1, y)) z.2))
    (hPDE : ∀ t, 0 ≤ t → ∀ z : ℝ × ℝ,
      deriv (fun τ => u τ z) t +
        H (deriv (fun x => u t (x, z.2)) z.1)
          (deriv (fun y => u t (z.1, y)) z.2) = 0)
    (h t : ℝ) (hh : 0 < h) (ht : 0 ≤ t) (j k : ℤ) :
    |sampledEvolution u (lamX * h) (lamY * h) (t + h) j k -
      schemeStep p q r s (lamX * h) (lamY * h) h g
        (sampledEvolution u (lamX * h) (lamY * h) t) j k| ≤
      ((Mt : ℝ) + (L : ℝ) * max (Mx : ℝ) (My : ℝ) *
        (p + q + r + s + 4 : ℕ) * (lamX + lamY)) * h ^ 2 := by
  let z : ℝ × ℝ := ((j : ℝ) * (lamX * h), (k : ℝ) * (lamY * h))
  have htaylor := first_order_remainder (fun τ => u τ z) Mt
    (hTimeDiff z) (hTimeLip z) t h hh
  have hspace := sampled_hamiltonian_error (g := g) H u L Mx My hLip hConsistent
    hXDiff hYDiff hXLip hYLip (lamX * h) (lamY * h) t
    (mul_pos hLamX hh) (mul_pos hLamY hh) j k
  have hpde := hPDE t ht z
  let G := g (xSlopeStencil p q r s (lamX * h)
      (sampledEvolution u (lamX * h) (lamY * h) t) j k)
    (ySlopeStencil p q r s (lamY * h)
      (sampledEvolution u (lamX * h) (lamY * h) t) j k)
  let F := H (deriv (fun x => u t (x, z.2)) z.1)
    (deriv (fun y => u t (z.1, y)) z.2)
  have hid : sampledEvolution u (lamX * h) (lamY * h) (t + h) j k -
      schemeStep p q r s (lamX * h) (lamY * h) h g
        (sampledEvolution u (lamX * h) (lamY * h) t) j k =
      (u (t + h) z - u t z - h * deriv (fun τ => u τ z) t) + h * (G - F) := by
    change u (t + h) z - (u t z - h * G) = _
    dsimp [F] at *
    nlinarith [hpde]
  rw [hid]
  calc
    _ ≤ |u (t + h) z - u t z - h * deriv (fun τ => u τ z) t| + |h * (G - F)| := abs_add_le _ _
    _ ≤ (Mt : ℝ) * h ^ 2 + h * ((L : ℝ) * max (Mx : ℝ) (My : ℝ) *
        (p + q + r + s + 4 : ℕ) * (lamX * h + lamY * h)) := by
      rw [abs_mul, abs_of_pos hh]
      exact add_le_add htaylor (mul_le_mul_of_nonneg_left hspace hh.le)
    _ = _ := by ring

end SchemeHelpers

/-- Abstract pointwise error accumulation for a monotone, constant-shift
invariant update. No norm on arbitrary unbounded grid functions is needed. -/
lemma monotone_accumulated_error (S : GridFunction → GridFunction)
    (hMono : ∀ v w : GridFunction, (∀ j k, v j k ≤ w j k) →
      ∀ j k, S v j k ≤ S w j k)
    (hShift : ∀ (v : GridFunction) (c : ℝ),
      S (fun j k => v j k + c) = fun j k => S v j k + c)
    (V W : ℕ → GridFunction) (e₀ d : ℝ) (he₀ : 0 ≤ e₀) (hd : 0 ≤ d)
    (hRecurrence : ∀ n, W (n + 1) = S (W n))
    (hInitial : ∀ j k, |W 0 j k - V 0 j k| ≤ e₀)
    (hDefect : ∀ n j k, |V (n + 1) j k - S (V n) j k| ≤ d) :
    ∀ n j k, |W n j k - V n j k| ≤ e₀ + (n : ℝ) * d := by
  intro n
  induction n with
  | zero => simpa using hInitial
  | succ n ih =>
    intro j k
    have hu := hMono (W n) (fun j k => V n j k + (e₀ + (n : ℝ) * d))
      (fun j k => by have := (abs_le.mp (ih j k)).2; linarith) j k
    have hl := hMono (fun j k => V n j k + -(e₀ + (n : ℝ) * d)) (W n)
      (fun j k => by have := (abs_le.mp (ih j k)).1; linarith) j k
    rw [hShift] at hu hl
    have hdef := abs_le.mp (hDefect n j k)
    rw [hRecurrence]
    rw [Nat.cast_succ]
    dsimp at hu hl
    exact abs_le.mpr ⟨by linarith [hdef.2], by linarith [hdef.1]⟩

/-- Smooth-solution restricted variant of the cited square-root rate.
Meshes refine with the time step, monotonicity is explicit, and the comparison
is with physical samples of a specified classical Hamilton--Jacobi solution.
The stated derivative bounds yield the stronger first-order accumulated error
before the final square-root estimate. -/
theorem crandall_lions_convergence_rate_for_monotone_schemes
    (p q r s : ℕ)
    (H : ℝ → ℝ → ℝ)
    (lamX lamY : ℝ)
    (g : (Fin (p + q + 1) → Fin (r + s + 2) → ℝ) →
      (Fin (p + q + 2) → Fin (r + s + 1) → ℝ) → ℝ)
    (Psi : ℝ → ℕ → GridFunction)
    (u : ℝ → ℝ × ℝ → ℝ) (L Mt Mx My : NNReal) (E : ℝ)
    (hLamX : 0 < lamX) (hLamY : 0 < lamY) (hE : 0 ≤ E)
    (hLip : LipschitzWith L (Function.uncurry g))
    (hConsistent : ∀ a b : ℝ,
      g (fun _ _ => a) (fun _ _ => b) = H a b)
    (hMono : ∀ h > 0, IsMonotoneScheme p q r s (lamX * h) (lamY * h) h g)
    (hTimeDiff : ∀ z, Differentiable ℝ (fun t => u t z))
    (hXDiff : ∀ t y, Differentiable ℝ (fun x => u t (x, y)))
    (hYDiff : ∀ t x, Differentiable ℝ (fun y => u t (x, y)))
    (hTimeLip : ∀ z, LipschitzWith Mt (deriv (fun t => u t z)))
    (hXLip : ∀ t, LipschitzWith Mx
      (fun z : ℝ × ℝ => deriv (fun x => u t (x, z.2)) z.1))
    (hYLip : ∀ t, LipschitzWith My
      (fun z : ℝ × ℝ => deriv (fun y => u t (z.1, y)) z.2))
    (hPDE : ∀ t, 0 ≤ t → ∀ z : ℝ × ℝ,
      deriv (fun τ => u τ z) t +
        H (deriv (fun x => u t (x, z.2)) z.1)
          (deriv (fun y => u t (z.1, y)) z.2) = 0)
    (hScheme : ∀ h > 0, ∀ n,
      Psi h (n + 1) = schemeStep p q r s (lamX * h) (lamY * h) h g (Psi h n))
    (hInitial : ∀ h > 0, ∀ j k,
      |Psi h 0 j k - sampledEvolution u (lamX * h) (lamY * h) 0 j k| ≤ E * h) :
    ∀ T > 0, ∀ h > 0, h < 1 → ∀ n : ℕ, (n : ℝ) * h ≤ T → ∀ j k : ℤ,
      |Psi h n j k -
        sampledEvolution u (lamX * h) (lamY * h) ((n : ℝ) * h) j k| ≤
      (E + ((Mt : ℝ) + (L : ℝ) * max (Mx : ℝ) (My : ℝ) *
        (p + q + r + s + 4 : ℕ) * (lamX + lamY)) * T) * Real.sqrt h := by
  intro T hT h hh hh1 n hn j k
  let A : ℝ := (Mt : ℝ) + (L : ℝ) * max (Mx : ℝ) (My : ℝ) *
    (p + q + r + s + 4 : ℕ) * (lamX + lamY)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let V : ℕ → GridFunction := fun m =>
    sampledEvolution u (lamX * h) (lamY * h) ((m : ℝ) * h)
  have hdef : ∀ m j k, |V (m + 1) j k -
      schemeStep p q r s (lamX * h) (lamY * h) h g (V m) j k| ≤ A * h ^ 2 := by
    intro m j k
    simpa only [V, A, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      sampled_local_defect (g := g) H u L Mt Mx My lamX lamY hLamX hLamY
        hLip hConsistent hTimeDiff hXDiff hYDiff hTimeLip hXLip hYLip hPDE
        h ((m : ℝ) * h) hh (by positivity) j k
  have herr := monotone_accumulated_error
    (schemeStep p q r s (lamX * h) (lamY * h) h g)
    (hMono h hh) (schemeStep_add_const (lamX * h) (lamY * h) h)
    V (Psi h) (E * h) (A * h ^ 2) (mul_nonneg hE hh.le) (by positivity)
    (hScheme h hh) (by simpa only [V, Nat.cast_zero, zero_mul] using hInitial h hh)
    hdef n j k
  have hsqrt : h ≤ Real.sqrt h := by
    have hs := Real.sq_sqrt hh.le
    have hp := Real.sqrt_nonneg h
    nlinarith
  calc
    _ ≤ E * h + (n : ℝ) * (A * h ^ 2) := herr
    _ = (E + A * ((n : ℝ) * h)) * h := by ring
    _ ≤ (E + A * T) * h := by
      apply mul_le_mul_of_nonneg_right _ hh.le
      linarith [mul_le_mul_of_nonneg_left hn hA]
    _ ≤ (E + A * T) * Real.sqrt h :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)

end

end OsherSethian1988
