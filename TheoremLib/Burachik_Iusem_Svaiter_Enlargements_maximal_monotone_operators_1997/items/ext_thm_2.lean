import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_4
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_11
import Foundation.Convex.Subdifferential
import Foundation.SetValued.MaximalMonotoneSum
import Foundation.SetValued.Resolvent

open scoped Pointwise

open Filter Set Topology
open SetValuedOperator

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

private noncomputable abbrev grad {n : ℕ} (g : Space n → WithTop ℝ) : Space n → Space n :=
  gradient (fun z ↦ (g z).untopD 0)

/-- A partial subgradient gives an affine support of the real values of `g` on `C`. -/
private theorem g_support_of_mem_partial {n : ℕ} {C C0 : Set (Space n)}
    {g : Space n → WithTop ℝ} (hg : IsBregmanFunction C C0 g)
    {x y u : Space n} (hy : y ∈ C0)
    (hu : u ∈ bregmanPartialSubdifferential hg y hy x) :
    x ∈ C ∧ ∀ z ∈ C,
      (g z).untopD 0 ≥ (g x).untopD 0 + inner ℝ (u + grad g y) (z - x) := by
  classical
  change (if x ∈ C then (bregmanDistance g x y : WithTop ℝ) else ⊤) ≠ ⊤ ∧
    (∀ z, (if x ∈ C then (bregmanDistance g x y : WithTop ℝ) else ⊤) +
      (inner ℝ u (z - x) : WithTop ℝ) ≤
        (if z ∈ C then (bregmanDistance g z y : WithTop ℝ) else ⊤)) at hu
  have hx : x ∈ C := by
    by_contra h
    exact hu.1 (if_neg h)
  refine ⟨hx, fun z hz ↦ ?_⟩
  have h := hu.2 z
  rw [if_pos hx, if_pos hz, ← WithTop.coe_add, WithTop.coe_le_coe] at h
  simp only [bregmanDistance] at h
  rw [show z - y = (z - x) + (x - y) by module, inner_add_right] at h
  rw [inner_add_left]
  linarith

private theorem zone_gradient_support {n : ℕ} {C C0 : Set (Space n)}
    {g : Space n → WithTop ℝ} (hg : IsBregmanFunction C C0 g)
    {w : Space n} (hw : w ∈ C0) (z : Space n) (hz : z ∈ C) :
    0 ≤ (g z).untopD 0 - (g w).untopD 0 - inner ℝ (grad g w) (z - w) := by
  have hzero : 0 ∈ bregmanPartialSubdifferential hg w hw w := by
    rw [bregmanPartialSubdifferential_eq_singleton hg hw hw, sub_self]
    exact Set.mem_singleton _
  have h := (g_support_of_mem_partial hg hw hzero).2 z hz
  rw [zero_add] at h
  linarith

/-- Zone coercivity excludes affine supports at boundary points of the Bregman zone. -/
private theorem not_mem_dom_of_boundary_zone_coercive
    {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g)
    (hzone : IsZoneCoerciveBregman C0 (grad g)) {x y : EuclideanSpace ℝ (Fin n)}
    (hxC : x ∈ C) (hxnot : x ∉ C0) (hy : y ∈ C0) :
    x ∉ (bregmanPartialSubdifferential hg y hy).dom := by
  rw [SetValuedOperator.mem_dom_iff]
  rintro ⟨u, hu⟩
  obtain ⟨w, hwC0, hwgrad⟩ := hzone (u + grad g y)
  have hwC : w ∈ C := by
    rw [hg.zone_eq_interior] at hwC0
    exact interior_subset hwC0
  have hwne : x ≠ w := by
    intro h
    apply hxnot
    rwa [h]
  have hsx := (g_support_of_mem_partial hg hy hu).2 w hwC
  rw [← hwgrad] at hsx
  have hsw := zone_gradient_support hg hwC0 x hxC
  have heq : (g x).untopD 0 = (g w).untopD 0 + inner ℝ (grad g w) (x - w) := by
    rw [show x - w = -(w - x) by module, inner_neg_right] at hsw
    have hneg : inner ℝ (grad g w) (x - w) = -inner ℝ (grad g w) (w - x) := by
      rw [show x - w = -(w - x) by module, inner_neg_right]
    rw [hneg]
    linarith
  let m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w
  have hstrict : (g m).untopD 0 < ((g x).untopD 0 + (g w).untopD 0) / 2 := by
    have h := hg.strictConvex_on.2 hxC hwC hwne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    convert h using 1 <;> simp [m] <;> ring
  have hm : m ∈ C := hg.convex hxC hwC (by norm_num) (by norm_num) (by norm_num)
  have hsupport := zone_gradient_support hg hwC0 m hm
  have hlower : ((g x).untopD 0 + (g w).untopD 0) / 2 ≤ (g m).untopD 0 := by
    dsimp [m] at hsupport ⊢
    rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w - w =
      (1 / 2 : ℝ) • (x - w) by module, real_inner_smul_right] at hsupport
    linarith
  linarith

/-- Boundary coercivity excludes affine supports at boundary points of the Bregman zone. -/
private theorem not_mem_dom_of_boundary_boundary_coercive
    {n : ℕ} (C C0 : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g)
    (hboundary : IsBoundaryCoerciveBregman C C0 (grad g))
    {x y : EuclideanSpace ℝ (Fin n)}
    (hxC : x ∈ C) (hxnot : x ∉ C0) (hy : y ∈ C0) :
    x ∉ (bregmanPartialSubdifferential hg y hy).dom := by
  rw [SetValuedOperator.mem_dom_iff]
  rintro ⟨u, hu⟩
  have hsupp := (g_support_of_mem_partial hg hy hu).2
  have hyint : y ∈ interior C := by
    rwa [← hg.zone_eq_interior]
  have hxfront : x ∈ frontier C := by
    apply (mem_frontier_iff_notMem_interior hxC).2
    rwa [← hg.zone_eq_interior]
  let xk : ℕ → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ x + ((k + 1 : ℝ)⁻¹) • (y - x)
  have hxk : ∀ k, xk k ∈ C0 := by
    intro k
    rw [hg.zone_eq_interior]
    apply hg.convex.add_smul_sub_mem_interior hxC hyint
    constructor
    · positivity
    · rw [inv_le_one₀]
      · norm_num
      · positivity
  have hxktend : Filter.Tendsto xk Filter.atTop (nhds x) := by
    have ht : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
      simpa [one_div, Nat.cast_add, add_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0))
    have hsmul : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹) • (y - x)) Filter.atTop (nhds 0) := by
      simpa using ht.smul_const (y - x)
    simpa [xk] using (tendsto_const_nhds.add hsmul)
  have htop := hboundary xk x hxk hxktend hxfront y hy
  have hlower : ∀ k : ℕ,
      (1 - ((k + 1 : ℝ)⁻¹) : ℝ) * inner ℝ (u + grad g y) (y - x) ≤
        inner ℝ (grad g (xk k)) (y - xk k) := by
    intro k
    let t : ℝ := ((k + 1 : ℝ)⁻¹)
    have htpos : 0 < t := by
      dsimp [t]
      positivity
    have htone : t ≤ 1 := by
      dsimp [t]
      rw [inv_le_one₀]
      · norm_num
      · positivity
    have h1 := hsupp (xk k) (by
      have := hxk k
      rw [hg.zone_eq_interior] at this
      exact interior_subset this)
    have h2 := zone_gradient_support hg (hxk k) x hxC
    have hgrad : inner ℝ (u + grad g y) (y - x) ≤
        inner ℝ (grad g (xk k)) (y - x) := by
      have hraw : t * inner ℝ (u + grad g y) (y - x) ≤
          t * inner ℝ (grad g (xk k)) (y - x) := by
        have hxa : xk k - x = t • (y - x) := by dsimp [xk, t]; module
        have hax : x - xk k = -t • (y - x) := by dsimp [xk, t]; module
        rw [hxa, real_inner_smul_right] at h1
        rw [hax, real_inner_smul_right] at h2
        linarith
      nlinarith [hraw]
    have hfactor : 0 ≤ 1 - t := by linarith
    have := mul_le_mul_of_nonneg_left hgrad hfactor
    dsimp [xk]
    rw [show y - (x + t • (y - x)) = (1 - t) • (y - x) by module,
      real_inner_smul_right]
    exact this
  let L : ℝ := min 0 (inner ℝ (u + grad g y) (y - x))
  have hbound : ∀ k : ℕ, 1 ≤ k → L ≤ inner ℝ (grad g (xk k)) (y - xk k) := by
    intro k hk
    have hden : (2 : ℝ) ≤ (k : ℝ) + 1 := by
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have ht : ((k + 1 : ℝ)⁻¹) ≤ 1 / 2 := by
      calc
        ((k + 1 : ℝ)⁻¹) = 1 / ((k : ℝ) + 1) := by rw [one_div]
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
    have hnonneg : 0 ≤ 1 - ((k + 1 : ℝ)⁻¹ : ℝ) := by linarith
    have hhalf : 1 / 2 ≤ 1 - ((k + 1 : ℝ)⁻¹ : ℝ) := by linarith
    have h := hlower k
    by_cases hp : 0 ≤ inner ℝ (u + grad g y) (y - x)
    · dsimp [L]
      rw [min_eq_left hp]
      have : 0 ≤ inner ℝ (grad g (xk k)) (y - xk k) := le_trans (mul_nonneg hnonneg hp) h
      exact this
    · have hp' : inner ℝ (u + grad g y) (y - x) ≤ 0 := le_of_not_ge hp
      dsimp [L]
      rw [min_eq_right (by linarith)]
      have hbase : inner ℝ (u + grad g y) (y - x) ≤
          (1 - ((k + 1 : ℝ)⁻¹)) * inner ℝ (u + grad g y) (y - x) := by
        nlinarith [show 0 ≤ ((k + 1 : ℝ)⁻¹ : ℝ) by positivity]
      exact le_trans hbase h
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atBot.mp htop (L - 1)
  let k := max N 1
  have hbelow := hN k (le_max_left _ _)
  have habove := hbound k (le_max_right _ _)
  linarith
private theorem exact_partial_dom {n : ℕ}
    (C C0 : Set (Space n)) (g : Space n → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g)
    (hcoercive : IsZoneCoerciveBregmanFunction C C0 g hg ∨
      IsBoundaryCoerciveBregmanFunction C C0 g hg)
    (y : Space n) (hy : y ∈ C0) :
    (bregmanPartialSubdifferential hg y hy).dom = C0 := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨u, hu⟩ := (SetValuedOperator.mem_dom_iff _ _).mp hx
    have hxC := (g_support_of_mem_partial hg hy hu).1
    by_contra hx0
    rcases hcoercive with hzone | hboundary
    · exact not_mem_dom_of_boundary_zone_coercive C C0 g hg hzone hxC hx0 hy hx
    · exact not_mem_dom_of_boundary_boundary_coercive C C0 g hg hboundary hxC hx0 hy hx
  · intro x hx
    apply (SetValuedOperator.mem_dom_iff _ _).mpr
    exact ⟨grad g x - grad g y, by
      rw [bregmanPartialSubdifferential_eq_singleton hg hx hy]
      exact Set.mem_singleton _⟩

theorem strict_gradient_monotone_on_C0 {n : ℕ}
    {C C0 : Set (EuclideanSpace ℝ (Fin n))}
    {g : Space n → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g)
    {x z : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C0) (hz : z ∈ C0) (hxz : x ≠ z) :
    0 < inner ℝ (grad g x - grad g z) (x - z) := by
  have hC0_subset : C0 ⊆ C := hg.zone_eq_interior ▸ interior_subset
  have support {w : Space n} (hw : w ∈ C0) {v : Space n} (hv : v ∈ C) :
      (g w).untopD 0 + inner ℝ (grad g w) (v - w) ≤ (g v).untopD 0 := by
    have h := zone_gradient_support hg hw v hv
    linarith
  have hsupportx {v : Space n} (hv : v ∈ C) := support hx hv
  have hsupportz {v : Space n} (hv : v ∈ C) := support hz hv
  have hnonneg : 0 ≤ inner ℝ (grad g x - grad g z) (x - z) := by
    have hxz' := hsupportx (hC0_subset hz)
    have hzx' := hsupportz (hC0_subset hx)
    rw [show x - z = -(z - x) by module, inner_neg_right] at hzx'
    rw [show x - z = -(z - x) by module, inner_sub_left,
      inner_neg_right, inner_neg_right]
    linarith
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have hxz' := hsupportx (hC0_subset hz)
  have hzx' := hsupportz (hC0_subset hx)
  rw [show x - z = -(z - x) by module, inner_neg_right] at hzx'
  have hgrad_eq : (g z).untopD 0 - (g x).untopD 0 = inner ℝ (grad g x) (z - x) := by
    rw [show x - z = -(z - x) by module, inner_sub_left,
      inner_neg_right, inner_neg_right] at hzero
    linarith
  have hmid := hsupportx (hg.convex (hC0_subset hx) (hC0_subset hz)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num))
  have hstrict := hg.strictConvex_on.2 (hC0_subset hx) (hC0_subset hz) hxz
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid' : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z - x =
      (1 / 2 : ℝ) • (z - x) := by
    module
  rw [hmid'] at hmid
  rw [real_inner_smul_right] at hmid
  simp only [smul_eq_mul] at hstrict
  nlinarith

/-- Any two zeros of the exact Bregman subproblem in the Bregman zone coincide. -/
theorem exact_bregman_zero_unique {n : ℕ}
    (C C0 V : Set (EuclideanSpace ℝ (Fin n))) (g : Space n → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g)
    (hatT : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hhatT : SetValuedOperator.IsMaximalMonotone hatT)
    (lambda : ℝ) (hlower : 0 < lambda) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ C0)
    {x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ C0 ∩ V) (hz : z ∈ C0 ∩ V)
    (hx0 : 0 ∈ operatorAdd (operatorAdd hatT (normalCone V))
      (operatorScale lambda (bregmanPartialSubdifferential hg y hy)) x)
    (hz0 : 0 ∈ operatorAdd (operatorAdd hatT (normalCone V))
      (operatorScale lambda (bregmanPartialSubdifferential hg y hy)) z) :
    z = x := by
  change ∃ sx ∈ operatorAdd hatT (normalCone V) x,
    ∃ qx ∈ operatorScale lambda
      (bregmanPartialSubdifferential hg y hy) x, 0 = sx + qx at hx0
  change ∃ sz ∈ operatorAdd hatT (normalCone V) z,
    ∃ qz ∈ operatorScale lambda
      (bregmanPartialSubdifferential hg y hy) z, 0 = sz + qz at hz0
  rcases hx0 with ⟨sx, hsx, qx, hqx, hzerox⟩
  rcases hz0 with ⟨sz, hsz, qz, hqz, hzeroz⟩
  change ∃ ax ∈ hatT x, ∃ wx ∈ normalCone V x, sx = ax + wx at hsx
  change ∃ az ∈ hatT z, ∃ wz ∈ normalCone V z, sz = az + wz at hsz
  rcases hsx with ⟨ax, hax, wx, hwx, hsx⟩
  rcases hsz with ⟨az, haz, wz, hwz, hsz⟩
  rw [Set.mem_normalCone_iff_forall] at hwx hwz
  change 0 ≤ lambda ∧ ∃ px ∈ bregmanPartialSubdifferential hg y hy x,
    qx = lambda • px at hqx
  change 0 ≤ lambda ∧ ∃ pz ∈ bregmanPartialSubdifferential hg y hy z,
    qz = lambda • pz at hqz
  rcases hqx with ⟨hposx, px, hpx, hqxeq⟩
  rcases hqz with ⟨hposz, pz, hpz, hqzeq⟩
  have hpx' : px = grad g x - grad g y := by
    rw [bregmanPartialSubdifferential_eq_singleton hg hx.1 hy] at hpx
    simpa using hpx
  have hpz' : pz = grad g z - grad g y := by
    rw [bregmanPartialSubdifferential_eq_singleton hg hz.1 hy] at hpz
    simpa using hpz
  subst px
  subst pz
  subst qx
  subst qz
  subst sx
  subst sz
  have hzerox' : ax + wx + lambda • (grad g x - grad g y) = 0 := by
    simpa [add_assoc] using hzerox.symm
  have hzeroz' : az + wz + lambda • (grad g z - grad g y) = 0 := by
    simpa [add_assoc] using hzeroz.symm
  by_contra hzx
  have hTmono : 0 ≤ inner ℝ (az - ax) (z - x) := hhatT.1 az haz ax hax
  have hwz' : inner ℝ wz (x - z) ≤ 0 := by simpa [real_inner_comm] using hwz.2 x hx.2
  have hwx' : inner ℝ wx (z - x) ≤ 0 := by simpa [real_inner_comm] using hwx.2 z hz.2
  have hNmono : 0 ≤ inner ℝ (wz - wx) (z - x) := by
    rw [show x - z = -(z - x) by module, inner_neg_right] at hwz'
    rw [inner_sub_left]
    linarith
  have hgrad : 0 < inner ℝ (grad g z - grad g x) (z - x) :=
    strict_gradient_monotone_on_C0 hg hz.1 hx.1 hzx
  have hlgrad : 0 < lambda * inner ℝ (grad g z - grad g x) (z - x) :=
    mul_pos hlower hgrad
  have hvec : (az - ax) + (wz - wx) + lambda • (grad g z - grad g x) = 0 := by
    calc
      (az - ax) + (wz - wx) + lambda • (grad g z - grad g x) =
          (az + wz + lambda • (grad g z - grad g y)) -
            (ax + wx + lambda • (grad g x - grad g y)) := by module
      _ = 0 := by rw [hzeroz', hzerox']; module
  have hscalar := congrArg (fun v => inner ℝ v (z - x)) hvec
  dsimp at hscalar
  simp only [inner_zero_left] at hscalar
  rw [inner_add_left, inner_add_left, real_inner_smul_left] at hscalar
  nlinarith

/-- Extend a continuous convex function on a closed convex set by plus infinity. -/
private noncomputable def closedDomainValue {E : Type*} (C : Set E) (f : E → ℝ) (x : E) :
    Ioi (⊥ : EReal) := by
  classical
  exact ⟨if x ∈ C then (f x : EReal) else ⊤, by
    by_cases hx : x ∈ C <;> simp [hx]⟩

private theorem closedDomainValue_gammaZero {n : ℕ} {C : Set (Space n)}
    {f : Space n → ℝ} (hne : C.Nonempty) (hC : IsClosed C)
    (hcont : ContinuousOn f C) (hconv : ConvexOn ℝ C f) :
    closedDomainValue C f ∈ ERealFunction.gammaZero (Space n) := by
  classical
  have hdom : ERealFunction.effectiveDomain (closedDomainValue C f) = C := by
    ext x
    by_cases hx : x ∈ C <;>
      simp [ERealFunction.mem_effectiveDomain_iff, closedDomainValue, hx]
  rw [ERealFunction.mem_gammaZero_iff, hdom]
  constructor
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    by_cases hr : r = ⊤
    · simp [hr]
    · have heq : (fun x ↦ ((closedDomainValue C f x : Ioi (⊥ : EReal)) : EReal)) ⁻¹' Iic r =
          C ∩ (fun x ↦ (f x : EReal)) ⁻¹' Iic r := by
        ext x
        by_cases hx : x ∈ C <;> simp [closedDomainValue, hx, hr]
      rw [heq]
      exact (continuous_coe_real_ereal.comp_continuousOn hcont).preimage_isClosed_of_isClosed
        hC isClosed_Iic
  · refine ⟨hne, hdom.ge, ?_⟩
    intro x hx z hz t ht ht'
    have hs : 0 ≤ 1 - t := by linarith
    have hm := hconv.1 hx hz ht.le hs (by ring)
    have h := hconv.2 hx hz ht.le hs (by ring)
    simp only [closedDomainValue, if_pos hx, if_pos hz, if_pos hm]
    exact_mod_cast h

private theorem closedDomainValue_subgradient_iff {n : ℕ} {C : Set (Space n)}
    {f : Space n → ℝ} (hne : C.Nonempty) {x u : Space n} :
    u ∈ ERealFunction.subdifferential (closedDomainValue C f) x ↔
      x ∈ C ∧ ∀ z ∈ C, f x + inner ℝ u (z - x) ≤ f z := by
  classical
  rw [ERealFunction.mem_subdifferential_iff]
  change (∀ z, (inner ℝ (z - x) u : EReal) +
    (if x ∈ C then (f x : EReal) else ⊤) ≤
      (if z ∈ C then (f z : EReal) else ⊤)) ↔ _
  by_cases hx : x ∈ C
  · simp only [hx, if_true, true_and]
    constructor
    · intro h z hz
      have h' := h z
      rw [if_pos hz, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm, add_comm] at h'
      exact h'
    · intro h z
      by_cases hz : z ∈ C
      · rw [if_pos hz, ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_comm, add_comm]
        exact h z hz
      · simp [hz]
  · simp only [hx, if_false, false_and, iff_false]
    intro h
    obtain ⟨z, hz⟩ := hne
    simpa [hz] using h z

private theorem exact_partial_maximal {n : ℕ} {C C0 : Set (Space n)}
    {g : Space n → WithTop ℝ} (hg : IsBregmanFunction C C0 g) {y : Space n} (hy : y ∈ C0) :
    IsMaximalMonotone (bregmanPartialSubdifferential hg y hy) := by
  classical
  have hyC : y ∈ C := interior_subset (hg.zone_eq_interior ▸ hy)
  have hne : C.Nonempty := ⟨y, hyC⟩
  have hcont : ContinuousOn (fun z ↦ bregmanDistance g z y) C := by
    unfold bregmanDistance
    exact (hg.continuous_on.sub continuousOn_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
  have hconv : ConvexOn ℝ C (fun z ↦ bregmanDistance g z y) := by
    refine ⟨hg.convex, ?_⟩
    intro x hx z hz a b ha hb hab
    have h := hg.strictConvex_on.convexOn.2 hx hz ha hb hab
    simp only [bregmanDistance, smul_eq_mul]
    rw [show a • x + b • z - y = a • (x - y) + b • (z - y) by
      have hscale : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
      calc
        _ = a • x + b • z - (a • y + b • y) := by rw [hscale]
        _ = _ := by module, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [smul_eq_mul] at h
    have hconst := congrArg (fun s : ℝ ↦ s * (g y).untopD 0) hab
    simp only [add_mul, one_mul] at hconst
    linarith only [h, hconst]
  convert ERealFunction.subdifferential_isMaximalMonotone_of_mem_gammaZero
    (closedDomainValue_gammaZero hne hg.closed hcont hconv) using 1
  ext x u
  rw [closedDomainValue_subgradient_iff hne]
  change ((if x ∈ C then (bregmanDistance g x y : WithTop ℝ) else ⊤) ≠ ⊤ ∧
    ∀ z, (if x ∈ C then (bregmanDistance g x y : WithTop ℝ) else ⊤) +
      (inner ℝ u (z - x) : WithTop ℝ) ≤
        (if z ∈ C then (bregmanDistance g z y : WithTop ℝ) else ⊤)) ↔ _
  by_cases hx : x ∈ C
  · simp only [hx, if_true, true_and]
    constructor
    · rintro ⟨_, h⟩ z hz
      simpa only [if_pos hz, ← WithTop.coe_add, WithTop.coe_le_coe] using h z
    · intro h
      refine ⟨by simp, fun z ↦ ?_⟩
      by_cases hz : z ∈ C
      · simpa only [if_pos hz, ← WithTop.coe_add, WithTop.coe_le_coe] using h z hz
      · simp [hz]
  · simp [hx]

private theorem exact_normal_maximal {n : ℕ} {V : Set (Space n)}
    (hne : V.Nonempty) (hVclosed : IsClosed V) (hVconvex : Convex ℝ V) :
    IsMaximalMonotone (normalCone V) := by
  have hconv : ConvexOn ℝ V (fun _ : Space n ↦ (0 : ℝ)) := ⟨hVconvex, by simp⟩
  convert ERealFunction.subdifferential_isMaximalMonotone_of_mem_gammaZero
    (closedDomainValue_gammaZero hne hVclosed continuousOn_const hconv) using 1
  ext x u
  rw [Set.mem_normalCone_iff_forall, closedDomainValue_subgradient_iff hne]
  simp only [zero_add, real_inner_comm u]

private theorem exact_operatorAdd_eq {n : ℕ}
    (A B : SetValuedOperator (Space n) (Space n)) : operatorAdd A B = A + B := by
  ext x u
  change (∃ a ∈ A x, ∃ b ∈ B x, u = a + b) ↔ u ∈ A x + B x
  simp only [Set.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩⟩

private theorem exact_operatorScale_eq {n : ℕ} (a : ℝ) (ha : 0 ≤ a)
    (B : SetValuedOperator (Space n) (Space n)) : operatorScale a B = a • B := by
  ext x u
  change (0 ≤ a ∧ ∃ b ∈ B x, u = a • b) ↔ u ∈ a • B x
  simp only [ha, true_and, Set.mem_smul_set]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h.symm⟩⟩


theorem exact_bregman_proximal_subproblem_external {n : ℕ}
    (C C0 V : Set (EuclideanSpace ℝ (Fin n))) (g : Space n → WithTop ℝ)
    (hg : IsBregmanFunction C C0 g)
    (hatT : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hidentity : T = operatorAdd hatT (normalCone V))
    (hhatT : SetValuedOperator.IsMaximalMonotone hatT)
    (hdomClosed : IsClosed hatT.dom) (hCdom : C ⊆ interior hatT.dom)
    (hVclosed : IsClosed V) (hVconvex : Convex ℝ V) (hzone : (C0 ∩ V).Nonempty)
    (hsolution : (variationalInequalitySolutions T C).Nonempty)
    (hcoercive : IsZoneCoerciveBregmanFunction C C0 g hg ∨
      (IsBoundaryCoerciveBregmanFunction C C0 g hg ∧ ∀ x ∈ C, gapFunction T C x < ⊤))
    (lambda : ℝ) (hlower : 0 < lambda) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ C0) :
    ∃! x, x ∈ C0 ∩ V ∧ 0 ∈ operatorAdd (operatorAdd hatT (normalCone V))
      (operatorScale lambda (bregmanPartialSubdifferential hg y hy)) x := by
  obtain ⟨x, hx, hx0⟩ : ∃ x, x ∈ C0 ∩ V ∧ 0 ∈ operatorAdd (operatorAdd hatT (normalCone V))
      (operatorScale lambda (bregmanPartialSubdifferential hg y hy)) x := by
    -- The two sum qualifications use the same point in the zone and in V.
    let P := bregmanPartialSubdifferential hg y hy
    let A := hatT + normalCone V
    let B := A + lambda • P
    have hPdom : P.dom = C0 := exact_partial_dom C C0 g hg
      (hcoercive.imp id And.left) y hy
    have hC0C : C0 ⊆ C := hg.zone_eq_interior ▸ interior_subset
    obtain ⟨v, hv0, hvV⟩ := hzone
    have hPmax : IsMaximalMonotone (lambda • P) :=
      positive_scaled_maximal_monotone (exact_partial_maximal hg hy) hlower
    have hscaledDom : (lambda • P).dom = C0 := by
      rw [← hPdom]
      ext w
      simp only [mem_dom_iff]
      constructor
      · rintro ⟨u, hu⟩
        change u ∈ lambda • P w at hu
        obtain ⟨q, hq, _⟩ := Set.mem_smul_set.mp hu
        exact ⟨q, hq⟩
      · rintro ⟨q, hq⟩
        exact ⟨lambda • q, Set.mem_smul_set.mpr ⟨q, hq, rfl⟩⟩
    have hNmax := exact_normal_maximal ⟨v, hvV⟩ hVclosed hVconvex
    have hvN : 0 ∈ normalCone V v :=
      Set.mem_normalCone_iff_forall.mpr ⟨hvV, by simp⟩
    have hint : v ∈ interior (lambda • P).dom := by
      rw [hscaledDom, interior_eq_iff_isOpen.mpr (hg.zone_eq_interior.symm ▸ isOpen_interior)]
      exact hv0
    have hsum := (isMaximalMonotone_iff_maximal_isMonotone _).mp hPmax |>.add_of_interior_dom_inter_dom_nonempty
      ((isMaximalMonotone_iff_maximal_isMonotone _).mp hNmax)
      ⟨v, hint, (mem_dom_iff _ _).mpr ⟨0, hvN⟩⟩
    obtain ⟨pv, hpv⟩ := (mem_dom_iff _ _).mp (interior_subset hint)
    have hvsum : v ∈ (lambda • P + normalCone V).dom :=
      (mem_dom_iff _ _).mpr ⟨pv + 0, Set.mem_add.mpr ⟨pv, hpv, 0, hvN, rfl⟩⟩
    have hBmax : IsMaximalMonotone B := by
      apply (isMaximalMonotone_iff_maximal_isMonotone _).mpr
      have h := Maximal.add_of_interior_dom_inter_dom_nonempty
        ((isMaximalMonotone_iff_maximal_isMonotone _).mp hhatT)
        hsum ⟨v, hCdom (hC0C hv0), hvsum⟩
      simpa only [B, A, add_assoc, add_comm (lambda • P) (normalCone V)] using h
    have unpack {x u : Space n} (hu : u ∈ B x) :
        x ∈ C0 ∩ V ∧ ∃ b ∈ T x, u = b + lambda • (grad g x - grad g y) := by
      obtain ⟨b, hb, r, hr, rfl⟩ := Set.mem_add.mp hu
      obtain ⟨q, hq, rfl⟩ := Set.mem_smul_set.mp hr
      have hxC0 : x ∈ C0 := hPdom ▸ (mem_dom_iff P x).mpr ⟨q, hq⟩
      have hxV : x ∈ V := by
        obtain ⟨_, _, w, hw, _⟩ := Set.mem_add.mp hb
        exact (Set.mem_normalCone_iff_forall.mp hw).1
      change q ∈ bregmanPartialSubdifferential hg y hy x at hq
      rw [bregmanPartialSubdifferential_eq_singleton hg hxC0 hy] at hq
      obtain rfl := Set.mem_singleton_iff.mp hq
      exact ⟨⟨hxC0, hxV⟩, b, by simpa [hidentity, exact_operatorAdd_eq, A] using hb, rfl⟩
    obtain ⟨z, hzC, uz, huz, hvi⟩ := hsolution
    have huzA : uz ∈ A z := by simpa [A, hidentity, exact_operatorAdd_eq] using huz
    -- Center the regularized zeros at a solution of the original variational inequality.
    let rho : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hrho (k : ℕ) : 0 < rho k := by dsimp [rho]; positivity
    have hreg (k : ℕ) : ∃ x : Space n, (rho k)⁻¹ • (z - x) ∈ B x := by
      obtain ⟨x, hx⟩ := resolvent_exists_of_maximal_monotone B hBmax (rho k) (hrho k) z
      obtain ⟨u, hu, heq⟩ := (mem_resolvent_smul_iff B (rho k) z x).mp hx
      have hsub : z - x = rho k • u := by rw [← heq]; module
      refine ⟨x, ?_⟩
      rwa [hsub, smul_smul, inv_mul_cancel₀ (hrho k).ne', one_smul]
    choose x hx using hreg
    have hxC0 (k : ℕ) : x k ∈ C0 := (unpack (hx k)).1.1
    have hD (k : ℕ) : bregmanDistance g z (x k) ≤ bregmanDistance g z y := by
      obtain ⟨_, b, hb, hval⟩ := unpack (hx k)
      have hbA : b ∈ A (x k) := by simpa [A, hidentity, exact_operatorAdd_eq] using hb
      have hmono : IsMonotone A := IsMonotone.pointwiseSum hhatT.1 hNmax.1
      have hlin : 0 ≤ inner ℝ b (x k - z) := by
        have h := hmono b hbA uz huzA
        rw [inner_sub_left] at h
        linarith [hvi (x k) (hC0C (hxC0 k))]
      have hneg : inner ℝ ((rho k)⁻¹ • (z - x k)) (x k - z) ≤ 0 := by
        rw [show z - x k = -(x k - z) by module, real_inner_smul_left, inner_neg_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hrho k).le)
          (neg_nonpos.mpr real_inner_self_nonneg)
      rw [hval, inner_add_left, real_inner_smul_left] at hneg
      have hgrad : inner ℝ (grad g (x k) - grad g y) (x k - z) ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) hlower
      have hnonneg := zone_gradient_support hg hy (x k) (hC0C (hxC0 k))
      have hid' : bregmanDistance g z (x k) + bregmanDistance g (x k) y -
          bregmanDistance g z y = inner ℝ (grad g (x k) - grad g y) (x k - z) := by
        simp only [bregmanDistance, grad, inner_sub_left, inner_sub_right]
        ring
      change 0 ≤ bregmanDistance g (x k) y at hnonneg
      linarith
    let S := {w | w ∈ C0 ∧ bregmanDistance g z w ≤ bregmanDistance g z y}
    have hS := (hg.bounded_level_sets z hzC (bregmanDistance g z y)).isCompact_closure
    obtain ⟨w, _, l, hl, hw⟩ := hS.tendsto_subseq
      (fun k ↦ subset_closure (show x k ∈ S from ⟨hxC0 k, hD k⟩))
    have hcoeff : Tendsto (fun k ↦ (rho k)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa only [rho, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
    have hres : Tendsto (fun k ↦ (rho (l k))⁻¹ • (z - x (l k))) atTop (𝓝 (0 : Space n)) := by
      have hs : Tendsto (fun k ↦ (rho (l k))⁻¹) atTop (𝓝 (0 : ℝ)) :=
        hcoeff.comp hl.tendsto_atTop
      have hd : Tendsto (fun k ↦ z - x (l k)) atTop (𝓝 (z - w)) :=
        tendsto_const_nhds.sub hw
      simpa only [zero_smul] using hs.smul hd
    have hwzero : 0 ∈ B w := by
      apply mem_of_monotonically_related_to_graph hBmax
      intro t u hu
      have htend := (hres.sub (tendsto_const_nhds (x := u))).inner (𝕜 := ℝ)
        (hw.sub (tendsto_const_nhds (x := t)))
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend
        (fun k ↦ hBmax.1 _ (hx (l k)) u hu)
    refine ⟨w, (unpack hwzero).1, ?_⟩
    simpa only [exact_operatorAdd_eq, exact_operatorScale_eq lambda hlower.le, B, A, P] using hwzero
  refine ⟨x, ⟨hx, hx0⟩, ?_⟩
  intro z hz
  exact exact_bregman_zero_unique C C0 V g hg hatT hhatT lambda hlower y hy
    hx hz.1 hx0 hz.2
