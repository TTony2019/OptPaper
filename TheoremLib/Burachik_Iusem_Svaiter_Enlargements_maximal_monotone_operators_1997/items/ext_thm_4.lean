import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_7
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_8
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_5

open Filter Set Topology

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
theorem bregman_subdifferential_domain_external {n : ℕ}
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
