import Mathlib
import Foundation.Convex.NormalCone
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_6

open Set Filter Topology

noncomputable section

local notation "Space" n:arg => EuclideanSpace ℝ (Fin n)

private theorem convexOn_bregmanDistance {n : ℕ} {C C0 : Set (Space n)}
    {g : (Space n) → WithTop ℝ} (hg : IsBregmanFunction C C0 g) (y : (Space n)) :
    ConvexOn ℝ C (fun z ↦ bregmanDistance g z y) := by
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

private def distanceOn {n : ℕ} (C : Set (Space n))
    (g : (Space n) → WithTop ℝ) (y z : (Space n)) : WithTop ℝ := by
  classical
  exact if z ∈ C then (bregmanDistance g z y : WithTop ℝ) else ⊤

private theorem convexEpigraph_distanceOn {n : ℕ} {C C0 : Set (Space n)}
    {g : (Space n) → WithTop ℝ} (hg : IsBregmanFunction C C0 g) (y : (Space n)) :
    Convex ℝ {p : (Space n) × ℝ | distanceOn C g y p.1 ≤ (p.2 : WithTop ℝ)} := by
  classical
  convert (convexOn_bregmanDistance hg y).convex_epigraph using 1
  ext ⟨z, r⟩
  by_cases hz : z ∈ C <;> simp [distanceOn, hz]

/-- Subdifferential in the first argument of the Bregman distance on `C × C0`. -/
def bregmanPartialSubdifferential {n : ℕ} {C C0 : Set (Space n)}
    {g : (Space n) → WithTop ℝ} (hg : IsBregmanFunction C C0 g) (y : (Space n)) (_hy : y ∈ C0) :
    SetValuedOperator (Space n) (Space n) :=
  extendedSubdifferential (distanceOn C g y) (convexEpigraph_distanceOn hg y)

private theorem mem_bregmanPartialSubdifferential {n : ℕ}
    {C C0 : Set (Space n)} {g : (Space n) → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g) {x y u : (Space n)} (hx : x ∈ C) (hy : y ∈ C0) :
    u ∈ bregmanPartialSubdifferential hg y hy x ↔
      ∀ z ∈ C, bregmanDistance g x y + inner ℝ u (z - x) ≤ bregmanDistance g z y := by
  classical
  change (distanceOn C g y x ≠ ⊤ ∧ ∀ z,
    distanceOn C g y x + (inner ℝ u (z - x) : WithTop ℝ) ≤ distanceOn C g y z) ↔ _
  simp only [distanceOn, if_pos hx]
  constructor
  · rintro ⟨_, h⟩ z hz
    simpa [hz, ← WithTop.coe_add] using h z
  · intro h
    refine ⟨by simp, ?_⟩
    intro z
    by_cases hz : z ∈ C
    · simpa [hz, ← WithTop.coe_add] using h z hz
    · simp [hz]

private theorem hasDerivAt_distance_line {n : ℕ}
    {g : (Space n) → WithTop ℝ} {x y : (Space n)}
    (hd : DifferentiableAt ℝ (fun z ↦ (g z).untopD 0) x) (d : (Space n)) :
    HasDerivAt (fun t : ℝ ↦ bregmanDistance g (x + t • d) y)
      (inner ℝ (gradient (fun z ↦ (g z).untopD 0) x -
        gradient (fun z ↦ (g z).untopD 0) y) d) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa only [id_eq, one_smul, zero_add, Pi.add_apply] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (x := (0 : ℝ))).smul_const d)
  have hg' := (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).comp_hasDerivAt_of_eq 0 hline
    (by simp)
  let v := gradient (fun z ↦ (g z).untopD 0) y
  have hlin : HasDerivAt (fun t : ℝ ↦ inner ℝ v (x + t • d - y)) (inner ℝ v d) 0 := by
    simpa [Pi.sub_apply] using
      (hasDerivAt_const (0 : ℝ) v).inner ℝ (hline.sub (hasDerivAt_const (0 : ℝ) y))
  simpa [bregmanDistance, v, Function.comp_def, Pi.sub_apply, inner_sub_left] using
    (hg'.sub (hasDerivAt_const (0 : ℝ) ((g y).untopD 0))).sub hlin

/-- At a differentiability point in `C`, the partial subgradients are the gradient difference
plus the normals to `C`. -/
theorem mem_bregmanPartialSubdifferential_iff_sub_mem_normalCone {n : ℕ}
    {C C0 : Set (Space n)} {g : (Space n) → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g) {x y u : (Space n)} (hx : x ∈ C) (hy : y ∈ C0)
    (hd : DifferentiableAt ℝ (fun z ↦ (g z).untopD 0) x) :
    u ∈ bregmanPartialSubdifferential hg y hy x ↔
      u - (gradient (fun z ↦ (g z).untopD 0) x -
        gradient (fun z ↦ (g z).untopD 0) y) ∈ Set.normalCone C x := by
  let v := gradient (fun z ↦ (g z).untopD 0) x - gradient (fun z ↦ (g z).untopD 0) y
  rw [mem_bregmanPartialSubdifferential hg hx hy, Set.mem_normalCone_iff_forall]
  change _ ↔ x ∈ C ∧ ∀ z ∈ C, inner ℝ (z - x) (u - v) ≤ 0
  rw [and_iff_right hx]
  have hnormal (z : Space n) :
      inner ℝ (z - x) (u - v) ≤ 0 ↔ inner ℝ u (z - x) ≤ inner ℝ v (z - x) := by
    rw [inner_sub_right, sub_nonpos, real_inner_comm u (z - x), real_inner_comm v (z - x)]
  simp only [hnormal]
  constructor
  · intro hu z hz
    have hderiv := hasDerivAt_distance_line (y := y) hd (z - x)
    change HasDerivAt _ (inner ℝ v (z - x)) _ at hderiv
    apply ge_of_tendsto hderiv.tendsto_slope_zero_right
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht1
    have ht' : 0 < t := ht
    have hxt : x + t • (z - x) ∈ C := by
      apply hg.convex.segment_subset hx hz
      rw [segment_eq_image' ℝ]
      exact ⟨t, ⟨ht'.le, ht1.le⟩, rfl⟩
    have h := hu _ hxt
    rw [show x + t • (z - x) - x = t • (z - x) by module, real_inner_smul_right] at h
    simp only [zero_smul, add_zero, zero_add]
    rw [smul_eq_mul, le_inv_mul_iff₀ ht']
    linarith
  · intro hn z hz
    let line := AffineMap.lineMap (k := ℝ) x z
    let φ := (fun w ↦ bregmanDistance g w y) ∘ line
    have hconv : ConvexOn ℝ (line ⁻¹' C) φ := (convexOn_bregmanDistance hg y).comp_affineMap line
    have hderiv : HasDerivAt φ (inner ℝ v (z - x)) 0 := by
      have heq : φ = fun t : ℝ ↦ bregmanDistance g (x + t • (z - x)) y := by
        funext t
        change bregmanDistance g (AffineMap.lineMap x z t) y = _
        rw [AffineMap.lineMap_apply_module', add_comm (t • (z - x)) x]
      rw [heq]
      exact hasDerivAt_distance_line (y := y) hd (z - x)
    have hslope := hconv.le_slope_of_hasDerivAt
      (show (0 : ℝ) ∈ line ⁻¹' C by simpa [line] using hx)
      (show (1 : ℝ) ∈ line ⁻¹' C by simpa [line] using hz) zero_lt_one hderiv
    rw [slope_def_field] at hslope
    simp [φ, line] at hslope
    have h := hn z hz
    linarith

/-- In the zone, the first partial subdifferential is the singleton gradient difference. -/
theorem bregmanPartialSubdifferential_eq_singleton {n : ℕ}
    {C C0 : Set (Space n)} {g : (Space n) → WithTop ℝ}
    (hg : IsBregmanFunction C C0 g) {x y : (Space n)} (hx : x ∈ C0) (hy : y ∈ C0) :
    bregmanPartialSubdifferential hg y hy x =
      {gradient (fun z ↦ (g z).untopD 0) x - gradient (fun z ↦ (g z).untopD 0) y} := by
  have hopen : IsOpen C0 := hg.zone_eq_interior.symm ▸ isOpen_interior
  have hxC : x ∈ C := interior_subset (hg.zone_eq_interior ▸ hx)
  have hdWithin := hg.continuouslyDifferentiable_on.differentiableOn (by norm_num) x hx
  have hd := hdWithin.differentiableAt (hopen.mem_nhds hx)
  ext u
  rw [mem_bregmanPartialSubdifferential_iff_sub_mem_normalCone hg hxC hy hd,
    Set.mem_normalCone_iff_forall, Set.mem_singleton_iff]
  let v := gradient (fun z ↦ (g z).untopD 0) x - gradient (fun z ↦ (g z).untopD 0) y
  change (x ∈ C ∧ ∀ z ∈ C, inner ℝ (z - x) (u - v) ≤ 0) ↔ u = v
  constructor
  · rintro ⟨_, hn⟩
    let d := u - v
    have hcont : Continuous (fun t : ℝ ↦ x + t • d) := by fun_prop
    have hpre : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ C0 :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hopen.mem_nhds hx)
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • d ∈ C0 :=
      hpre.filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, htC⟩ := (hpos.and hnear).exists
    have h := hn (x + t • d) (interior_subset (hg.zone_eq_interior ▸ htC))
    change inner ℝ (x + t • d - x) d ≤ 0 at h
    rw [show x + t • d - x = t • d by module, real_inner_smul_left] at h
    have hnonpos : inner ℝ d d ≤ 0 := by
      by_contra! hpos'
      exact (not_lt_of_ge h) (mul_pos ht hpos')
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
      (le_antisymm hnonpos real_inner_self_nonneg))
  · rintro rfl
    exact ⟨hxC, by simp⟩
