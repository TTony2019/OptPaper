import Mathlib
import TheoremLib.Guler_Convergence_proximal_point_convex_minimization_1991.items.ext_def_1
import Foundation.SetValued.Monotone
import Foundation.SetValued.Minty
import Foundation.Convex.Subdifferential

/- EXTERNAL DEPENDENCY: Closed convexity of the subdifferential range
   Source: H. Brézis, Opérateurs Maximaux Monotones, Theorem 2.2.2.
-/
namespace Guler1991

/-- The subdifferential defined in `ext_def_1` is monotone. -/
theorem subdifferential_isMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (hproper : ERealFunction.IsProper f)
    (hconvex : ConvexFunction ℝ f) :
    SetValuedOperator.IsMonotone (subdifferential f hproper hconvex) := by
  intro x y u hu v hv
  change (∀ z, f z ≥ f x + (inner ℝ u (z - x) : ℝ)) at hu
  change (∀ z, f z ≥ f y + (inner ℝ v (z - y) : ℝ)) at hv
  rcases hproper.2 with ⟨z, hz⟩
  have hzlt : f z < ⊤ := (ERealFunction.mem_dom_iff f z).mp hz
  have hfx_top : f x ≠ ⊤ := by
    intro hfx
    have h := hu z
    rw [hfx, EReal.top_add_of_ne_bot (by simp)] at h
    exact (not_le_of_gt hzlt) h
  have hfy_top : f y ≠ ⊤ := by
    intro hfy
    have h := hv z
    rw [hfy, EReal.top_add_of_ne_bot (by simp)] at h
    exact (not_le_of_gt hzlt) h
  have hu_real : (f x).toReal + inner ℝ u (y - x) ≤ (f y).toReal := by
    have h := EReal.toReal_le_toReal (hu y)
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 x, EReal.coe_ne_bot _⟩) hfy_top
    simpa [EReal.toReal_add hfx_top (hproper.1 x) (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _)] using h
  have hv_real : (f y).toReal + inner ℝ v (x - y) ≤ (f x).toReal := by
    have h := EReal.toReal_le_toReal (hv x)
      (EReal.add_ne_bot_iff.mpr ⟨hproper.1 y, EReal.coe_ne_bot _⟩) hfx_top
    simpa [EReal.toReal_add hfy_top (hproper.1 y) (EReal.coe_ne_top _)
      (EReal.coe_ne_bot _)] using h
  rw [inner_sub_left]
  have hneg : inner ℝ u (y - x) = -inner ℝ u (x - y) := by
    rw [← neg_sub, inner_neg_right]
  rw [hneg] at hu_real
  linarith

/-- The proper lift belongs to Γ₀ and represents the same subdifferential. -/
private theorem subdifferential_gammaZero_bridge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f : H → EReal) (A : SetValuedOperator H H)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f) (hA : A = subdifferential f hproper hconvex) :
    ERealFunction.properIoi f hproper ∈ ERealFunction.gammaZero H ∧
      ERealFunction.subdifferential (ERealFunction.properIoi f hproper) = A := by
  constructor
  · apply ERealFunction.properIoi_mem_gammaZero_of_mem_gamma hproper
    refine (ERealFunction.mem_gamma_iff f).2 ⟨?_, hclosed⟩
    intro x y a ha ha'
    have h := hconvex x y a (1 - a) ha (sub_nonneg.mpr ha') (by ring)
    rwa [EReal.coe_sub, EReal.coe_one] at h
  · rw [hA]
    funext x
    ext u
    change (∀ z, (inner ℝ (z - x) u : EReal) + f x ≤ f z) ↔
      (∀ z, f x + (inner ℝ u (z - x) : EReal) ≤ f z)
    exact forall_congr' fun z => by rw [real_inner_comm u (z - x), add_comm]

/-- The resolvent of a positively scaled inverse gives a point in the original graph. -/
private theorem inverse_resolvent_exists {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : SetValuedOperator H H}
    (hA : SetValuedOperator.IsMaximalMonotone A) (y : H) {t : ℝ} (ht : 0 < t) :
    ∃ x w : H, w ∈ A x ∧ y = w + t • x := by
  let T : SetValuedOperator H H := fun w => (fun x : H => t • x) '' A.inverse w
  have hT : SetValuedOperator.IsMaximalMonotone T := by
    constructor
    · intro w v r hr s hs
      rcases hr with ⟨x, hx, rfl⟩
      rcases hs with ⟨z, hz, rfl⟩
      change w ∈ A x at hx
      change v ∈ A z at hz
      rw [← smul_sub, real_inner_smul_left, real_inner_comm (w - v) (x - z)]
      exact mul_nonneg ht.le (hA.1 w hx v hz)
    · intro S hS hTS
      let B : SetValuedOperator H H := fun x => {w | t • x ∈ S w}
      have hB : SetValuedOperator.IsMonotone B := by
        intro x z w hw v hv
        have h := hS (t • x) hw (t • z) hv
        rw [← smul_sub, real_inner_smul_left, real_inner_comm (w - v) (x - z)] at h
        exact nonneg_of_mul_nonneg_right h ht
      have hAB : A.graph ⊆ B.graph := by
        rintro ⟨x, w⟩ hw
        exact hTS (a := (w, t • x)) ⟨x, hw, rfl⟩
      rintro ⟨w, r⟩ hr
      let x : H := t⁻¹ • r
      have hxr : t • x = r := by
        simp [x, smul_smul, ht.ne']
      have hBmem : (x, w) ∈ B.graph := by
        change t • x ∈ S w
        rwa [hxr]
      exact ⟨x, hA.2 B hB hAB hBmem, hxr⟩
  obtain ⟨w, r, hr, hy⟩ := minty_surjective_of_maximal_monotone hT y
  obtain ⟨x, hx, rfl⟩ := hr
  exact ⟨x, w, hx, hy⟩

/-- A convex combination of two range points can be approximated by range points. -/
private theorem range_segment_approximation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A : SetValuedOperator H H}
    (hmono : SetValuedOperator.IsMonotone A)
    (hres : ∀ (y : H) (t : ℝ), 0 < t → ∃ x w : H, w ∈ A x ∧ y = w + t • x)
    {p q u v : H} (hu : u ∈ A p) (hv : v ∈ A q) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ A.range, ‖a • u + b • v - w‖ < ε := by
  let y : H := a • u + b • v
  let C : ℝ := a * ‖p‖ * ‖u - y‖ + b * ‖q‖ * ‖v - y‖
  let D : ℝ := a * ‖p‖ + b * ‖q‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 1 + 2 * C + D ^ 2 := by positivity
  let t : ℝ := min 1 (ε ^ 2 / (1 + 2 * C + D ^ 2))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (pow_pos hε _) hden)
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨x, w, hw, hy⟩ := hres y t ht
  refine ⟨w, (SetValuedOperator.mem_range_iff A w).2 ⟨x, hw⟩, ?_⟩
  change ‖y - w‖ < ε
  have hdx : t • x = y - w := by rw [hy]; abel
  have hbound (r s : H) : inner ℝ (r - w) s ≤ (‖r - y‖ + ‖y - w‖) * ‖s‖ := by
    calc
      inner ℝ (r - w) s ≤ ‖r - w‖ * ‖s‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (‖r - y‖ + ‖y - w‖) * ‖s‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simpa only [sub_add_sub_cancel] using norm_add_le (r - y) (y - w)
  have hp := mul_nonneg ht.le (hmono u hu w hw)
  have hq := mul_nonneg ht.le (hmono v hv w hw)
  rw [← real_inner_smul_right, smul_sub, hdx, inner_sub_right] at hp hq
  have hsum : a • (u - w) + b • (v - w) = y - w := by
    simp only [y, smul_sub]
    rw [sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hsq : ‖y - w‖ ^ 2 ≤ t * (C + D * ‖y - w‖) := by
    calc
      ‖y - w‖ ^ 2 = inner ℝ (a • (u - w) + b • (v - w)) (y - w) := by
        rw [hsum, real_inner_self_eq_norm_sq]
      _ = a * inner ℝ (u - w) (y - w) + b * inner ℝ (v - w) (y - w) := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      _ ≤ a * inner ℝ (u - w) (t • p) + b * inner ℝ (v - w) (t • q) :=
        add_le_add (mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) ha)
          (mul_le_mul_of_nonneg_left (sub_nonneg.mp hq) hb)
      _ ≤ t * (C + D * ‖y - w‖) := by
        rw [real_inner_smul_right, real_inner_smul_right]
        calc
          _ = t * (a * inner ℝ (u - w) p + b * inner ℝ (v - w) q) := by ring
          _ ≤ t * (C + D * ‖y - w‖) := by
            apply mul_le_mul_of_nonneg_left _ ht.le
            calc
              _ ≤ a * ((‖u - y‖ + ‖y - w‖) * ‖p‖) +
                  b * ((‖v - y‖ + ‖y - w‖) * ‖q‖) :=
                add_le_add (mul_le_mul_of_nonneg_left (hbound u p) ha)
                  (mul_le_mul_of_nonneg_left (hbound v q) hb)
              _ = _ := by dsimp [C, D]; ring
  have hyoung : ‖y - w‖ ^ 2 ≤ t * (2 * C + D ^ 2) := by
    have htD := mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg D)
    nlinarith only [hsq, sq_nonneg (‖y - w‖ - t * D),
      mul_nonneg ht.le htD]
  have hsmall : t * (2 * C + D ^ 2) < ε ^ 2 := by
    have h := (le_div_iff₀ hden).mp (min_le_right (1 : ℝ) (ε ^ 2 / (1 + 2 * C + D ^ 2)))
    have heq : t * (1 + 2 * C + D ^ 2) = t + t * (2 * C + D ^ 2) := by ring
    change t * (1 + 2 * C + D ^ 2) ≤ ε ^ 2 at h
    rw [heq] at h
    linarith
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) (hyoung.trans_lt hsmall)

theorem subdifferential_range_closure_closed_convex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H → EReal) (A : SetValuedOperator H H)
    (hproper : ERealFunction.IsProper f) (hclosed : LowerSemicontinuous f)
    (hconvex : ConvexFunction ℝ f)
    (hA : A = subdifferential f hproper hconvex) : IsClosed (closure (A.range)) ∧ Convex ℝ (closure (A.range)) := by
  subst A
  constructor
  · exact isClosed_closure
  · by_cases hH : Subsingleton H
    · have hzero : (0 : H) ∈ (subdifferential f hproper hconvex).range := by
        rw [SetValuedOperator.mem_range_iff]
        refine ⟨0, ?_⟩
        change ∀ z, f z ≥ f 0 + (inner ℝ (0 : H) (z - 0) : ℝ)
        intro z
        have hz : z = 0 := Subsingleton.elim _ _
        subst z
        simp
      have hclosure : closure (subdifferential f hproper hconvex).range = Set.univ := by
        ext y
        constructor
        · intro _
          simp
        · intro _
          have hy : y = 0 := Subsingleton.elim _ _
          rw [hy]
          exact subset_closure hzero
      rw [hclosure]
      exact convex_univ
    · letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
      let A := subdifferential f hproper hconvex
      obtain ⟨hγ, hsub⟩ := subdifferential_gammaZero_bridge f A hproper hclosed hconvex rfl
      have hmax : SetValuedOperator.IsMaximalMonotone A := by
        rw [← hsub]
        exact ERealFunction.subdifferential_isMaximalMonotone_of_mem_gammaZero hγ
      have hres : ∀ (y : H) (t : ℝ), 0 < t →
          ∃ x w : H, w ∈ A x ∧ y = w + t • x :=
        fun y _ ht => inverse_resolvent_exists hmax y ht
      change Convex ℝ (closure A.range)
      intro u hu v hv a b ha hb hab
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      have hhalf : 0 < ε / 2 := by positivity
      obtain ⟨u', hu', hdu⟩ := Metric.mem_closure_iff.mp hu (ε / 2) hhalf
      obtain ⟨v', hv', hdv⟩ := Metric.mem_closure_iff.mp hv (ε / 2) hhalf
      obtain ⟨p, hp⟩ := (SetValuedOperator.mem_range_iff A u').mp hu'
      obtain ⟨q, hq⟩ := (SetValuedOperator.mem_range_iff A v').mp hv'
      obtain ⟨w, hw, hdw⟩ := range_segment_approximation hmax.1 hres hp hq ha hb hab hhalf
      refine ⟨w, hw, ?_⟩
      have hdist : dist (a • u + b • v) (a • u' + b • v') ≤ ε / 2 := by
        simp only [dist_eq_norm] at hdu hdv ⊢
        rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
        calc
          _ ≤ ‖a • (u - u')‖ + ‖b • (v - v')‖ := norm_add_le _ _
          _ = a * ‖u - u'‖ + b * ‖v - v'‖ := by
            simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
          _ ≤ a * (ε / 2) + b * (ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hdu.le ha) (mul_le_mul_of_nonneg_left hdv.le hb)
          _ = ε / 2 := by rw [← add_mul, hab, one_mul]
      have hw' : dist (a • u' + b • v') w < ε / 2 := by simpa only [dist_eq_norm] using hdw
      have htri := dist_triangle (a • u + b • v) (a • u' + b • v') w
      linarith
end Guler1991
