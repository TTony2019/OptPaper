import Mathlib
import Foundation.Differentiation.ODE

/-! Item `ext_thm_1`: Cauchy–Lipschitz maximal existence, uniqueness and
  continuation under compact containment. The Foundation local-existence
  interface is also recalled for existing callers. -/

recall exists_local_solution_of_locally_lipschitz

open Set Filter Metric
open scoped Topology NNReal

namespace AttouchCauchyLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous ODE solution on a time domain, with values in the phase domain. -/
def Solves (D : Set E) (f : E → E) (J : Set ℝ) (u : ℝ → E) : Prop :=
  ∀ t ∈ J, u t ∈ D ∧ HasDerivAt u (f (u t)) t

private theorem agree {D : Set E} {f : E → E} (hD : IsOpen D)
    (hf : LocallyLipschitzOn D f) {J L : Set ℝ}
    (hJ : IsOpen J) (hL : IsOpen L) (hcJ : IsPreconnected J) (hcL : IsPreconnected L)
    {u v : ℝ → E} (hu : Solves D f J u) (hv : Solves D f L v)
    {a : ℝ} (ha : a ∈ J ∩ L) (he : u a = v a) : EqOn u v (J ∩ L) := by
  let A : Set ℝ := {t ∈ J ∩ L | u t = v t}
  let B : Set ℝ := {t ∈ J ∩ L | u t ≠ v t}
  have hn {t : ℝ} (ht : t ∈ J ∩ L) : ∀ᶠ y in 𝓝 t, y ∈ J ∩ L :=
    (hJ.inter hL).mem_nhds ht
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => by
    have htu := hu t ht.1.1
    have htv := hv t ht.1.2
    obtain ⟨K, S, hS, hLip⟩ := hf htu.1
    have hS' : S ∈ 𝓝 (u t) := by
      rwa [nhdsWithin_eq_nhds.mpr (hD.mem_nhds htu.1)] at hS
    have huS := htu.2.continuousAt.eventually_mem hS'
    have hvS := htv.2.continuousAt.eventually_mem (ht.2 ▸ hS')
    have hEq : u =ᶠ[𝓝 t] v :=
      ODE_solution_unique_of_eventually
        (v := fun _ => f) (s := fun _ => S) (K := K) (Eventually.of_forall fun _ => hLip)
        (((hn ht.1).mono fun y hy => (hu y hy.1).2).and huS)
        (((hn ht.1).mono fun y hy => (hv y hy.2).2).and hvS) ht.2
    exact (hn ht.1).and hEq
  have hB : IsOpen B := isOpen_iff_mem_nhds.mpr fun t ht => by
    have hne : ∀ᶠ y in 𝓝 t, u y ≠ v y :=
      ((hu t ht.1.1).2.continuousAt.prodMk (hv t ht.1.2).2.continuousAt)
        (isClosed_diagonal.isOpen_compl.mem_nhds ht.2)
    exact (hn ht.1).and hne
  have hAB : Disjoint A B := disjoint_left.mpr fun _ ht hs => hs.2 ht.2
  have hcover : J ∩ L ⊆ A ∪ B := fun t ht => by
    by_cases h : u t = v t
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr ⟨ht, h⟩
  rcases (hcJ.ordConnected.inter hcL.ordConnected).isPreconnected.subset_or_subset
      hA hB hAB hcover with h | h
  · intro t ht
    exact (h ht).2
  · exact False.elim ((h ha).2 he)

private theorem localFlow [CompleteSpace E] {D : Set E} {f : E → E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) {z : E} (hz : z ∈ D) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ y ∈ ball z r, ∀ a : ℝ,
      ∃ u : ℝ → E, u a = y ∧ Solves D f (Ioo (a - ε) (a + ε)) u := by
  obtain ⟨K, S, hS, hLip⟩ := hf hz
  rw [nhdsWithin_eq_nhds.mpr (hD.mem_nhds hz)] at hS
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hS (hD.mem_nhds hz))
  let A : ℝ≥0 := ⟨R / 2, by positivity⟩
  let r : ℝ≥0 := ⟨R / 4, by positivity⟩
  let M : ℝ≥0 := ⟨K * R + ‖f z‖ + 1, by positivity⟩
  have hM : 0 < (M : ℝ) := by
    change 0 < (K : ℝ) * R + ‖f z‖ + 1
    exact add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  let ε := (R / 4) / (M : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : closedBall z A ⊆ ball z R := fun y hy => by
    have hy' := mem_closedBall.mp hy
    change dist y z ≤ R / 2 at hy'
    exact mem_ball.mpr (hy'.trans_lt (half_lt_self hR))
  have hBound : ∀ y ∈ closedBall z A, ‖f y‖ ≤ M := by
    intro y hy
    have hy' := mem_closedBall.mp hy
    change dist y z ≤ R / 2 at hy'
    calc
      ‖f y‖ ≤ ‖f y - f z‖ + ‖f z‖ := norm_le_norm_sub_add _ _
      _ ≤ K * ‖y - z‖ + ‖f z‖ := by
        gcongr
        exact hLip.norm_sub_le (hball (hsmall hy)).1 (hball (mem_ball_self hR)).1
      _ ≤ M := by
        rw [dist_eq_norm] at hy'
        change _ ≤ (K : ℝ) * R + ‖f z‖ + 1
        have hk := mul_le_mul_of_nonneg_left (hy'.trans (half_le_self hR.le))
          (show 0 ≤ (K : ℝ) from K.coe_nonneg)
        linarith
  refine ⟨r, by change 0 < R / 4; positivity, ε, hε, fun y hy a => ?_⟩
  let t₀ : Icc (a - ε) (a + ε) := ⟨a, by constructor <;> dsimp <;> linarith⟩
  have hPL : IsPicardLindelof (fun _ : ℝ => f) t₀ z A r M K := by
    apply IsPicardLindelof.of_time_independent hBound
      (hLip.mono fun w hw => (hball (hsmall hw)).1)
    change (M : ℝ) * max (a + ε - a) (a - (a - ε)) ≤ R / 2 - R / 4
    rw [show a + ε - a = ε by ring, show a - (a - ε) = ε by ring, max_self]
    dsimp [ε]
    calc
      (M : ℝ) * (R / 4 / (M : ℝ)) = R / 4 := by field_simp
      _ ≤ R / 2 - R / 4 := by ring_nf; exact le_rfl
  obtain ⟨u, hu⟩ := ODE.FunSpace.exists_isFixedPt_next hPL
    (ball_subset_closedBall hy)
  refine ⟨u.compProj, ?_, fun t ht => ⟨(hball (hsmall (u.compProj_mem_closedBall
    hPL.mul_max_le))).2, ?_⟩⟩
  · change u.compProj (t₀ : ℝ) = y
    rw [ODE.FunSpace.compProj_val, ← hu, ODE.FunSpace.next_apply₀]
  · have ht' := Ioo_subset_Icc_self ht
    apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds ht.1 ht.2)
    apply (ODE.hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      u.continuous_compProj.continuousOn
      (fun _ _ => u.compProj_mem_closedBall hPL.mul_max_le) y ht').congr_of_mem _ ht'
    intro s hs
    nth_rw 1 [← hu]
    rw [ODE.FunSpace.compProj_of_mem hs, ODE.FunSpace.next_apply]

/-- The greatest open solution interval contains any finite time approached
along a sequence of states in a compact subset of the phase domain. -/
theorem exists_maximal_solution [CompleteSpace E] {D : Set E} {f : E → E}
    (hD : IsOpen D) (hf : LocallyLipschitzOn D f) (a : ℝ) {z : E} (hz : z ∈ D) :
    ∃ J : Set ℝ, ∃ u : ℝ → E, IsOpen J ∧ IsPreconnected J ∧ a ∈ J ∧ u a = z ∧
      Solves D f J u ∧
      (∀ L : Set ℝ, ∀ v : ℝ → E, IsOpen L → IsPreconnected L → a ∈ L →
        v a = z → Solves D f L v → L ⊆ J ∧ EqOn u v L) ∧
      ∀ (K : Set E) (_ : IsCompact K) (_ : K ⊆ D) (b : ℝ),
        b ∈ closure {t ∈ J | u t ∈ K} → b ∈ J := by
  classical
  let I := {p : Set ℝ × (ℝ → E) // IsOpen p.1 ∧ IsPreconnected p.1 ∧
    a ∈ p.1 ∧ p.2 a = z ∧ Solves D f p.1 p.2}
  let J : Set ℝ := ⋃ i : I, i.val.1
  have same (i j : I) : EqOn i.val.2 j.val.2 (i.val.1 ∩ j.val.1) :=
    agree hD hf i.property.1 j.property.1 i.property.2.1 j.property.2.1
      i.property.2.2.2.2 j.property.2.2.2.2 ⟨i.property.2.2.1, j.property.2.2.1⟩
      (i.property.2.2.2.1.trans j.property.2.2.2.1.symm)
  let u (t : ℝ) : E := if h : ∃ i : I, t ∈ i.val.1 then h.choose.val.2 t else z
  have agreesWith (i : I) : EqOn u i.val.2 i.val.1 := by
    intro t ht
    let h : ∃ j : I, t ∈ j.val.1 := ⟨i, ht⟩
    exact (dif_pos h).trans (same h.choose i ⟨h.choose_spec, ht⟩)
  obtain ⟨r, hr, ε, hε, localSol⟩ := localFlow hD hf hz
  obtain ⟨v, hva, hv⟩ := localSol z (mem_ball_self hr) a
  have ha₀ : a ∈ Ioo (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  let i₀ : I := ⟨(Ioo (a - ε) (a + ε), v), isOpen_Ioo, isPreconnected_Ioo, ha₀, hva, hv⟩
  have hJ : IsOpen J := isOpen_iUnion fun i => i.property.1
  have hcJ : IsPreconnected J := isPreconnected_iUnion
    ⟨a, mem_iInter.mpr fun i => i.property.2.2.1⟩ (fun i => i.property.2.1)
  have ha : a ∈ J := mem_iUnion.mpr ⟨i₀, ha₀⟩
  have hua : u a = z := (agreesWith i₀ ha₀).trans hva
  have hu : Solves D f J u := by
    intro t ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    have hei := agreesWith i hi
    have hder := i.property.2.2.2.2 t hi
    have he : u =ᶠ[𝓝 t] i.val.2 :=
      Filter.Eventually.mono (i.property.1.mem_nhds hi) fun _ hs => agreesWith i hs
    rw [hei]
    exact ⟨hder.1, hder.2.congr_of_eventuallyEq he⟩
  have greatest : ∀ L : Set ℝ, ∀ v : ℝ → E, IsOpen L → IsPreconnected L → a ∈ L →
      v a = z → Solves D f L v → L ⊆ J ∧ EqOn u v L := by
    intro L v hL hcL haL hva hv
    let i : I := ⟨(L, v), hL, hcL, haL, hva, hv⟩
    exact ⟨fun t ht => mem_iUnion.mpr ⟨i, ht⟩, agreesWith i⟩
  refine ⟨J, u, hJ, hcJ, ha, hua, hu, greatest, ?_⟩
  intro K hK hKD b hb
  let S : Set ℝ := {t ∈ J | u t ∈ K}
  haveI : NeBot (𝓝[S] b) := mem_closure_iff_nhdsWithin_neBot.mp hb
  have hS : ∀ᶠ t in 𝓝[S] b, t ∈ S := self_mem_nhdsWithin
  obtain ⟨y, hy, hcluster⟩ := hK.exists_mapClusterPt_of_frequently
    ((hS.mono fun t ht => ht.2).frequently : ∃ᶠ t in 𝓝[S] b, u t ∈ K)
  obtain ⟨r', hr', ε', hε', restart⟩ := localFlow hD hf (hKD hy)
  have hclose : ∀ᶠ t in 𝓝[S] b, t ∈ ball b ε' :=
    nhdsWithin_le_nhds (ball_mem_nhds b hε')
  have hnear : ∃ᶠ t in 𝓝[S] b, u t ∈ ball y r' :=
    hcluster.frequently (ball_mem_nhds y hr')
  obtain ⟨t, htu, htS, htb⟩ := Filter.Frequently.exists
    (Filter.Frequently.and_eventually hnear (hS.and hclose))
  obtain ⟨w, hwt, hw⟩ := restart (u t) htu t
  let L := Ioo (t - ε') (t + ε')
  have htL : t ∈ L := ⟨by linarith, by linarith⟩
  have hbL : b ∈ L := by
    have hdist := mem_ball.mp htb
    rw [dist_comm, Real.dist_eq, abs_lt] at hdist
    exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
  have he := agree hD hf hJ isOpen_Ioo hcJ isPreconnected_Ioo hu hw
    ⟨htS.1, htL⟩ hwt.symm
  let q (s : ℝ) := if s ∈ J then u s else w s
  have hqJ : EqOn q u J := fun _ hs => if_pos hs
  have hqL : EqOn q w L := fun s hs => by
    by_cases h : s ∈ J
    · exact (if_pos h).trans (he ⟨h, hs⟩)
    · exact if_neg h
  have hq : Solves D f (J ∪ L) q := by
    intro s hs
    rcases hs with hs | hs
    · rw [hqJ hs]
      exact ⟨(hu s hs).1, (hu s hs).2.congr_of_eventuallyEq
        (Filter.Eventually.mono (hJ.mem_nhds hs) fun _ h => hqJ h)⟩
    · rw [hqL hs]
      exact ⟨(hw s hs).1, (hw s hs).2.congr_of_eventuallyEq
        (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun _ h => hqL h)⟩
  exact (greatest (J ∪ L) q (hJ.union isOpen_Ioo)
    (IsPreconnected.union t htS.1 htL hcJ isPreconnected_Ioo)
    (Or.inl ha) ((hqJ ha).trans hua) hq).1 (Or.inr hbL)

end AttouchCauchyLipschitz
