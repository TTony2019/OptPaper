import TheoremLib.Attouch_A_CONTINUOUS_DYNAMICAL_NEWTON_LIKE_APPROACH_TO_SOLVING_MONOTONE_INCLUSIONS_2011.items.ext_thm_1

open MeasureTheory
open scoped Topology NNReal

/-! External result: non-autonomous Cauchy--Lipschitz theorem.

The forward Cauchy problem is normalized to initial time zero.
-/

private theorem openIntervals_disjoint_closedRight {a b c d : ℝ}
    (h : Disjoint (Set.Ioo a b) (Set.Ioo c d)) :
    Disjoint (Set.Ioc a b) (Set.Ioc c d) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hlow, hhigh⟩ := exists_between (max_lt hx.1 hy.1)
  exact Set.disjoint_left.mp h
    ⟨(le_max_left a c).trans_lt hlow, hhigh.trans_le hx.2⟩
    ⟨(le_max_right a c).trans_lt hlow, hhigh.trans_le hy.2⟩

private theorem trajectory_iff_absolutelyContinuousOnInterval
    {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) (x : ℝ → E) :
    AttouchSvaiter2011.AbsolutelyContinuousTrajectory T x ↔
      AbsolutelyContinuousOnInterval x 0 T := by
  rw [absolutelyContinuousOnInterval_iff]
  constructor
  · intro hx ε hε
    obtain ⟨δ, hδ, hbound⟩ := hx.2 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, ?_⟩
    rintro ⟨n, I⟩ hI hlen
    let a : Fin n → ℝ := fun i => min (I i).1 (I i).2
    let b : Fin n → ℝ := fun i => max (I i).1 (I i).2
    have hend (i : Fin n) : a i ∈ Set.Icc 0 T ∧ b i ∈ Set.Icc 0 T ∧ a i ≤ b i := by
      have hi := hI.1 i (Finset.mem_range.mpr i.isLt)
      have hmin : a i ∈ Set.Icc 0 T := by
        simpa [a, Set.uIcc_of_le hT, min_def] using
          (show min (I i).1 (I i).2 ∈ Set.uIcc 0 T by
            rw [min_def]
            split <;> tauto)
      have hmax : b i ∈ Set.Icc 0 T := by
        simpa [b, Set.uIcc_of_le hT, max_def] using
          (show max (I i).1 (I i).2 ∈ Set.uIcc 0 T by
            rw [max_def]
            split <;> tauto)
      exact ⟨hmin, hmax, min_le_max⟩
    have hdis (i j : Fin n) (hij : i ≠ j) : Disjoint (Set.Ioo (a i) (b i))
        (Set.Ioo (a j) (b j)) := by
      have h := hI.2 (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt)
        (fun heq => hij (Fin.ext heq))
      exact Disjoint.mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self h
    have hlen' : (∑ i, |b i - a i|) ≤ δ := by
      rw [← Fin.sum_univ_eq_sum_range] at hlen
      have heq (i : Fin n) : |b i - a i| = dist (I i).1 (I i).2 := by
        rw [Real.dist_eq]
        dsimp [a, b]
        rcases le_total (I i).1 (I i).2 with h | h
        · rw [min_eq_left h, max_eq_right h, abs_sub_comm]
        · rw [min_eq_right h, max_eq_left h]
      simpa only [heq] using hlen.le
    have hout (i : Fin n) :
        dist (x (I i).1) (x (I i).2) = ‖x (b i) - x (a i)‖ := by
      rw [dist_eq_norm]
      dsimp [a, b]
      rcases le_total (I i).1 (I i).2 with h | h
      · rw [min_eq_left h, max_eq_right h, norm_sub_rev]
      · rw [min_eq_right h, max_eq_left h]
    rw [← Fin.sum_univ_eq_sum_range]
    have hestimate := hbound n a b hend hdis hlen'
    simp only [hout]
    exact hestimate.trans_lt (by linarith)
  · intro hx
    have hac : AbsolutelyContinuousOnInterval x 0 T :=
      (absolutelyContinuousOnInterval_iff x 0 T).2 hx
    refine ⟨by simpa only [Set.uIcc_of_le hT] using hac.continuousOn, ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hx ε hε
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    intro n a b hend hdis hlen
    let I (i : ℕ) : ℝ × ℝ := if hi : i < n then (a ⟨i, hi⟩, b ⟨i, hi⟩) else (0, 0)
    have hI : (n, I) ∈ AbsolutelyContinuousOnInterval.disjWithin 0 T := by
      constructor
      · intro i hi
        have hil := Finset.mem_range.mp hi
        simpa [I, hil, Set.uIcc_of_le hT] using
          And.intro (hend ⟨i, hil⟩).1 (hend ⟨i, hil⟩).2.1
      · intro i hi j hj hij
        have hil := Finset.mem_range.mp hi
        have hjl := Finset.mem_range.mp hj
        change Disjoint (Set.uIoc (I i).1 (I i).2) (Set.uIoc (I j).1 (I j).2)
        simpa [I, hil, hjl, Set.uIoc_of_le (hend ⟨i, hil⟩).2.2,
          Set.uIoc_of_le (hend ⟨j, hjl⟩).2.2] using
          openIntervals_disjoint_closedRight (hdis ⟨i, hil⟩ ⟨j, hjl⟩
            (fun heq => hij (congrArg Fin.val heq)))
    have hlength : (∑ i ∈ Finset.range n, dist (I i).1 (I i).2) < δ := by
      rw [← Fin.sum_univ_eq_sum_range]
      simpa [I, Real.dist_eq, abs_sub_comm] using hlen.trans_lt (half_lt_self hδ)
    have hresult := hbound (n, I) hI hlength
    change (∑ i ∈ Finset.range n, dist (x (I i).1) (x (I i).2)) < ε at hresult
    rw [← Fin.sum_univ_eq_sum_range] at hresult
    simpa [I, dist_eq_norm, norm_sub_rev] using hresult.le

private theorem nonautonomous_cauchy_lipschitz_on_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : ℝ → E → E) (x0 : E)
    (hcaratheodory_measurable : ∀ u, Measurable (fun t => F t u))
    (hcaratheodory_continuous : ∀ T > 0, ∀ t, 0 ≤ t → t ≤ T → Continuous (F t))
    (hbounded : ∀ T > 0, IntegrableOn (fun t => F t x0) (Set.Icc 0 T))
    (hlipschitz : ∃ L : ℝ → ℝ, (∀ t, 0 ≤ L t) ∧
      ∀ T > 0, IntegrableOn L (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖F t u - F t v‖ ≤ L t * ‖u - v‖) :
    ∀ T > 0, ∃ x : ℝ → E,
      (AbsolutelyContinuousOnInterval x 0 T ∧ x 0 = x0 ∧
        (∀ t ∈ Set.Icc 0 T, x t = x0 + ∫ s in Set.Icc 0 t, F s (x s))) ∧
      ∀ w : ℝ → E,
        (AbsolutelyContinuousOnInterval w 0 T ∧ w 0 = x0 ∧
          (∀ t ∈ Set.Icc 0 T, w t = x0 + ∫ s in Set.Icc 0 t, F s (w s))) →
          ∀ t ∈ Set.Icc 0 T, w t = x t := by
  intro T hT
  rcases hlipschitz with ⟨L, hL_nonneg, hL⟩
  have hFint (u : E) : IntegrableOn (fun t => F t u) (Set.Icc 0 T) := by
    have hbound := ((hbounded T hT).norm).add ((hL T hT).1.mul_const ‖u - x0‖)
    refine hbound.mono' (hcaratheodory_measurable u).aestronglyMeasurable ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht => calc
      ‖F t u‖ = ‖F t x0 + (F t u - F t x0)‖ := by
        congr 1
        abel
      _ ≤ ‖F t x0‖ + ‖F t u - F t x0‖ := norm_add_le _ _
      _ ≤ ‖F t x0‖ + L t * ‖u - x0‖ := add_le_add_right ((hL T hT).2 t ht u x0) _
  obtain ⟨x, ⟨hx, hx0, hxint⟩, huniq⟩ :=
    AttouchSvaiter2011.caratheodory_cauchy_lipschitz T F x0 (le_of_lt hT)
    hcaratheodory_measurable hFint (hcaratheodory_continuous T hT)
    L (hL T hT).1 (fun t ht => hL_nonneg t) (hL T hT).2
  have hregular (w : ℝ → E) := trajectory_iff_absolutelyContinuousOnInterval hT.le w
  refine ⟨x, ⟨(hregular x).mp hx, hx0, hxint⟩, ?_⟩
  intro w hw
  exact huniq w ⟨(hregular w).mpr hw.1, hw.2⟩

/-- Global forward Carathéodory solutions in a second-countable Banach space. -/
theorem nonautonomous_cauchy_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : ℝ → E → E) (x0 : E)
    (hmeasurable : ∀ u, Measurable (fun t => F t u))
    (hbounded : ∀ T > 0, IntegrableOn (fun t => F t x0) (Set.Icc 0 T))
    (hlipschitz : ∃ L : ℝ → ℝ, (∀ t, 0 ≤ L t) ∧
      ∀ T > 0, IntegrableOn L (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ u v, ‖F t u - F t v‖ ≤ L t * ‖u - v‖) :
    let IsSolution (x : ℝ → E) :=
      (∀ T > 0, AbsolutelyContinuousOnInterval x 0 T) ∧ x 0 = x0 ∧
        (∀ t ≥ 0, x t = x0 + ∫ s in Set.Icc 0 t, F s (x s))
    ∃ x, IsSolution x ∧ ∀ w, IsSolution w → Set.EqOn w x (Set.Ici 0) := by
  have hcontinuous (T : ℝ) (hT : 0 < T) (t : ℝ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
      Continuous (F t) := by
    obtain ⟨L, hL0, hL⟩ := hlipschitz
    let K : ℝ≥0 := ⟨L t, hL0 t⟩
    apply (show LipschitzWith K (F t) from LipschitzWith.of_dist_le_mul fun u v => by
      simpa only [dist_eq_norm] using (hL T hT).2 t ⟨ht0, htT⟩ u v).continuous
  have hfinite := nonautonomous_cauchy_lipschitz_on_interval F x0
    hmeasurable hcontinuous hbounded hlipschitz
  choose u hu huniq using hfinite
  have hcompat {S T : ℝ} (hS : 0 < S) (hST : S ≤ T) :
      Set.EqOn (u T (hS.trans_le hST)) (u S hS) (Set.Icc 0 S) := by
    have hT := hS.trans_le hST
    have hsubset : Set.Icc (0 : ℝ) S ⊆ Set.Icc 0 T :=
      fun _ hs => ⟨hs.1, hs.2.trans hST⟩
    apply huniq S hS
    refine ⟨(hu T hT).1.mono ?_, (hu T hT).2.1, fun t ht => (hu T hT).2.2 t (hsubset ht)⟩
    simpa only [Set.uIcc_of_le hS.le, Set.uIcc_of_le hT.le] using hsubset
  let x (t : ℝ) := u (max 1 t) (by positivity) t
  have hx_eq {T : ℝ} (hT : 0 < T) : Set.EqOn x (u T hT) (Set.Icc 0 T) := by
    intro t ht
    change u (max 1 t) _ t = u T hT t
    have ht' : t ∈ Set.Icc (0 : ℝ) (max 1 t) := ⟨ht.1, le_max_right _ _⟩
    rcases le_total T (max 1 t) with h | h
    · exact hcompat hT h ht
    · exact (hcompat (by positivity) h ht').symm
  refine ⟨x, ⟨?_, (hx_eq zero_lt_one ⟨le_rfl, zero_le_one⟩).trans (hu 1 zero_lt_one).2.1,
    ?_⟩, ?_⟩
  · intro T hT
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨η, hη, hestimate⟩ :=
      (absolutelyContinuousOnInterval_iff (u T hT) 0 T).mp (hu T hT).1 ε hε
    refine ⟨η, hη, fun (n, I) hI hlen => ?_⟩
    have hsum : (∑ i ∈ Finset.range n, dist (x (I i).1) (x (I i).2)) =
        ∑ i ∈ Finset.range n, dist (u T hT (I i).1) (u T hT (I i).2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hend := hI.1 i hi
      rw [Set.uIcc_of_le hT.le] at hend
      rw [hx_eq hT hend.1, hx_eq hT hend.2]
    exact hsum ▸ hestimate (n, I) hI hlen
  · intro t ht
    have hT : 0 < max 1 t := by positivity
    have htT : t ∈ Set.Icc (0 : ℝ) (max 1 t) := ⟨ht, le_max_right _ _⟩
    rw [hx_eq hT htT, (hu _ hT).2.2 t htT]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change F s (u _ hT s) = F s (x s)
    rw [hx_eq hT ⟨hs.1, hs.2.trans htT.2⟩]
  · intro w hw t ht
    have hT : 0 < max 1 t := by positivity
    have htT : t ∈ Set.Icc (0 : ℝ) (max 1 t) := ⟨ht, le_max_right _ _⟩
    exact (huniq _ hT w ⟨hw.1 _ hT, hw.2.1, fun s hs => hw.2.2 s hs.1⟩ t htT).trans
      (hx_eq hT htT).symm
