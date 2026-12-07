import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.def_3
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.prop_2
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_prop_1
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_7

private theorem enlargement_norm_bound_of_thickening {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (ε ν MQ MQν : ℝ) (hε : 0 ≤ ε) (hν : 0 < ν)
    (Q Qν : Set (EuclideanSpace ℝ (Fin n)))
    (hthick : ∀ ⦃x w⦄, x ∈ Q → ‖w‖ = ν → x + w ∈ Qν)
    (hQbound : ∀ ⦃x u⦄, x ∈ Q → u ∈ T x → ‖u‖ ≤ MQ)
    (hQνbound : ∀ ⦃y v⦄, y ∈ Qν → v ∈ T y → ‖v‖ ≤ MQν)
    (hQνdom : ∀ ⦃y⦄, y ∈ Qν → ∃ v, v ∈ T y)
    (x u : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Q) (hxinQν : x ∈ Qν)
    (hu : u ∈ enlargement T ε hε x)
    (hexists : ∃ uhat ∈ T x, True) : ‖u‖ ≤ ε / ν + MQν + 2 * MQ := by
  rcases hexists with ⟨uhat, huhat, -⟩
  have hMQ : 0 ≤ MQ := (norm_nonneg _).trans (hQbound hx huhat)
  by_cases heq : u = uhat
  · rw [heq]
    have hMQν : 0 ≤ MQν := (norm_nonneg _).trans (hQνbound hxinQν huhat)
    have hdiv : 0 ≤ ε / ν := div_nonneg hε hν.le
    linarith [hQbound hx huhat]
  · let lam : ℝ := ‖u - uhat‖
    have hlam : 0 < lam := by
      dsimp [lam]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let w : EuclideanSpace ℝ (Fin n) := (ν / lam) • (u - uhat)
    have hw : ‖w‖ = ν := by
      dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hν hlam)]
      change (ν / lam) * lam = ν
      field_simp [ne_of_gt hlam]
    let y := x + w
    have hy : y ∈ Qν := hthick hx hw
    obtain ⟨v, hv⟩ := hQνdom hy
    have huv := hu.2 y v hv
    have hdecomp : u - uhat = (lam / ν) • w := by
      dsimp [w]
      rw [smul_smul]
      have : (lam / ν) * (ν / lam) = 1 := by field_simp [ne_of_gt hlam, ne_of_gt hν]
      rw [this, one_smul]
    have hxy : x - y = -w := by dsimp [y]; module
    have hinner : -ε ≤ - lam * ν + (‖uhat‖ + ‖v‖) * ν := by
      have hrewrite : inner ℝ (u - v) (x - y) =
          - lam * ν + inner ℝ (uhat - v) (x - y) := by
        rw [show u - v = (u - uhat) + (uhat - v) by module, hdecomp,
          hxy, inner_add_left, real_inner_smul_left, inner_neg_right,
          real_inner_self_eq_norm_sq]
        rw [hw]
        field_simp [ne_of_gt hν]
      rw [hrewrite] at huv
      have hcs : inner ℝ (uhat - v) (x - y) ≤ (‖uhat‖ + ‖v‖) * ν := by
        calc
          inner ℝ (uhat - v) (x - y) ≤ ‖uhat - v‖ * ‖x - y‖ := real_inner_le_norm _ _
          _ ≤ (‖uhat‖ + ‖v‖) * ν := by
            rw [hxy, norm_neg, hw]
            gcongr
            exact norm_sub_le _ _
      linarith
    have hlambound : lam ≤ ε / ν + MQ + MQν := by
      have huhat := hQbound hx huhat
      have hvbound := hQνbound hy hv
      have hmul : lam * ν ≤ ε + (MQ + MQν) * ν := by nlinarith
      calc
        lam = (lam * ν) / ν := by field_simp [ne_of_gt hν]
        _ ≤ (ε + (MQ + MQν) * ν) / ν := (div_le_div_iff_of_pos_right hν).mpr hmul
        _ = ε / ν + MQ + MQν := by field_simp [ne_of_gt hν]; ring
    have htri : ‖u‖ ≤ lam + ‖uhat‖ := by
      dsimp [lam]
      calc
        ‖u‖ = ‖(u - uhat) + uhat‖ := by congr 1 <;> (module)
        _ ≤ ‖u - uhat‖ + ‖uhat‖ := norm_add_le _ _
    have huhat := hQbound hx huhat
    linarith

/-- Proposition 5, restricted to bounded sets with closure in the domain interior,
as in the paper's proof. -/
theorem enlargement_bounded_on_bounded_sets {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) (hdom : IsClosed T.dom)
    (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ Q : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Q →
      closure Q ⊆ interior T.dom → IsBoundedOn (enlargement T ε hε) Q := by
  intro Q hQ hQint
  by_cases hQempty : Q = ∅
  · subst Q
    refine ⟨0, by simp⟩
  have hcompact : IsCompact (closure Q) := hQ.isCompact_closure
  obtain ⟨ν, hν, hνsub⟩ :=
    hcompact.exists_cthickening_subset_open isOpen_interior hQint
  let Qν : Set (EuclideanSpace ℝ (Fin n)) := Metric.cthickening ν Q
  have hQνbound : Bornology.IsBounded Qν := by
    exact hQ.cthickening
  have hQνint : closure Qν ⊆ interior T.dom := by
    apply Metric.isClosed_cthickening.closure_subset.trans
    simpa [Qν, Metric.cthickening_closure] using hνsub
  have hdom_enlargement : (enlargement T ε hε).dom = T.dom :=
    (maximal_monotone_enlargement_properties T hT).2.1 hdom ε hε
  obtain ⟨MQ, hMQ⟩ := (maximal_monotone_locally_bounded_external T hT).2 Q hQ hQint
  obtain ⟨MQν, hMQν⟩ :=
    (maximal_monotone_locally_bounded_external T hT).2 Qν hQνbound hQνint
  refine ⟨ε / ν + MQν + 2 * MQ, ?_⟩
  intro x hx u hu
  have hxdom : x ∈ T.dom := by
    have hxenlargement : x ∈ (enlargement T ε hε).dom := ⟨u, hu⟩
    rwa [hdom_enlargement] at hxenlargement
  rcases hxdom with ⟨uhat, huhat⟩
  apply enlargement_norm_bound_of_thickening T ε ν MQ MQν hε hν Q Qν
  · intro z w hz hw
    apply Metric.mem_cthickening_of_dist_le (z + w) z ν Q hz
    simpa [dist_eq_norm_sub] using hw.le
  · exact fun ⦃x⦄ ⦃u⦄ hx hu => hMQ x hx u hu
  · exact fun ⦃y⦄ ⦃v⦄ hy hv => hMQν y hy v hv
  · intro y hy
    have : y ∈ T.dom := interior_subset (hQνint (subset_closure hy))
    exact this
  · exact hx
  · exact Metric.self_subset_cthickening Q hx
  · exact hu
  · exact ⟨uhat, huhat, trivial⟩
