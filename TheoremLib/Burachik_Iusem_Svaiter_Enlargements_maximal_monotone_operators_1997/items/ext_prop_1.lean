import Mathlib
import TheoremLib.Burachik_Iusem_Svaiter_Enlargements_maximal_monotone_operators_1997.items.ext_def_2

private theorem local_bound_of_maximal_monotone {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) :
    ∀ x ∈ interior T.dom, ∃ η : ℝ, 0 < η ∧ ∃ M : ℝ,
      ∀ z ∈ Metric.ball x η, ∀ u ∈ T z, ‖u‖ ≤ M := by
  intro x hx
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨r, hr, hrdom⟩
  by_cases hn : n = 0
  · subst n
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro z hz u hu
    have hu0 : u = 0 := Subsingleton.elim _ _
    simp [hu0]
  let a : ℝ := r / 2
  have ha : 0 < a := by
    dsimp [a]
    linarith
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have he_norm : ∀ i, ‖e i‖ = 1 := by
    intro i
    simp [e]
  have hplus_ball : ∀ i, x + a • e i ∈ Metric.ball x r := by
    intro i
    rw [Metric.mem_ball, dist_eq_norm_sub]
    have hsub : x + a • e i - x = a • e i := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, he_norm]
    dsimp [a]
    linarith
  have hminus_ball : ∀ i, x - a • e i ∈ Metric.ball x r := by
    intro i
    rw [Metric.mem_ball, dist_eq_norm_sub]
    have hsub : x - a • e i - x = (-a) • e i := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith [ha]), he_norm]
    dsimp [a]
    linarith
  choose vplus hvplus using fun i : Fin n =>
    (SetValuedOperator.mem_dom_iff T (x + a • e i)).mp (hrdom (hplus_ball i))
  choose vminus hvminus using fun i : Fin n =>
    (SetValuedOperator.mem_dom_iff T (x - a • e i)).mp (hrdom (hminus_ball i))
  have hmono_plus : ∀ ⦃z u⦄, u ∈ T z → ∀ i,
      0 ≤ inner ℝ (u - vplus i) (z - (x + a • e i)) := by
    intro z u hu i
    exact hT.1 u hu (vplus i) (hvplus i)
  have hmono_minus : ∀ ⦃z u⦄, u ∈ T z → ∀ i,
      0 ≤ inner ℝ (u - vminus i) (z - (x - a • e i)) := by
    intro z u hu i
    exact hT.1 u hu (vminus i) (hvminus i)
  /- The signed frame is now available.  Applying `hT.1` against `hvplus i`
     and `hvminus i` gives the two coordinate inequalities; the remaining
     finite-sum estimate bounds `‖u‖` on a ball of radius smaller than `a`. -/
  classical
  let s : ℝ := √(Fintype.card (Fin n))
  have hs : 0 < s := by
    dsimp [s]
    rw [Fintype.card_fin]
    exact Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  let η : ℝ := a / (4 * s)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  let V : ℝ := ∑ j : Fin n, (‖vplus j‖ + ‖vminus j‖)
  have hV : 0 ≤ V := by
    dsimp [V]
    exact Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hVplus : ∀ i : Fin n, ‖vplus i‖ ≤ V := by
    intro i
    calc
      ‖vplus i‖ ≤ ‖vplus i‖ + ‖vminus i‖ := le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ V := by
        dsimp [V]
        exact Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ i)
  have hVminus : ∀ i : Fin n, ‖vminus i‖ ≤ V := by
    intro i
    calc
      ‖vminus i‖ ≤ ‖vplus i‖ + ‖vminus i‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ V := by
        dsimp [V]
        exact Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
          (Finset.mem_univ i)
  have he_basis : ∀ i : Fin n, e i = EuclideanSpace.basisFun (Fin n) ℝ i := by
    intro i
    simp [e]
  have hcoord_plus : ∀ i : Fin n, |vplus i i| ≤ V := by
    intro i
    rw [← EuclideanSpace.inner_basisFun_real]
    calc
      |inner ℝ (vplus i) (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤
          ‖vplus i‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖vplus i‖ := by simp
      _ ≤ V := hVplus i
  have hcoord_minus : ∀ i : Fin n, |vminus i i| ≤ V := by
    intro i
    rw [← EuclideanSpace.inner_basisFun_real]
    calc
      |inner ℝ (vminus i) (EuclideanSpace.basisFun (Fin n) ℝ i)| ≤
          ‖vminus i‖ * ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖vminus i‖ := by simp
      _ ≤ V := hVminus i
  refine ⟨η, hη, 2 * (s + 1) * V, ?_⟩
  intro z hz u hu
  have hδ : ‖z - x‖ ≤ η := le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
  have hplus : ∀ i : Fin n, a * u i ≤ ‖u‖ * η + (a + η) * V := by
    intro i
    have hm := hmono_plus hu i
    have hrew : z - (x + a • e i) = (z - x) - a • e i := by module
    rw [hrew, inner_sub_right, inner_smul_right, he_basis i,
      EuclideanSpace.inner_basisFun_real] at hm
    rw [PiLp.sub_apply] at hm
    have hinter : inner ℝ (u - vplus i) (z - x) ≤ (‖u‖ + V) * η := by
      calc
        inner ℝ (u - vplus i) (z - x) ≤ |inner ℝ (u - vplus i) (z - x)| := le_abs_self _
        _ ≤ ‖u - vplus i‖ * ‖z - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖u‖ + ‖vplus i‖) * η := by gcongr; exact norm_sub_le _ _
        _ ≤ (‖u‖ + V) * η := by gcongr; exact hVplus i
    have hvi : a * vplus i i ≤ a * V := by
      gcongr
      exact le_trans (le_abs_self _) (hcoord_plus i)
    calc
      a * u i ≤ inner ℝ (u - vplus i) (z - x) + a * vplus i i := by linarith
      _ ≤ (‖u‖ + V) * η + a * V := add_le_add hinter hvi
      _ = ‖u‖ * η + (a + η) * V := by ring
  have hminus : ∀ i : Fin n, -a * u i ≤ ‖u‖ * η + (a + η) * V := by
    intro i
    have hm := hmono_minus hu i
    have hrew : z - (x - a • e i) = (z - x) + a • e i := by module
    rw [hrew, inner_add_right, inner_smul_right, he_basis i,
      EuclideanSpace.inner_basisFun_real] at hm
    rw [PiLp.sub_apply] at hm
    have hinter : inner ℝ (u - vminus i) (z - x) ≤ (‖u‖ + V) * η := by
      calc
        inner ℝ (u - vminus i) (z - x) ≤ |inner ℝ (u - vminus i) (z - x)| := le_abs_self _
        _ ≤ ‖u - vminus i‖ * ‖z - x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖u‖ + ‖vminus i‖) * η := by gcongr; exact norm_sub_le _ _
        _ ≤ (‖u‖ + V) * η := by gcongr; exact hVminus i
    have hvi : -a * vminus i i ≤ a * V := by
      calc
        -a * vminus i i = a * (-vminus i i) := by ring
        _ ≤ a * |vminus i i| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha.le
        _ ≤ a * V := by gcongr; exact hcoord_minus i
    calc
      -a * u i ≤ inner ℝ (u - vminus i) (z - x) - a * vminus i i := by linarith
      _ ≤ (‖u‖ + V) * η + a * V := by
        rw [sub_eq_add_neg]
        exact add_le_add hinter (by simpa only [neg_mul] using hvi)
      _ = ‖u‖ * η + (a + η) * V := by ring
  have hcoord : ∀ i : Fin n, |u i| ≤ (η / a) * ‖u‖ + (1 + η / a) * V := by
    intro i
    apply abs_le.2
    constructor
    · have hneg : -u i ≤ (‖u‖ * η + (a + η) * V) / a := by
          apply (le_div_iff₀ ha).2
          nlinarith [hminus i]
      have heq : (‖u‖ * η + (a + η) * V) / a =
          (η / a) * ‖u‖ + (1 + η / a) * V := by
        field_simp [ha.ne']
      linarith
    · have hpos : u i ≤ (‖u‖ * η + (a + η) * V) / a := by
          apply (le_div_iff₀ ha).2
          nlinarith [hplus i]
      have heq : (‖u‖ * η + (a + η) * V) / a =
          (η / a) * ‖u‖ + (1 + η / a) * V := by
        field_simp [ha.ne']
      exact hpos.trans_eq heq
  have hscoef : s * (η / a) = 1 / 4 := by
    dsimp [η]
    field_simp [ha.ne', hs.ne']
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have hsup : (⨆ i : Fin n, |u i|) ≤ (η / a) * ‖u‖ + (1 + η / a) * V := ciSup_le hcoord
  have hnorm := OrthonormalBasis.norm_le_card_mul_iSup_norm_inner
    (EuclideanSpace.basisFun (Fin n) ℝ) u
  simp only [EuclideanSpace.basisFun_inner, Real.norm_eq_abs] at hnorm
  have hmain : ‖u‖ ≤ s * ((η / a) * ‖u‖ + (1 + η / a) * V) := by
    simpa only [s] using hnorm.trans (mul_le_mul_of_nonneg_left hsup hs.le)
  have hfinal : ‖u‖ ≤ 2 * (s + 1) * V := by
    have hnonneg : 0 ≤ ‖u‖ := norm_nonneg _
    have hsV : 0 ≤ s * V := mul_nonneg hs.le hV
    have heq : s * ((η / a) * ‖u‖ + (1 + η / a) * V) =
        (1 / 4) * ‖u‖ + (s + 1 / 4) * V := by
      calc
        s * ((η / a) * ‖u‖ + (1 + η / a) * V) =
            (s * (η / a)) * ‖u‖ + (s + s * (η / a)) * V := by ring
        _ = (1 / 4) * ‖u‖ + (s + 1 / 4) * V := by rw [hscoef]
    rw [heq] at hmain
    nlinarith
  exact hfinal

private theorem boundedOn_of_localBounded_compactlyContained {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hlocal : ∀ x ∈ interior T.dom, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x ∈ U ∧ ∃ M : ℝ, ∀ z ∈ U, ∀ u ∈ T z, ‖u‖ ≤ M) :
    ∀ Q : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Q →
      closure Q ⊆ interior T.dom → ∃ M : ℝ, ∀ z ∈ Q, ∀ u ∈ T z, ‖u‖ ≤ M := by
  classical
  intro Q hQ hclosure
  by_cases hQempty : Q = ∅
  · subst Q
    refine ⟨0, ?_⟩
    simp
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.mpr hQempty
  have hcompact : IsCompact (closure Q) := hQ.isCompact_closure
  choose U hUopen hpU M hM using fun p : closure Q =>
    hlocal (p : EuclideanSpace ℝ (Fin n)) (hclosure p.property)
  have hcover : closure Q ⊆ ⋃ p : closure Q, U p := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hpU ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover U hUopen hcover
  have hsne : s.Nonempty := by
    have hqcover := hs (subset_closure hq)
    rw [Set.mem_iUnion] at hqcover
    obtain ⟨p, hp⟩ := hqcover
    rw [Set.mem_iUnion] at hp
    obtain ⟨hps, -⟩ := hp
    exact ⟨p, hps⟩
  refine ⟨s.sup' hsne M, ?_⟩
  intro x hx u hu
  have hxcover := hs (subset_closure hx)
  rw [Set.mem_iUnion] at hxcover
  obtain ⟨p, hp⟩ := hxcover
  rw [Set.mem_iUnion] at hp
  obtain ⟨hps, hxp⟩ := hp
  exact (hM p x hxp u hu).trans (Finset.le_sup' M hps)

theorem maximal_monotone_locally_bounded_external {n : ℕ}
    (T : SetValuedOperator (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hT : SetValuedOperator.IsMaximalMonotone T) :
    (∀ x ∈ interior T.dom, ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
      ∃ M : ℝ, ∀ z ∈ U, ∀ u ∈ T z, ‖u‖ ≤ M) ∧
    ∀ Q : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded Q →
      closure Q ⊆ interior T.dom → ∃ M : ℝ, ∀ z ∈ Q, ∀ u ∈ T z, ‖u‖ ≤ M := by
  have hlocal : ∀ x ∈ interior T.dom, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x ∈ U ∧ ∃ M : ℝ, ∀ z ∈ U, ∀ u ∈ T z, ‖u‖ ≤ M := by
    intro x hx
    obtain ⟨η, hη, M, hM⟩ := local_bound_of_maximal_monotone T hT x hx
    refine ⟨Metric.ball x η, Metric.isOpen_ball, Metric.mem_ball_self hη, M, ?_⟩
    intro z hz u hu
    exact hM z hz u hu
  exact ⟨hlocal, boundedOn_of_localBounded_compactlyContained T hlocal⟩
