import TheoremLib.Attouch_Fadili_Ravine_and_Nesterov_Methods_2022.items.thm_5

/-- A finite interval of indices transfers weighted summability to a minimum bound. -/
private theorem minimum_gradient_rate_of_summable {H : Type*} [NormedAddCommGroup H]
    (grad : H → H) (y : ℕ → H)
    (hsum : Summable (fun k : ℕ => (k : ℝ) ^ 2 * ‖grad (y k)‖ ^ 2)) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ k : ℕ, K ≤ k → 1 ≤ k →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ ‖grad (y i)‖ ^ 2 ≤ C / ((k : ℝ) ^ 3) := by
  let a : ℕ → ℝ := fun n => ‖grad (y n)‖ ^ 2
  let b : ℕ → ℝ := fun n => (n : ℝ) ^ 2 * a n
  let S : ℝ := ∑' n : ℕ, b n
  have ha (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact sq_nonneg _
  have hb (n : ℕ) : 0 ≤ b n := by
    dsimp [b]
    exact mul_nonneg (sq_nonneg _) (ha n)
  have hblock_sum (t : Finset ℕ) : ∑ n ∈ t, b n ≤ S := hsum.sum_le_tsum t (fun n _ => hb n)
  have hS : 0 ≤ S := tsum_nonneg hb
  refine ⟨16 * (S + 1), 2, ?_, by norm_num, ?_⟩
  · nlinarith
  intro k hkK _
  have hk : 2 ≤ k := by
    exact_mod_cast hkK
  let B : Finset ℕ := Finset.Icc ((k + 1) / 2) k
  have hBne : B.Nonempty := by
    refine ⟨(k + 1) / 2, ?_⟩
    simp [B]
    omega
  obtain ⟨i, hiB, hmin⟩ := Finset.exists_min_image B a hBne
  have hi_bounds : (k + 1) / 2 ≤ i ∧ i ≤ k := by
    simpa [B] using hiB
  have hi_one : 1 ≤ i := by omega
  have hcard : k / 2 ≤ B.card := by
    dsimp [B]
    rw [Nat.card_Icc]
    omega
  have hfloor : k ≤ 4 * (k / 2) := by omega
  have hcardR : (k : ℝ) / 4 ≤ (B.card : ℝ) := by
    have hfloorR : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by
      exact_mod_cast hfloor
    have hcardR' : ((k / 2 : ℕ) : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast hcard
    nlinarith
  have hpoint (j : ℕ) (hj : j ∈ B) :
      ((k : ℝ) ^ 2 / 4) * a i ≤ b j := by
    have hj_bounds : (k + 1) / 2 ≤ j ∧ j ≤ k := by
      simpa [B] using hj
    rcases hj_bounds with ⟨hjlo, hjhi⟩
    have hk2j : k ≤ 2 * j := by omega
    have hk2jR : (k : ℝ) ≤ 2 * (j : ℝ) := by
      exact_mod_cast hk2j
    have hjhalf : (k : ℝ) / 2 ≤ (j : ℝ) := by linarith
    have hsq : (k : ℝ) ^ 2 / 4 ≤ (j : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((j : ℝ) - (k : ℝ) / 2)]
    have hmin' : a i ≤ a j := hmin j hj
    calc
      ((k : ℝ) ^ 2 / 4) * a i ≤ (j : ℝ) ^ 2 * a i :=
        mul_le_mul_of_nonneg_right hsq (ha i)
      _ ≤ (j : ℝ) ^ 2 * a j := mul_le_mul_of_nonneg_left hmin' (sq_nonneg _)
      _ = b j := rfl
  have hsum_block : ∑ j ∈ B, ((k : ℝ) ^ 2 / 4) * a i ≤ ∑ j ∈ B, b j :=
    Finset.sum_le_sum fun j hj => hpoint j hj
  have hsum_const : ∑ _j ∈ B, ((k : ℝ) ^ 2 / 4) * a i =
      (B.card : ℝ) * (((k : ℝ) ^ 2 / 4) * a i) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hmass : (B.card : ℝ) * (((k : ℝ) ^ 2 / 4) * a i) ≤ S := by
    calc
      (B.card : ℝ) * (((k : ℝ) ^ 2 / 4) * a i) =
          ∑ j ∈ B, ((k : ℝ) ^ 2 / 4) * a i := hsum_const.symm
      _ ≤ ∑ j ∈ B, b j := hsum_block
      _ ≤ S := hblock_sum B
  have hq : 0 ≤ ((k : ℝ) ^ 2 / 4) * a i := by positivity
  have hmain : ((k : ℝ) ^ 3 / 16) * a i ≤ S := by
    calc
      ((k : ℝ) ^ 3 / 16) * a i =
          ((k : ℝ) / 4) * (((k : ℝ) ^ 2 / 4) * a i) := by ring
      _ ≤ (B.card : ℝ) * (((k : ℝ) ^ 2 / 4) * a i) :=
        mul_le_mul_of_nonneg_right hcardR hq
      _ ≤ S := hmass
  have hscaled := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 16)
  have hcore : (k : ℝ) ^ 3 * a i ≤ 16 * S := by
    nlinarith [hscaled]
  have hkpos : 0 < (k : ℝ) ^ 3 := by positivity
  refine ⟨i, hi_one, hi_bounds.2, ?_⟩
  change a i ≤ 16 * (S + 1) / (k : ℝ) ^ 3
  apply (le_div_iff₀ hkpos).2
  nlinarith

/-- The Section 5 minimum-gradient estimate for the RAG iterates. -/
theorem rag_minimum_gradient_rate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (α s L : ℝ) (f : H → ℝ) (y w : ℕ → H) (xStar : H)
    (hconvex : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f)
    (hgrad : LipschitzWith L.toNNReal (gradient f)) (hmin : IsMinOn f Set.univ xStar)
    (hRAG : IsRAG α s f y w)
    (hα : 3 ≤ α) (hs : 0 < s) (hLpos : 0 < L) (hsL : s * L < 1) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ k : ℕ, K ≤ k → 1 ≤ k →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ ‖gradient f (y i)‖ ^ 2 ≤ C / ((k : ℝ) ^ 3) := by
  have hderiv (z : H) : HasFDerivAt f (innerSL ℝ (gradient f z)) z :=
    hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt
  exact minimum_gradient_rate_of_summable (gradient f) y
    (rag_energy_descent α s L f (gradient f) y w xStar hconvex hderiv hgrad hmin
      hRAG hα hs hLpos hsL).2.1
