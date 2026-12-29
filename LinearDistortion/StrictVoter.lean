module

public import LinearDistortion.StrictCand

@[expose] public section

noncomputable section

/-! Voter positions for the strict lower bound, in the frame where the chosen candidate is `0`:
the unperturbed position (the centre for voter `0`, else the vertex of its highest bit), moved a
little towards weights `2^k ± 2^r` that order the coordinates bit by bit. -/

namespace LinearDistortion

variable (k : ℕ) (δ : ℝ)

/-- Raw weights: `2^k ± 2^r` at bit `r`, with `+` when `y` has bit `r`; `2^k` at the last. -/
def rawWeight (y : ℕ) (ℓ : Fin (k + 1)) : ℝ :=
  if ℓ = Fin.last k then 2 ^ k else 2 ^ k + (if y.testBit ℓ.val then 1 else -1) * 2 ^ ℓ.val

/-- Their total. -/
def rawTotal (y : ℕ) : ℝ := ∑ ℓ, rawWeight k y ℓ

/-- The unperturbed voter position. -/
def basePos (y : ℕ) : Fin (k + 1) → ℝ :=
  if y = 0 then fun _ ↦ 1 / (k + 1) else Pi.single (bitVertex k y.log2) 1

/-- The voter position. -/
def voterPos (y : ℕ) (ℓ : Fin (k + 1)) : ℝ :=
  (1 - δ) * basePos k y ℓ + δ * (rawWeight k y ℓ / rawTotal k y)

variable {k δ}

lemma pow_lt_of_ne_last {ℓ : Fin (k + 1)} (h : ℓ ≠ Fin.last k) : (2 : ℝ) ^ ℓ.val < 2 ^ k := by
  have : ℓ.val < k := by
    have := ℓ.2; have : ℓ.val ≠ k := fun h' ↦ h (Fin.ext h'); omega
  exact pow_lt_pow_right₀ (by norm_num) this

lemma rawWeight_pos (y : ℕ) (ℓ : Fin (k + 1)) : 0 < rawWeight k y ℓ := by
  unfold rawWeight
  split_ifs with h1 h2
  · positivity
  · have := pow_lt_of_ne_last h1; positivity
  · have := pow_lt_of_ne_last h1; linarith

lemma rawWeight_le (y : ℕ) (ℓ : Fin (k + 1)) : rawWeight k y ℓ ≤ 2 ^ (k + 1) := by
  unfold rawWeight
  have h2 : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
  split_ifs with h1 h3
  · rw [h2]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  · have := pow_lt_of_ne_last h1; linarith
  · rw [h2]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) ℓ.val,
      pow_pos (by norm_num : (0 : ℝ) < 2) k]

lemma rawTotal_pos (y : ℕ) : 0 < rawTotal k y :=
  Finset.sum_pos (fun ℓ _ ↦ rawWeight_pos y ℓ) Finset.univ_nonempty

lemma rawTotal_le (y : ℕ) : rawTotal k y ≤ (k + 1) * 2 ^ (k + 1) := by
  calc rawTotal k y ≤ ∑ _ℓ : Fin (k + 1), (2 : ℝ) ^ (k + 1) :=
        Finset.sum_le_sum fun ℓ _ ↦ rawWeight_le y ℓ
    _ = (k + 1) * 2 ^ (k + 1) := by simp

lemma basePos_nonneg (y : ℕ) (ℓ : Fin (k + 1)) : 0 ≤ basePos k y ℓ := by
  unfold basePos; split_ifs
  · positivity
  · simp only [Pi.single_apply]; split_ifs <;> norm_num

lemma basePos_sum (y : ℕ) : ∑ ℓ, basePos k y ℓ = 1 := by
  unfold basePos; split_ifs
  · simp; field_simp
  · simp

lemma voterPos_nonneg (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (y : ℕ) (ℓ : Fin (k + 1)) :
    0 ≤ voterPos k δ y ℓ := by
  unfold voterPos
  have := basePos_nonneg (k := k) y ℓ
  have := rawWeight_pos (k := k) y ℓ
  have := rawTotal_pos (k := k) y
  have : 0 ≤ 1 - δ := by linarith
  positivity

lemma voterPos_sum (y : ℕ) : ∑ ℓ, voterPos k δ y ℓ = 1 := by
  unfold voterPos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, basePos_sum, ← Finset.sum_div]
  have := rawTotal_pos (k := k) y
  rw [show ∑ ℓ, rawWeight k y ℓ = rawTotal k y from rfl, div_self this.ne']
  ring

lemma voterPos_le_one (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (y : ℕ) (ℓ : Fin (k + 1)) :
    voterPos k δ y ℓ ≤ 1 := by
  rw [← voterPos_sum (k := k) (δ := δ) y]
  exact Finset.single_le_sum (fun s _ ↦ voterPos_nonneg hδ hδ1 y s) (Finset.mem_univ ℓ)

lemma voterPos_last_ge (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (y : ℕ) :
    δ / (2 * (k + 1)) ≤ voterPos k δ y (Fin.last k) := by
  unfold voterPos
  have h0 := basePos_nonneg (k := k) y (Fin.last k)
  have hT := rawTotal_pos (k := k) y
  have hTle := rawTotal_le (k := k) y
  have hw : rawWeight k y (Fin.last k) = 2 ^ k := by simp [rawWeight]
  rw [hw]
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have : 1 / (2 * (k + 1)) ≤ 2 ^ k / rawTotal k y := by
    rw [div_le_div_iff₀ (by positivity) hT]
    have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    nlinarith
  have : 0 ≤ 1 - δ := by linarith
  calc δ / (2 * (k + 1)) = δ * (1 / (2 * (k + 1))) := by ring
    _ ≤ δ * (2 ^ k / rawTotal k y) := mul_le_mul_of_nonneg_left (by assumption) hδ
    _ ≤ _ := by nlinarith [mul_nonneg this h0]

lemma voterPos_bitVertex_ge (hδ : 0 ≤ δ) {y : ℕ} (hy : y ≠ 0) :
    1 - δ ≤ voterPos k δ y (bitVertex k y.log2) := by
  unfold voterPos
  have hw := rawWeight_pos (k := k) y (bitVertex k y.log2)
  have hT := rawTotal_pos (k := k) y
  simp only [basePos, hy, ite_false, Pi.single_eq_same, mul_one]
  have : 0 ≤ δ * (rawWeight k y (bitVertex k y.log2) / rawTotal k y) := by positivity
  linarith

lemma voterPos_zero_ge (hδ : 0 ≤ δ) (ℓ : Fin (k + 1)) :
    (1 - δ) / (k + 1) ≤ voterPos k δ 0 ℓ := by
  unfold voterPos
  have hw := rawWeight_pos (k := k) 0 ℓ
  have hT := rawTotal_pos (k := k) 0
  simp only [basePos, ite_true]
  have : 0 ≤ δ * (rawWeight k 0 ℓ / rawTotal k 0) := by positivity
  have e : (1 - δ) * (1 / (k + 1 : ℝ)) = (1 - δ) / (k + 1) := by ring
  linarith

lemma voterPos_last_le (hδ : 0 ≤ δ) {y : ℕ} (hy : y ≠ 0) (hyk : y < 2 ^ k) :
    voterPos k δ y (Fin.last k) ≤ δ := by
  unfold voterPos
  have hlt : y.log2 < k := (Nat.log2_lt hy).2 hyk
  have hne : bitVertex k y.log2 ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp [bitVertex, hlt] at this; omega
  simp only [basePos, hy, Pi.single_apply, hne.symm, ↓reduceIte, mul_zero, zero_add]
  have hw := rawWeight_pos (k := k) y (Fin.last k)
  have hT := rawTotal_pos (k := k) y
  have : rawWeight k y (Fin.last k) ≤ rawTotal k y :=
    Finset.single_le_sum (fun s _ ↦ (rawWeight_pos y s).le) (Finset.mem_univ _)
  have : rawWeight k y (Fin.last k) / rawTotal k y ≤ 1 := by rw [div_le_one hT]; exact this
  nlinarith

/-- The voter positions order the coordinates bit by bit, with gap `δ / rawTotal`. -/
lemma voterPos_bitOrder (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {y : ℕ} (hyk : y < 2 ^ k) :
    BitOrder (voterPos k δ y) y (δ / rawTotal k y) := by
  intro r hr t ht
  have hT := rawTotal_pos (k := k) y
  have hbr : bitVertex k r = ⟨r, by omega⟩ := by simp [bitVertex, hr]
  have hrl : bitVertex k r ≠ Fin.last k := by
    rw [hbr]; intro h; have := congrArg Fin.val h; simp at this; omega
  -- the raw weights
  have hWr : rawWeight k y (bitVertex k r) =
      2 ^ k + (if y.testBit r then 1 else -1) * 2 ^ r := by
    simp only [rawWeight, hrl, ↓reduceIte]; rw [hbr]
  have hWt : ∀ (hyr : Bool), y.testBit r = hyr →
      (hyr = true → rawWeight k y t + 1 ≤ rawWeight k y (bitVertex k r)) ∧
      (hyr = false → rawWeight k y (bitVertex k r) + 1 ≤ rawWeight k y t) := by
    intro hyr hy
    rw [hWr, hy]
    rcases ht with rfl | ht
    · simp only [rawWeight, ite_true]
      have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
      cases hyr
      · refine ⟨fun h ↦ absurd h (by simp), fun _ ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by simp)⟩
        simp only [↓reduceIte]; linarith
    · have htl : t ≠ Fin.last k := by
        intro h; rw [h] at ht; simp at ht; omega
      simp only [rawWeight, htl, ite_false]
      have h1 : (1 : ℝ) ≤ 2 ^ t.val := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ t.val * 2 ≤ 2 ^ r := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) ht
      cases hyr
      · refine ⟨fun h ↦ absurd h (by simp), fun _ ↦ ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> linarith
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by simp)⟩
        simp only [↓reduceIte]; split_ifs <;> linarith
  -- the unperturbed positions never disagree
  have hB : (y.testBit r = true → basePos k y t ≤ basePos k y (bitVertex k r)) ∧
      (y.testBit r = false → basePos k y (bitVertex k r) ≤ basePos k y t) := by
    unfold basePos
    by_cases hy0 : y = 0
    · simp [hy0]
    simp only [hy0, ite_false, Pi.single_apply]
    have hlog : y.log2 < k := (Nat.log2_lt hy0).2 hyk
    have hbv : bitVertex k y.log2 = ⟨y.log2, by omega⟩ := by simp [bitVertex, hlog]
    constructor
    · intro hyr
      have hle : r ≤ y.log2 := by
        by_contra h; push Not at h
        rw [Nat.testBit_lt_two_pow ((Nat.log2_lt hy0).1 h)] at hyr; simp at hyr
      have htne : t ≠ bitVertex k y.log2 := by
        rw [hbv]; intro h
        rcases ht with rfl | ht
        · have := congrArg Fin.val h; simp at this; omega
        · rw [h] at ht; simp at ht; omega
      simp only [htne, ↓reduceIte]; split_ifs <;> norm_num
    · intro hyr
      have hne : bitVertex k r ≠ bitVertex k y.log2 := by
        intro h
        rw [hbr, hbv] at h
        have : r = y.log2 := congrArg Fin.val h
        rw [this, Nat.testBit_log2 hy0] at hyr; simp at hyr
      simp only [hne, ↓reduceIte]; split_ifs <;> norm_num
  have key := hWt (y.testBit r) rfl
  constructor
  · intro hyr
    have h1 := key.1 hyr
    have h2 := hB.1 hyr
    unfold voterPos
    have : δ * ((rawWeight k y t + 1) / rawTotal k y) ≤
        δ * (rawWeight k y (bitVertex k r) / rawTotal k y) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hT.le) hδ
    have e : δ * ((rawWeight k y t + 1) / rawTotal k y) =
        δ * (rawWeight k y t / rawTotal k y) + δ / rawTotal k y := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - δ)]
  · intro hyr
    have h1 := key.2 hyr
    have h2 := hB.2 hyr
    unfold voterPos
    have : δ * ((rawWeight k y (bitVertex k r) + 1) / rawTotal k y) ≤
        δ * (rawWeight k y t / rawTotal k y) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hT.le) hδ
    have e : δ * ((rawWeight k y (bitVertex k r) + 1) / rawTotal k y) =
        δ * (rawWeight k y (bitVertex k r) / rawTotal k y) + δ / rawTotal k y := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - δ)]

end LinearDistortion
