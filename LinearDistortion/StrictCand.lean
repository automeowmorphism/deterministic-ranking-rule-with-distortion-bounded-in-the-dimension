module

public import LinearDistortion.Bits

@[expose] public section

noncomputable section

/-! Candidate positions for the strict lower bound, in the frame where the chosen candidate is
`0`. Candidate `0` sits at the last vertex. Candidate `a ≠ 0` with highest bit `r` sits at
`(1 - ε) e_r + ε c'`, where `c'` is the position of `a` with bit `r` cleared. A voter then
compares two candidates at the highest bit where they differ. -/

namespace LinearDistortion

/-! ### The highest differing bit -/

lemma testBit_log2_xor {p q : ℕ} (h : p ≠ q) :
    p.testBit (p ^^^ q).log2 ≠ q.testBit (p ^^^ q).log2 := by
  have hne : p ^^^ q ≠ 0 := fun h0 ↦ h (eq_of_xor_eq_zero h0)
  have := Nat.testBit_log2 hne
  rw [Nat.testBit_xor] at this
  intro he; rw [he] at this; simp at this

lemma testBit_eq_of_log2_xor_lt {p q j : ℕ} (h : p ≠ q) (hj : (p ^^^ q).log2 < j) :
    p.testBit j = q.testBit j := by
  have hne : p ^^^ q ≠ 0 := fun h0 ↦ h (eq_of_xor_eq_zero h0)
  have hlt : p ^^^ q < 2 ^ j := (Nat.log2_lt hne).1 hj
  have := Nat.testBit_lt_two_pow hlt
  rw [Nat.testBit_xor] at this
  revert this; cases p.testBit j <;> cases q.testBit j <;> simp

/-- `p < q` exactly when `q` has the highest differing bit. -/
lemma lt_iff_testBit_log2_xor {p q : ℕ} (h : p ≠ q) :
    p < q ↔ q.testBit (p ^^^ q).log2 = true := by
  have h1 := testBit_log2_xor h
  have h2 := fun j (hj : (p ^^^ q).log2 < j) ↦ testBit_eq_of_log2_xor_lt h hj
  constructor
  · intro hpq
    by_contra hq
    have hq' : q.testBit (p ^^^ q).log2 = false := by simpa using hq
    have hp' : p.testBit (p ^^^ q).log2 = true := by
      revert h1; rw [hq']; simp
    exact absurd (Nat.lt_of_testBit _ hq' hp' (fun j hj ↦ (h2 j hj).symm)) (not_lt.2 hpq.le)
  · intro hq
    have hp' : p.testBit (p ^^^ q).log2 = false := by
      revert h1; rw [hq]; simp
    exact Nat.lt_of_testBit _ hp' hq h2

/-- Clearing the highest bit makes a number smaller. -/
lemma xor_two_pow_log2_lt {a : ℕ} (ha : a ≠ 0) : a ^^^ 2 ^ a.log2 < a := by
  have h1 : a ^^^ 2 ^ a.log2 < 2 ^ a.log2 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    rcases hi.lt_or_eq with hi | rfl
    · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt ha).1 hi)]; simp [hi.ne]
    · rw [Nat.testBit_log2 ha]; simp
  exact lt_of_lt_of_le h1 (Nat.log2_self_le ha)

lemma log2_xor_two_pow_lt {a : ℕ} (ha : a ≠ 0) (h1 : a ^^^ 2 ^ a.log2 ≠ 0) :
    (a ^^^ 2 ^ a.log2).log2 < a.log2 := by
  rw [Nat.log2_lt h1]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  rcases hi.lt_or_eq with hi | rfl
  · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt ha).1 hi)]; simp [hi.ne]
  · rw [Nat.testBit_log2 ha]; simp

/-! ### Positions -/

variable (k : ℕ) (ε : ℝ)

/-- The vertex of bit `r`, or the last vertex if `r` is too large. -/
def bitVertex (r : ℕ) : Fin (k + 1) := if h : r < k then ⟨r, by omega⟩ else Fin.last k

/-- The position of candidate `a` in the frame where the chosen candidate is `0`. -/
def candPos (a : ℕ) : Fin (k + 1) → ℝ :=
  if ha : a = 0 then Pi.single (Fin.last k) 1
  else (1 - ε) • Pi.single (bitVertex k a.log2) 1 + ε • candPos (a ^^^ 2 ^ a.log2)
termination_by a
decreasing_by exact xor_two_pow_log2_lt ha

variable {k ε}

lemma candPos_zero : candPos k ε 0 = Pi.single (Fin.last k) 1 := by
  rw [candPos]; simp

lemma candPos_of_ne {a : ℕ} (ha : a ≠ 0) : candPos k ε a =
    (1 - ε) • Pi.single (bitVertex k a.log2) 1 + ε • candPos k ε (a ^^^ 2 ^ a.log2) := by
  rw [candPos]; simp [ha]

lemma candPos_nonneg (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (a : ℕ) (ℓ : Fin (k + 1)) :
    0 ≤ candPos k ε a ℓ := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  by_cases ha : a = 0
  · subst ha; rw [candPos_zero]; simp [Pi.single_apply]; split_ifs <;> norm_num
  · rw [candPos_of_ne ha]
    have := ih _ (xor_two_pow_log2_lt ha)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have : 0 ≤ 1 - ε := by linarith
    split_ifs <;> nlinarith

lemma candPos_sum (a : ℕ) : ∑ ℓ, candPos k ε a ℓ = 1 := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  by_cases ha : a = 0
  · subst ha; rw [candPos_zero]; simp
  · rw [candPos_of_ne ha]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ih _ (xor_two_pow_log2_lt ha)]
    simp

/-- Utility of a voter `v` for candidate `a`. -/
def candUtil (v : Fin (k + 1) → ℝ) (a : ℕ) : ℝ := v ⬝ᵥ candPos k ε a

lemma candUtil_zero (v : Fin (k + 1) → ℝ) : candUtil (ε := ε) v 0 = v (Fin.last k) := by
  simp [candUtil, candPos_zero, dotProduct_single]

lemma candUtil_of_ne (v : Fin (k + 1) → ℝ) {a : ℕ} (ha : a ≠ 0) :
    candUtil (ε := ε) v a =
      (1 - ε) * v (bitVertex k a.log2) + ε * candUtil (ε := ε) v (a ^^^ 2 ^ a.log2) := by
  simp only [candUtil, candPos_of_ne ha, dotProduct_add, dotProduct_smul, dotProduct_single,
    smul_eq_mul, mul_one]

lemma candUtil_bounds (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (v : Fin (k + 1) → ℝ) (hv0 : ∀ ℓ, 0 ≤ v ℓ)
    (hv1 : ∀ ℓ, v ℓ ≤ 1) (a : ℕ) : 0 ≤ candUtil (ε := ε) v a ∧ candUtil (ε := ε) v a ≤ 1 := by
  unfold candUtil dotProduct
  constructor
  · exact Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (hv0 ℓ) (candPos_nonneg hε hε1 a ℓ)
  · calc ∑ ℓ, v ℓ * candPos k ε a ℓ ≤ ∑ ℓ, candPos k ε a ℓ :=
          Finset.sum_le_sum fun ℓ _ ↦ by
            have := candPos_nonneg hε hε1 a ℓ; have := hv1 ℓ; have := hv0 ℓ; nlinarith
      _ = 1 := candPos_sum a

/-! ### Comparison -/

/-- A voter's order on the coordinates: at bit `r < k`, if `y` has bit `r` the coordinate
beats every lower bit and the last one by `g`, and otherwise loses to them by `g`. -/
def BitOrder (v : Fin (k + 1) → ℝ) (y : ℕ) (g : ℝ) : Prop :=
  ∀ r < k, ∀ t : Fin (k + 1), (t = Fin.last k ∨ t.val < r) →
    (y.testBit r = true → v t + g ≤ v (bitVertex k r)) ∧
    (y.testBit r = false → v (bitVertex k r) + g ≤ v t)

lemma bitVertex_log2_or {k b : ℕ} (hb : b < 2 ^ k) :
    b = 0 ∨ (bitVertex k b.log2).val = b.log2 := by
  by_cases h0 : b = 0
  · exact Or.inl h0
  · right; have := (Nat.log2_lt h0).2 hb; simp [bitVertex, this]

/-- The key comparison: voter `y` strictly prefers whichever candidate agrees with `y` at the
highest bit where the two candidates differ. -/
theorem candUtil_lt (hε : 0 < ε) (hε1 : ε ≤ 1) {v : Fin (k + 1) → ℝ} {y : ℕ} {g : ℝ}
    (hv0 : ∀ ℓ, 0 ≤ v ℓ) (hv1 : ∀ ℓ, v ℓ ≤ 1) (hord : BitOrder v y g) (hg : ε < (1 - ε) * g)
    (a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hab : a ≠ b)
    (hy : y.testBit (a ^^^ b).log2 = a.testBit (a ^^^ b).log2) :
    candUtil (ε := ε) v b < candUtil (ε := ε) v a := by
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
  have bnd := candUtil_bounds (k := k) hε.le hε1 v hv0 hv1
  -- the case where both have the same highest bit
  by_cases hsame : a ≠ 0 ∧ b ≠ 0 ∧ a.log2 = b.log2
  · obtain ⟨ha0, hb0, hl⟩ := hsame
    set a1 := a ^^^ 2 ^ a.log2
    set b1 := b ^^^ 2 ^ a.log2
    have hxor : a1 ^^^ b1 = a ^^^ b := xor_xor_xor a b _
    have hab1 : a1 ≠ b1 := fun h ↦ hab (by
      have := congrArg (· ^^^ 2 ^ a.log2) h; simpa [a1, b1, xor_xor_cancel] using this)
    have hlt : (a ^^^ b).log2 < a.log2 := by
      have hne : a ^^^ b ≠ 0 := fun h0 ↦ hab (eq_of_xor_eq_zero h0)
      rw [Nat.log2_lt hne]
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [Nat.testBit_xor]
      rcases hi.lt_or_eq with hi | rfl
      · rw [Nat.testBit_lt_two_pow ((Nat.log2_lt ha0).1 hi),
          Nat.testBit_lt_two_pow ((Nat.log2_lt hb0).1 (hl ▸ hi))]; rfl
      · rw [Nat.testBit_log2 ha0, hl, Nat.testBit_log2 hb0]; rfl
    have ha1 : a1.testBit (a ^^^ b).log2 = a.testBit (a ^^^ b).log2 := by
      simp only [a1, Nat.testBit_xor, Nat.testBit_two_pow, hlt.ne', decide_false,
        Bool.xor_false]
    have hih := ih a1 (xor_two_pow_log2_lt ha0) b1 (lt_trans (xor_two_pow_log2_lt ha0) ha)
      (by
        have := xor_two_pow_log2_lt hb0
        simp only [b1, hl]; exact lt_trans this hb) hab1
      (by rw [hxor, hy, ha1])
    rw [candUtil_of_ne v ha0, candUtil_of_ne v hb0, ← hl]
    nlinarith
  -- otherwise the highest differing bit is the highest bit of the larger one
  push Not at hsame
  rcases lt_trichotomy a b with hlt | heq | hgt
  · -- `b` is larger, so `b` has the highest differing bit, and `y` lacks it
    have hb0 : b ≠ 0 := by omega
    have hab' : (a ≠ 0 ∧ a.log2 < b.log2) ∨ a = 0 := by
      by_cases ha0 : a = 0
      · exact Or.inr ha0
      left; refine ⟨ha0, ?_⟩
      rcases lt_trichotomy a.log2 b.log2 with h | h | h
      · exact h
      · exact absurd h (hsame ha0 hb0)
      · exfalso
        have := (Nat.log2_lt hb0).1 h
        have := Nat.log2_self_le ha0
        have : 2 ^ (b.log2 + 1) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by norm_num) h
        omega
    have hr : (a ^^^ b).log2 = b.log2 := by
      have hne : a ^^^ b ≠ 0 := fun h0 ↦ hab (eq_of_xor_eq_zero h0)
      rw [Nat.log2_eq_iff hne]
      constructor
      · apply Nat.ge_two_pow_of_testBit
        rw [Nat.testBit_xor, Nat.testBit_log2 hb0]
        rcases hab' with h | rfl
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h.1).1 h.2) le_rfl)]; rfl
        · simp
      · apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le
          ((Nat.log2_lt hb0).1 (Nat.lt_succ_self _)) (Nat.pow_le_pow_right (by norm_num) hi))]
        rcases hab' with h | rfl
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h.1).1 (by omega))
            (Nat.pow_le_pow_right (by norm_num) hi))]
          rfl
        · simp
    have hya : y.testBit b.log2 = false := by
      rw [← hr, hy, hr]
      rcases hab' with h | rfl
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h.1).1 h.2) le_rfl)
      · simp
    have hbk : b.log2 < k := (Nat.log2_lt hb0).2 hb
    -- the coordinate `t` carrying most of `a`
    have ht : ∃ t : Fin (k + 1), (t = Fin.last k ∨ t.val < b.log2) ∧
        (1 - ε) * v t ≤ candUtil (ε := ε) v a := by
      rcases hab' with h | rfl
      · have ha0 : a ≠ 0 := h.1
        refine ⟨bitVertex k a.log2, Or.inr ?_, ?_⟩
        · have := (Nat.log2_lt ha0).2 ha; simp [bitVertex, this, h.2]
        · rw [candUtil_of_ne v ha0]
          have := (bnd (a ^^^ 2 ^ a.log2)).1
          nlinarith
      · refine ⟨Fin.last k, Or.inl rfl, ?_⟩
        rw [candUtil_zero]
        have := hv0 (Fin.last k)
        nlinarith
    obtain ⟨t, ht, hta⟩ := ht
    have hord' := (hord b.log2 hbk t ht).2 hya
    rw [candUtil_of_ne v hb0]
    have := (bnd (b ^^^ 2 ^ b.log2)).2
    nlinarith
  · exact absurd heq hab
  · -- `a` is larger, so `a` has the highest differing bit, and `y` has it
    have ha0 : a ≠ 0 := by omega
    have hab' : (b ≠ 0 ∧ b.log2 < a.log2) ∨ b = 0 := by
      by_cases hb0 : b = 0
      · exact Or.inr hb0
      left; refine ⟨hb0, ?_⟩
      rcases lt_trichotomy b.log2 a.log2 with h | h | h
      · exact h
      · exact absurd h.symm (hsame ha0 hb0)
      · exfalso
        have := (Nat.log2_lt ha0).1 h
        have := Nat.log2_self_le hb0
        have : 2 ^ (a.log2 + 1) ≤ 2 ^ b.log2 := Nat.pow_le_pow_right (by norm_num) h
        omega
    have hr : (a ^^^ b).log2 = a.log2 := by
      rw [Nat.xor_comm]
      have hne : b ^^^ a ≠ 0 := fun h0 ↦ hab (eq_of_xor_eq_zero h0).symm
      rw [Nat.log2_eq_iff hne]
      constructor
      · apply Nat.ge_two_pow_of_testBit
        rw [Nat.testBit_xor, Nat.testBit_log2 ha0]
        rcases hab' with h | rfl
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h.1).1 h.2) le_rfl)]; rfl
        · simp
      · apply Nat.lt_pow_two_of_testBit
        intro i hi
        rw [Nat.testBit_xor, Nat.testBit_lt_two_pow (lt_of_lt_of_le
          ((Nat.log2_lt ha0).1 (Nat.lt_succ_self _)) (Nat.pow_le_pow_right (by norm_num) hi))]
        rcases hab' with h | rfl
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((Nat.log2_lt h.1).1 (by omega))
            (Nat.pow_le_pow_right (by norm_num) hi))]
          rfl
        · simp
    have hya : y.testBit a.log2 = true := by
      rw [← hr, hy, hr, Nat.testBit_log2 ha0]
    have hak : a.log2 < k := (Nat.log2_lt ha0).2 ha
    have ht : ∃ t : Fin (k + 1), (t = Fin.last k ∨ t.val < a.log2) ∧
        candUtil (ε := ε) v b ≤ (1 - ε) * v t + ε := by
      rcases hab' with h | rfl
      · have hb0 : b ≠ 0 := h.1
        refine ⟨bitVertex k b.log2, Or.inr ?_, ?_⟩
        · have := (Nat.log2_lt hb0).2 hb; simp [bitVertex, this, h.2]
        · rw [candUtil_of_ne v hb0]
          have := (bnd (b ^^^ 2 ^ b.log2)).2
          nlinarith
      · refine ⟨Fin.last k, Or.inl rfl, ?_⟩
        rw [candUtil_zero]
        have := hv1 (Fin.last k)
        nlinarith
    obtain ⟨t, ht, htb⟩ := ht
    have hord' := (hord a.log2 hak t ht).1 hya
    rw [candUtil_of_ne v ha0]
    have := (bnd (a ^^^ 2 ^ a.log2)).1
    nlinarith

end LinearDistortion
