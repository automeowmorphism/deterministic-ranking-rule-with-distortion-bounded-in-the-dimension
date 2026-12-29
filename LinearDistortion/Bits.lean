module

public import Mathlib

@[expose] public section

/-! Facts about the highest set bit of an exclusive or. -/

namespace LinearDistortion

lemma xor_xor_xor (a b c : ℕ) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

lemma xor_xor_cancel (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

lemma eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  rw [← xor_xor_cancel a b, h, Nat.zero_xor]

/-- Two numbers with the same highest bit `r` differ by less than `2 ^ r`. -/
lemma xor_lt_of_log2_eq {p q r : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hpr : p.log2 = r)
    (hqr : q.log2 = r) : p ^^^ q < 2 ^ r := by
  have hp' := (Nat.log2_eq_iff hp).1 hpr
  have hq' := (Nat.log2_eq_iff hq).1 hqr
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases hi.lt_or_eq with hi | rfl
  · have h2 : 2 ^ (r + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hp'.2 h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hq'.2 h2)]
    rfl
  · rw [← hpr, Nat.testBit_log2 hp, hpr, ← hqr, Nat.testBit_log2 hq]
    rfl

/-- Changing the highest bit `r` of `q`, or a higher one, gives at least `2 ^ r`. -/
lemma le_xor_of_log2_ne {p q r : ℕ} (hq : q ≠ 0) (hqr : q.log2 = r)
    (h : p = 0 ∨ p.log2 ≠ r) : 2 ^ r ≤ p ^^^ q := by
  have hq' := (Nat.log2_eq_iff hq).1 hqr
  rcases h with rfl | h
  · simpa using hq'.1
  by_cases hp : p = 0
  · subst hp; simpa using hq'.1
  rcases lt_or_gt_of_ne h with h | h
  · apply Nat.ge_two_pow_of_testBit
    rw [Nat.testBit_xor, ← hqr, Nat.testBit_log2 hq, hqr]
    have : p < 2 ^ r := by
      have := (Nat.log2_lt hp).1 h
      exact this
    rw [Nat.testBit_lt_two_pow this]; rfl
  · have hs : 2 ^ p.log2 ≤ p ^^^ q := by
      apply Nat.ge_two_pow_of_testBit
      rw [Nat.testBit_xor, Nat.testBit_log2 hp]
      have h2 : 2 ^ (r + 1) ≤ 2 ^ p.log2 := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hq'.2 h2)]; rfl
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h.le) hs

end LinearDistortion
