module

public import Mathlib

@[expose] public section

noncomputable section

/-! Chains, and the counting lemma `∑ 2 ^ (-L x) ≤ 1`.

Occurrences `x : ι` stand for voters `X x`. Voter `v` gives candidate `c` the rank `rk v c`
(smaller is better) and ranks `top v` first. A chain of length `r` for candidate `j` is a list
of `r` distinct occurrences `x₁, …, x_r` such that each `x_a` ranks `j` at least as high as
the favorite of every later `x_b`. -/

namespace LinearDistortion

variable {ι V C : Type*} (rk : V → C → ℕ) (top : V → C) (X : ι → V)

/-- `T` contains a chain of length `r` for `j`. -/
def HasChain (j : C) (T : Finset ι) (r : ℕ) : Prop :=
  ∃ c : Fin r → ι, Function.Injective c ∧ (∀ a, c a ∈ T) ∧
    ∀ a b, a < b → rk (X (c a)) j ≤ rk (X (c a)) (top (X (c b)))

variable {rk top X}

lemma hasChain_zero (j : C) (T : Finset ι) : HasChain rk top X j T 0 :=
  ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩

lemma HasChain.mono_set {j : C} {T T' : Finset ι} {r : ℕ} (h : HasChain rk top X j T r)
    (hT : T ⊆ T') : HasChain rk top X j T' r := by
  obtain ⟨c, hc, hT', hp⟩ := h
  exact ⟨c, hc, fun a ↦ hT (hT' a), hp⟩

lemma HasChain.le_card {j : C} {T : Finset ι} {r : ℕ} (h : HasChain rk top X j T r) :
    r ≤ T.card := by
  classical
  obtain ⟨c, hc, hT, -⟩ := h
  have := Finset.card_le_card (show Finset.univ.image c ⊆ T by
    intro y hy; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy; exact hT a)
  rwa [Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin] at this

lemma HasChain.of_le {j : C} {T : Finset ι} {r r' : ℕ} (h : HasChain rk top X j T r)
    (hr : r' ≤ r) : HasChain rk top X j T r' := by
  obtain ⟨c, hc, hT, hp⟩ := h
  refine ⟨c ∘ Fin.castLE hr, hc.comp (Fin.castLE_injective hr), fun a ↦ hT _, ?_⟩
  intro a b hab
  exact hp _ _ (Fin.lt_def.2 (by simpa only [Fin.val_castLE] using Fin.lt_def.1 hab))

variable (rk top X) [DecidableEq ι]

open Classical in
/-- The longest chain for the favorite of `x` among the other occurrences of `T`. -/
def longest (T : Finset ι) (x : ι) : ℕ :=
  Nat.findGreatest (fun r ↦ HasChain rk top X (top (X x)) (T.erase x) r) T.card

variable {rk top X}

lemma hasChain_longest (T : Finset ι) (x : ι) :
    HasChain rk top X (top (X x)) (T.erase x) (longest rk top X T x) := by
  classical
  exact Nat.findGreatest_spec (P := fun r ↦ HasChain rk top X (top (X x)) (T.erase x) r)
    (Nat.zero_le _) (hasChain_zero _ _)

lemma le_longest {T : Finset ι} {x : ι} {r : ℕ}
    (h : HasChain rk top X (top (X x)) (T.erase x) r) : r ≤ longest rk top X T x := by
  classical
  exact Nat.le_findGreatest (P := fun r ↦ HasChain rk top X (top (X x)) (T.erase x) r)
    (h.le_card.trans (Finset.card_erase_le)) h

lemma longest_mono {T T' : Finset ι} (hT : T' ⊆ T) (x : ι) :
    longest rk top X T' x ≤ longest rk top X T x :=
  le_longest ((hasChain_longest T' x).mono_set (Finset.erase_subset_erase x hT))

/-- Prepending the voter who ranks the favorite of `y` highest. -/
lemma longest_erase_succ_le {T : Finset ι} {x y : ι} (hx : x ∈ T) (hy : y ∈ T.erase x)
    (hmin : ∀ z ∈ T.erase x, rk (X x) (top (X y)) ≤ rk (X x) (top (X z))) :
    longest rk top X (T.erase x) y + 1 ≤ longest rk top X T y := by
  obtain ⟨c, hc, hT, hp⟩ := hasChain_longest (rk := rk) (top := top) (X := X) (T.erase x) y
  apply le_longest
  have hxy : x ≠ y := fun h ↦ by simp [h] at hy
  have hcx : ∀ a, c a ≠ x := fun a h ↦ by
    have := hT a; rw [h] at this; simp at this
  refine ⟨Fin.cons x c, Fin.cons_injective_iff.2 ⟨fun ⟨a, ha⟩ ↦ hcx a ha, hc⟩, ?_, ?_⟩
  · intro a
    refine Fin.cases ?_ (fun a ↦ ?_) a
    · simpa [Finset.mem_erase, hxy] using hx
    · simp only [Fin.cons_succ]
      have := hT a
      simp only [Finset.mem_erase] at this ⊢
      exact ⟨this.1, this.2.2⟩
  · intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd hab (lt_irrefl _)
      | succ b =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact hmin _ (Finset.mem_of_mem_erase (hT b))
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero _)
      | succ b =>
        simp only [Fin.cons_succ]
        exact hp a b (Fin.succ_lt_succ_iff.1 hab)

/-- The counting lemma: `∑ x ∈ T, 2 ^ (-longest x) ≤ 1`. -/
theorem sum_half_pow_longest_le_one (T : Finset ι) :
    ∑ x ∈ T, (1 / 2 : ℝ) ^ longest rk top X T x ≤ 1 := by
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases Nat.lt_or_ge T.card 2 with hT | hT
  · rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hTx : T = {x} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hx, fun y hy ↦ Finset.card_le_one.1 (by omega) y hy x hx⟩
      subst hTx
      rw [Finset.sum_singleton]
      have : longest rk top X {x} x = 0 := by
        have := (hasChain_longest (rk := rk) (top := top) (X := X) {x} x).le_card
        simpa using this
      simp [this]
  have hne : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image T (longest rk top X T) hne
  have hne' : (T.erase x).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hx]; omega)
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image (T.erase x)
    (fun z ↦ rk (X x) (top (X z))) hne'
  have hIH := ih (T.erase x) (Finset.erase_ssubset hx)
  have h8 := longest_erase_succ_le hx hy hymin
  set f := fun z ↦ (1 / 2 : ℝ) ^ longest rk top X T z
  set g := fun z ↦ (1 / 2 : ℝ) ^ longest rk top X (T.erase x) z
  have hfg : ∀ z, f z ≤ g z := fun z ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (longest_mono (Finset.erase_subset x T) z)
  have hfy : 2 * f y ≤ g y := by
    have : (1 / 2 : ℝ) ^ longest rk top X T y ≤ (1 / 2) ^ (longest rk top X (T.erase x) y + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h8
    simp only [f, g, pow_succ] at this ⊢; linarith
  have hfx : f x ≤ f y :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hxmax y (Finset.mem_of_mem_erase hy))
  rw [← Finset.add_sum_erase T f hx, ← Finset.add_sum_erase (T.erase x) f hy]
  rw [← Finset.add_sum_erase (T.erase x) g hy] at hIH
  have := Finset.sum_le_sum (s := (T.erase x).erase y) (fun z _ ↦ hfg z)
  linarith

/-- At most `2 ^ (d - 1)` occurrences have no chain of length `d`. -/
theorem card_short_le (T : Finset ι) (d : ℕ) (hd : 1 ≤ d) :
    (T.filter fun x ↦ longest rk top X T x < d).card ≤ 2 ^ (d - 1) := by
  set S := T.filter fun x ↦ longest rk top X T x < d
  have h1 : ∑ x ∈ S, (1 / 2 : ℝ) ^ (d - 1) ≤ ∑ x ∈ S, (1 / 2 : ℝ) ^ longest rk top X T x :=
    Finset.sum_le_sum fun x hx ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by have := (Finset.mem_filter.1 hx).2; omega)
  have h2 : ∑ x ∈ S, (1 / 2 : ℝ) ^ longest rk top X T x ≤ 1 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ by positivity)) (sum_half_pow_longest_le_one T)
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h3 : (S.card : ℝ) ≤ 2 ^ (d - 1) := by
    have hpos : (0 : ℝ) < (1 / 2) ^ (d - 1) := by positivity
    have : (S.card : ℝ) * (1 / 2) ^ (d - 1) ≤ 1 := h1.trans h2
    rw [one_div_pow] at this
    rw [mul_one_div, div_le_one (by positivity)] at this
    exact this
  exact_mod_cast h3

end LinearDistortion
