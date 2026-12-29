module

public import LinearDistortion.Upper

@[expose] public section

noncomputable section

/-! One rule for every dimension. For each `r ≥ 1` draw `N r - 1` voters, where
`N r = r (r + 1) 2 ^ r`. A candidate is good if for every `r` at least half of these draws
contain a chain of length `r` for it. The favorite of some voter is good, and a good candidate
loses at most the factor of the chain rule, with `N d` in place of `2 ^ d`. -/

namespace LinearDistortion

open scoped ENNReal

variable {d n m : ℕ}

/-- The number of voters drawn, plus one, when looking for chains of length `r`. -/
def listLength (r : ℕ) : ℕ := r * (r + 1) * 2 ^ r

open Classical in
/-- The number of draws of `s` voters that contain a chain of length `r` for `j`. -/
def chainCount (s r : ℕ) (σ : Profile n (m + 1)) (j : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun τ : Fin s → Fin n ↦
    HasChain (rank σ) (favorite σ) τ j Finset.univ r).card

/-- For every `r ≥ 1`, at least half of the draws of `listLength r - 1` voters contain a chain
of length `r` for `j`. -/
def IsGood (σ : Profile n (m + 1)) (j : Fin (m + 1)) : Prop :=
  ∀ r, 1 ≤ r → n ^ (listLength r - 1) ≤ 2 * chainCount (listLength r - 1) r σ j

open Classical in
/-- The rule: a good candidate if there is one. -/
def goodRule : Rule := fun _ _ σ ↦ if h : ∃ j, IsGood σ j then Classical.choose h else 0

lemma chainCount_le (s r : ℕ) (σ : Profile n (m + 1)) (j : Fin (m + 1)) :
    chainCount s r σ j ≤ n ^ s := by
  classical
  unfold chainCount
  convert Finset.card_filter_le _ _
  simp

/-- Counting draws of `s + 1` voters with a position: at most `2 ^ (r - 1)` positions per draw
lack a chain of length `r` for the favorite at that position. -/
lemma card_mul_pow_le (hr : 1 ≤ r) (s : ℕ) (σ : Profile n (m + 1)) :
    (s + 1) * n ^ (s + 1) ≤
      (s + 1) * ∑ i, chainCount s r σ (favorite σ i) + 2 ^ (r - 1) * n ^ (s + 1) := by
  classical
  set P : (Fin (s + 1) → Fin n) → Fin (s + 1) → Prop := fun X p ↦
    HasChain (rank σ) (favorite σ) X (favorite σ (X p)) (Finset.univ.erase p) r
  have hA : ∀ X : Fin (s + 1) → Fin n,
      s + 1 ≤ (Finset.univ.filter (P X)).card + 2 ^ (r - 1) := by
    intro X
    have hshort := card_short_le (rk := rank σ) (top := favorite σ) (X := X) Finset.univ r hr
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p ↦ longest (rank σ) (favorite σ) X Finset.univ p < r)
    have hsub : (Finset.univ.filter fun p ↦
        ¬ longest (rank σ) (favorite σ) X Finset.univ p < r) ⊆ Finset.univ.filter (P X) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      exact (hasChain_longest Finset.univ p).of_le hp
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  have hsum : (s + 1) * n ^ (s + 1) ≤
      ∑ X : Fin (s + 1) → Fin n, (Finset.univ.filter (P X)).card + 2 ^ (r - 1) * n ^ (s + 1) := by
    have := Finset.sum_le_sum fun X (_ : X ∈ Finset.univ) ↦ hA X
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at this
    linarith
  have hswap : ∑ X : Fin (s + 1) → Fin n, (Finset.univ.filter (P X)).card =
      ∑ p, (Finset.univ.filter fun X ↦ P X p).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hp : ∀ p, (Finset.univ.filter fun X ↦ P X p).card =
      ∑ i, chainCount s r σ (favorite σ i) := by
    intro p
    have : (Finset.univ.filter fun X ↦ P X p) = Finset.univ.filter fun X : Fin (s + 1) → Fin n ↦
        HasChain (rank σ) (favorite σ) (p.removeNth X) (favorite σ (X p)) Finset.univ r := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hasChain_erase_iff]
    rw [this, card_filter_draw p (fun i τ ↦ HasChain (rank σ) (favorite σ) τ (favorite σ i)
      Finset.univ r)]
    rfl
  rw [hswap, Finset.sum_congr rfl fun p _ ↦ hp p, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

lemma two_le_listLength (hr : 1 ≤ r) : 2 ≤ listLength r := by
  unfold listLength
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have : 2 ≤ r * (r + 1) := by nlinarith
  nlinarith

open Classical in
/-- Few voters have a favorite that fails for `r`: their number times `r (r + 1)` is at most
`n`. -/
lemma card_bad_mul_le (hr : 1 ≤ r) (σ : Profile n (m + 1)) :
    (Finset.univ.filter fun i ↦ 2 * chainCount (listLength r - 1) r σ (favorite σ i) <
      n ^ (listLength r - 1)).card * (r * (r + 1)) ≤ n := by
  set s := listLength r - 1
  set B := Finset.univ.filter fun i ↦ 2 * chainCount s r σ (favorite σ i) < n ^ s
  have hM : s + 1 = listLength r := Nat.sub_add_cancel (by have := two_le_listLength hr; omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [B]
  have h1 := card_mul_pow_le hr s σ
  have h2 : 2 * ∑ i, chainCount s r σ (favorite σ i) + B.card * n ^ s ≤ 2 * (n * n ^ s) := by
    have hterm : ∀ i, 2 * chainCount s r σ (favorite σ i) + (if i ∈ B then n ^ s else 0) ≤
        2 * n ^ s := by
      intro i
      have := chainCount_le s r σ (favorite σ i)
      by_cases hi : i ∈ B
      · simp only [hi, ↓reduceIte]
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        omega
      · simp only [hi, ↓reduceIte]; omega
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    linarith [this, show n * (2 * n ^ s) = 2 * (n * n ^ s) by ring]
  have hpow : n ^ (s + 1) = n * n ^ s := by rw [pow_succ']
  rw [hpow, hM] at h1
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ']; congr 1; omega
  have key : listLength r * (B.card * n ^ s) ≤ 2 ^ r * (n * n ^ s) := by
    have e1 := Nat.mul_le_mul_left 2 h1
    have e2 := Nat.mul_le_mul_left (listLength r) h2
    rw [← h2r]
    nlinarith [e1, e2]
  have hpos : 0 < 2 ^ r * n ^ s := by positivity
  have : (B.card * (r * (r + 1))) * (2 ^ r * n ^ s) ≤ n * (2 ^ r * n ^ s) := by
    unfold listLength at key; nlinarith
  exact Nat.le_of_mul_le_mul_right this hpos

lemma sum_range_inv_mul_succ (N : ℕ) :
    ∑ r ∈ Finset.range N, (1 : ℝ) / ((r + 1) * (r + 2)) = N / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

/-- With at least one voter, some candidate is good. -/
lemma exists_isGood (hn : 1 ≤ n) (σ : Profile n (m + 1)) : ∃ j, IsGood σ j := by
  classical
  set B : ℕ → Finset (Fin n) := fun r ↦ Finset.univ.filter fun i ↦
    2 * chainCount (listLength r - 1) r σ (favorite σ i) < n ^ (listLength r - 1)
  have hB : ∀ r, 1 ≤ r → ((B r).card : ℝ) ≤ n / (r * (r + 1)) := by
    intro r hr
    have := card_bad_mul_le hr σ
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast this
  set U := (Finset.range n).biUnion fun r ↦ B (r + 1)
  have hU : U.card < n := by
    have h1 : (U.card : ℝ) ≤ ∑ r ∈ Finset.range n, ((B (r + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ r ∈ Finset.range n, ((B (r + 1)).card : ℝ) ≤
        ∑ r ∈ Finset.range n, (n : ℝ) * (1 / ((r + 1) * (r + 2))) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have := hB (r + 1) (by omega)
      push_cast at this
      rw [mul_one_div]
      convert this using 2; ring
    rw [← Finset.mul_sum, sum_range_inv_mul_succ] at h2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h3 : (n : ℝ) * (n / (n + 1)) < n := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact_mod_cast (h1.trans h2).trans_lt h3
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, i ∉ U := by
    by_contra h
    push Not at h
    have : (Finset.univ : Finset (Fin n)) ⊆ U := fun i _ ↦ h i (Finset.mem_univ i)
    have := Finset.card_le_card this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine ⟨favorite σ i, fun r hr ↦ ?_⟩
  have hiB : i ∉ B r := by
    by_cases hrn : r ≤ n
    · intro hmem
      apply hi
      exact Finset.mem_biUnion.2 ⟨r - 1, Finset.mem_range.2 (by omega),
        by rw [Nat.sub_add_cancel hr]; exact hmem⟩
    · have hc : (B r).card * (r * (r + 1)) ≤ n := card_bad_mul_le hr σ
      have hcard : (B r).card = 0 := by
        by_contra h0
        have : r * (r + 1) ≤ (B r).card * (r * (r + 1)) :=
          Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
        nlinarith
      rw [Finset.card_eq_zero] at hcard
      rw [hcard]; exact Finset.notMem_empty i
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiB
  exact hiB

/-- If at least half of the draws of `s ≥ 1` voters contain a chain of length `d` for `j`, then
`j` has welfare at least `τ β n / (2 s)`. -/
lemma welfare_of_chainCount (hd : 1 ≤ d) {s : ℕ} (hs1 : 1 ≤ s) (σ : Profile n (m + 1))
    (x : Instance d n (m + 1)) (hx : x.Realizes σ) (j : Fin (m + 1))
    (hscore : n ^ s ≤ 2 * chainCount s d σ j) :
    3 / (4 * d) * (2 / (1 + Real.sqrt (4 * d - 3))) * n ≤ 2 * s * x.socialWelfare j := by
  classical
  set κ : ℝ := 3 / (4 * d) * (2 / (1 + Real.sqrt (4 * d - 3)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) (x.socialWelfare_nonneg _)
  obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hdraws : (s : ℝ) * n ^ s' * x.socialWelfare j =
      ∑ τ : Fin s → Fin n, ∑ a, x.utility (τ a) j := by
    rw [sum_draws s hs1 (fun i ↦ x.utility i j), hs', Nat.add_sub_cancel]
    rfl
  have hchain : κ * chainCount s d σ j ≤ ∑ τ : Fin s → Fin n, ∑ a, x.utility (τ a) j := by
    unfold chainCount
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ ↦ Finset.sum_nonneg fun a _ ↦ x.utility_nonneg _ _))
    rw [Nat.cast_one, mul_one]
    exact chain_utility x σ hx hd τ j (Finset.mem_filter.1 hτ).2
  have hscore' : (n : ℝ) ^ s ≤ 2 * chainCount s d σ j := by exact_mod_cast hscore
  have hκ : 0 ≤ κ := by positivity
  have key : κ * n ^ s ≤ 2 * (s * n ^ s' * x.socialWelfare j) := by
    rw [hdraws]; nlinarith
  rw [hs', pow_succ] at key
  have hpos : (0 : ℝ) < n ^ s' := by positivity
  have : (κ * n) * n ^ s' ≤ (2 * (s' + 1 : ℕ) * x.socialWelfare j) * n ^ s' := by
    push_cast at key ⊢; nlinarith
  have := le_of_mul_le_mul_right this hpos
  rw [hs']; exact this

/-- One ranking rule has distortion at most `(4/3) d (1 + √(4d - 3)) (d (d + 1) 2^d - 1)` in
every dimension `d ≥ 1`. -/
theorem exists_rule_distortion_le : ∃ f : Rule, ∀ d : ℕ, 1 ≤ d →
    distortion d f ≤ ENNReal.ofReal ((4 / 3 : ℝ) * (d : ℝ) * (1 + Real.sqrt (4 * (d : ℝ) - 3)) *
      ((d : ℝ) * (d + 1) * 2 ^ d - 1)) := by
  refine ⟨goodRule, fun d hd ↦ ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : 0 ≤ Real.sqrt (4 * (d : ℝ) - 3) := Real.sqrt_nonneg _
  set L : ℝ := (d : ℝ) * (d + 1) * 2 ^ d - 1
  have hL2 := two_le_listLength hd
  have hcast : ((listLength d - 1 : ℕ) : ℝ) = L := by
    rw [Nat.cast_sub (by omega)]; simp [listLength, L]
  have hL : (1 : ℝ) ≤ L := by
    rw [← hcast]; exact_mod_cast (by omega : 1 ≤ listLength d - 1)
  have hg : (0 : ℝ) ≤ (4 / 3 : ℝ) * d * (1 + Real.sqrt (4 * (d : ℝ) - 3)) * L :=
    mul_nonneg (by positivity) (by linarith)
  refine distortion_le_ofReal _ hg fun n m σ x hx k ↦ ?_
  have hk : x.socialWelfare k ≤ n := by
    calc x.socialWelfare k ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ utility_le_one x i k
      _ = n := by simp
  set S := x.socialWelfare (goodRule n m σ)
  have hS := x.socialWelfare_nonneg (goodRule n m σ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero] at hk; exact hk.trans (mul_nonneg hg hS)
  have hgood : IsGood σ (goodRule n m σ) := by
    have h := exists_isGood hn σ
    simp only [goodRule, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hw := welfare_of_chainCount hd (by omega) σ x hx (goodRule n m σ) (hgood d hd)
  rw [hcast] at hw
  set r := Real.sqrt (4 * (d : ℝ) - 3)
  have e : (4 / 3 : ℝ) * d * (1 + r) * L * (3 / (4 * d) * (2 / (1 + r))) = 2 * L := by
    field_simp
  have : (4 / 3 : ℝ) * d * (1 + r) * L * (3 / (4 * d) * (2 / (1 + r)) * n) ≤
      (4 / 3 : ℝ) * d * (1 + r) * L * (2 * L * S) :=
    mul_le_mul_of_nonneg_left hw hg
  rw [← mul_assoc, e] at this
  have h3 : (0 : ℝ) < 2 * L := by linarith
  have e2 : (4 / 3 : ℝ) * d * (1 + r) * L * (2 * L * S) =
      2 * L * ((4 / 3 : ℝ) * d * (1 + r) * L * S) := by ring
  rw [e2] at this
  exact hk.trans (le_of_mul_le_mul_left this h3)

end LinearDistortion
