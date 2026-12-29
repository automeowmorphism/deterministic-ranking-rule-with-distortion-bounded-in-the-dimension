module

public import LinearDistortion.Basic
public import LinearDistortion.Chains
public import LinearDistortion.Geometry

@[expose] public section

noncomputable section

/-! The upper bound. Draw `2 ^ d - 1` voters with replacement; the rule picks a candidate
maximizing the number of draws that contain a chain of length `d` for it. -/

namespace LinearDistortion

open scoped ENNReal

variable {d n m : ℕ}

/-- Voter `v`'s favorite candidate. -/
def favorite (σ : Profile n (m + 1)) (v : Fin n) : Fin (m + 1) := (σ v).symm 0

/-- The rank voter `v` gives candidate `c`, as a number. -/
def rank (σ : Profile n (m + 1)) (v : Fin n) (c : Fin (m + 1)) : ℕ := (σ v c).val

open Classical in
/-- The number of draws of `2 ^ d - 1` voters that contain a chain of length `d` for `j`. -/
def chainScore (d : ℕ) (σ : Profile n (m + 1)) (j : Fin (m + 1)) : ℕ :=
  (Finset.univ.filter fun τ : Fin (2 ^ d - 1) → Fin n ↦
    HasChain (rank σ) (favorite σ) τ j Finset.univ d).card

/-- The chain rule: a candidate with the largest chain score. -/
def chainRule (d : ℕ) : Rule :=
  fun _ _ σ ↦ Classical.choose (Finite.exists_max (chainScore d σ))

lemma chainScore_le (σ : Profile n (m + 1)) (b : Fin (m + 1)) :
    chainScore d σ b ≤ chainScore d σ (chainRule d n m σ) :=
  Classical.choose_spec (Finite.exists_max (chainScore d σ)) b

lemma threshold_mul_mass_le {d : ℕ} {τ₀ : ℝ} (v p : Fin d → ℝ) (hv : ∀ ℓ, 0 ≤ v ℓ)
    (hp : ∀ ℓ, 0 ≤ p ℓ) :
    τ₀ * ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ τ₀ ≤ v ℓ), p ℓ ≤ ∑ ℓ, v ℓ * p ℓ := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ℓ _ _ ↦ mul_nonneg (hv ℓ) (hp ℓ)))
  exact mul_le_mul_of_nonneg_right (Finset.mem_filter.1 hℓ).2 (hp ℓ)

/-! ### Geometry of one realization -/

section Geometry

variable (x : Instance d n (m + 1)) (σ : Profile n (m + 1)) (hx : x.Realizes σ)
include hx

/-- Ranking `j` at least as high as `c` means at least as much utility. -/
lemma utility_le_of_rank_le {v : Fin n} {j c : Fin (m + 1)} (h : rank σ v j ≤ rank σ v c) :
    x.utility v c ≤ x.utility v j := by
  rcases (show σ v j ≤ σ v c from h).lt_or_eq with h | h
  · exact hx v j c h
  · rw [(σ v).injective h]

/-- A voter likes their favorite at least as much as their own position. -/
lemma sq_le_utility_favorite (v : Fin n) :
    ∑ ℓ, (x.voter v).weights ℓ * (x.voter v).weights ℓ ≤ x.utility v (favorite σ v) := by
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun NNReal).1 (x.expressive v)
  have hcoord : ∀ ℓ, (x.voter v).weights ℓ = ∑ j, (μ j : ℝ) * (x.candidate j).weights ℓ := by
    intro ℓ
    have := congrFun hμ ℓ
    simp only [Finset.sum_apply] at this
    exact this.symm
  have hsum : ∑ j, (μ j : ℝ) = 1 := by
    have h1 := (x.voter v).total_of_fintype
    simp only [hcoord] at h1
    rw [Finset.sum_comm] at h1
    simpa [← Finset.mul_sum, (x.candidate _).total_of_fintype] using h1
  have hfav : ∀ j, x.utility v j ≤ x.utility v (favorite σ v) := fun j ↦
    utility_le_of_rank_le x σ hx (by simp [rank, favorite])
  calc ∑ ℓ, (x.voter v).weights ℓ * (x.voter v).weights ℓ
      = ∑ j, (μ j : ℝ) * x.utility v j := by
        simp only [Instance.utility, dotProduct]
        conv_lhs => enter [2, ℓ, 2]; rw [hcoord ℓ]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
    _ ≤ ∑ j, (μ j : ℝ) * x.utility v (favorite σ v) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hfav j) (μ j).2
    _ = x.utility v (favorite σ v) := by rw [← Finset.sum_mul, hsum, one_mul]

omit hx in
lemma utility_le_one (v : Fin n) (j : Fin (m + 1)) : x.utility v j ≤ 1 := by
  calc x.utility v j = ∑ ℓ, (x.voter v).weights ℓ * (x.candidate j).weights ℓ := rfl
    _ ≤ ∑ ℓ, (x.voter v).weights ℓ := Finset.sum_le_sum fun ℓ _ ↦ by
        have h1 : (x.candidate j).weights ℓ ≤ 1 := by
          rw [← (x.candidate j).total_of_fintype]
          exact Finset.single_le_sum (fun s _ ↦ (x.candidate j).nonneg s) (Finset.mem_univ ℓ)
        have h0 : 0 ≤ (x.voter v).weights ℓ := Convexity.StdSimplex.weights_nonneg ℓ
        nlinarith
    _ = 1 := (x.voter v).total_of_fintype

/-- A chain of length `d` for `j` gives these `d` voters total utility at least `τ β`. -/
lemma chain_utility (hd : 1 ≤ d) {s : ℕ} (τ : Fin s → Fin n) (j : Fin (m + 1))
    (h : HasChain (rank σ) (favorite σ) τ j Finset.univ d) :
    3 / (4 * d) * (2 / (1 + Real.sqrt (4 * d - 3))) ≤ ∑ a, x.utility (τ a) j := by
  obtain ⟨c, hc, -, hp⟩ := h
  set w : Fin d → Fin n := fun a ↦ τ (c a)
  have hτ : (0 : ℝ) < 3 / (4 * d) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hβ : 2 / (1 + Real.sqrt (4 * d - 3)) ≤ 1 := by
    have : (1 : ℝ) ≤ Real.sqrt (4 * d - 3) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_one (by linarith)]; linarith
  have nn : ∀ (q : Convexity.StdSimplex ℝ (Fin d)) ℓ, 0 ≤ q.weights ℓ :=
    fun q ℓ ↦ Convexity.StdSimplex.weights_nonneg ℓ
  have key := chain_welfare (3 / (4 * d)) _ hτ hβ
    (fun a ↦ Finset.univ.filter fun ℓ ↦ 3 / (4 * d) ≤ (x.voter (w a)).weights ℓ)
    (fun b ℓ ↦ (x.candidate (favorite σ (w b))).weights ℓ) (fun ℓ ↦ (x.candidate j).weights ℓ)
    (fun a ↦ x.utility (w a) j)
    (fun b ↦ nn _) (nn _)
    (x.candidate j).total_of_fintype (fun a ↦ x.utility_nonneg _ _)
    (fun a ↦ mass_on_large_coords hd _ _ (x.voter (w a)).total_of_fintype
      (nn _) (x.candidate _).total_of_fintype
      (sq_le_utility_favorite x σ hx (w a)))
    (fun a b hab ↦ le_trans (threshold_mul_mass_le _ _
        (nn _) (nn _))
      (utility_le_of_rank_le x σ hx (hp a b hab)))
    (fun a ↦ threshold_mul_mass_le _ _
        (nn _) (nn _))
  refine key.trans ?_
  classical
  calc ∑ a, x.utility (w a) j = ∑ i ∈ Finset.univ.image c, x.utility (τ i) j := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hc h)]
    _ ≤ ∑ i, x.utility (τ i) j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ ↦ x.utility_nonneg _ _)

end Geometry

/-! ### Counting draws -/

lemma sum_apply_draw (s : ℕ) (f : Fin n → ℝ) (a : Fin (s + 1)) :
    ∑ τ : Fin (s + 1) → Fin n, f (τ a) = n ^ s * ∑ i, f i := by
  rw [← (Fin.insertNthEquiv (fun _ ↦ Fin n) a).sum_comp]
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.mul_sum]; push_cast; ring_nf

lemma sum_draws (s : ℕ) (hs : 1 ≤ s) (f : Fin n → ℝ) :
    ∑ τ : Fin s → Fin n, ∑ a, f (τ a) = s * n ^ (s - 1) * ∑ i, f i := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Finset.sum_comm]
  simp only [sum_apply_draw s' f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast; ring

lemma card_filter_draw {s : ℕ} (p : Fin (s + 1)) (Q : Fin n → (Fin s → Fin n) → Prop)
    [DecidablePred fun X : Fin (s + 1) → Fin n ↦ Q (X p) (p.removeNth X)]
    [∀ i, DecidablePred (Q i)] :
    (Finset.univ.filter fun X : Fin (s + 1) → Fin n ↦ Q (X p) (p.removeNth X)).card =
      ∑ i, (Finset.univ.filter (Q i)).card := by
  rw [Finset.card_filter, ← (Fin.insertNthEquiv (fun _ ↦ Fin n) p).sum_comp]
  simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth, Fintype.sum_prod_type, Finset.card_filter]

variable {V C : Type*} {rk : V → C → ℕ} {top : V → C} in
lemma hasChain_erase_iff {s r : ℕ} (X : Fin (s + 1) → V) (p : Fin (s + 1)) (j : C) :
    HasChain rk top X j (Finset.univ.erase p) r ↔
      HasChain rk top (p.removeNth X) j Finset.univ r := by
  constructor
  · rintro ⟨c, hc, hT, hp⟩
    have hne : ∀ a, c a ≠ p := fun a ↦ Finset.ne_of_mem_erase (hT a)
    choose c' hc' using fun a ↦ Fin.exists_succAbove_eq (hne a)
    refine ⟨c', fun a b h ↦ hc (by rw [← hc' a, ← hc' b, h]), fun a ↦ Finset.mem_univ _, ?_⟩
    intro a b hab
    simpa only [Fin.removeNth, hc'] using hp a b hab
  · rintro ⟨c, hc, -, hp⟩
    refine ⟨p.succAbove ∘ c, (Fin.succAbove_right_injective).comp hc,
      fun a ↦ Finset.mem_erase.2 ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩, ?_⟩
    intro a b hab
    simpa only [Fin.removeNth, Function.comp_apply] using hp a b hab

/-- Half of all draws of `2 ^ d` voters, counted with the first drawn voter, contain a chain
of length `d` for that voter's favorite. -/
lemma pow_le_two_mul_sum_chainScore (hd : 1 ≤ d) (σ : Profile n (m + 1)) :
    n ^ (2 ^ d - 1 + 1) ≤ 2 * ∑ i, chainScore d σ (favorite σ i) := by
  classical
  set s := 2 ^ d - 1
  have hs : s + 1 = 2 ^ d := Nat.sub_add_cancel Nat.one_le_two_pow
  have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  set P : (Fin (s + 1) → Fin n) → Fin (s + 1) → Prop := fun X p ↦
    HasChain (rank σ) (favorite σ) X (favorite σ (X p)) (Finset.univ.erase p) d
  -- every draw has at least `2 ^ (d - 1)` good positions
  have hA : ∀ X : Fin (s + 1) → Fin n, 2 ^ (d - 1) ≤ (Finset.univ.filter (P X)).card := by
    intro X
    have hshort := card_short_le (rk := rank σ) (top := favorite σ) (X := X) Finset.univ d hd
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun p ↦ longest (rank σ) (favorite σ) X Finset.univ p < d)
    have hsub : (Finset.univ.filter fun p ↦
        ¬ longest (rank σ) (favorite σ) X Finset.univ p < d) ⊆ Finset.univ.filter (P X) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp ⊢
      exact (hasChain_longest Finset.univ p).of_le hp
    have := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hsplit
    omega
  -- count pairs (draw, position) both ways
  have hsum : n ^ (s + 1) * 2 ^ (d - 1) ≤
      ∑ X : Fin (s + 1) → Fin n, (Finset.univ.filter (P X)).card := by
    have := Finset.sum_le_sum fun X (_ : X ∈ Finset.univ) ↦ hA X
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, mul_comm] using this
  have hswap : ∑ X : Fin (s + 1) → Fin n, (Finset.univ.filter (P X)).card =
      ∑ p, (Finset.univ.filter fun X ↦ P X p).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hp : ∀ p, (Finset.univ.filter fun X ↦ P X p).card =
      ∑ i, chainScore d σ (favorite σ i) := by
    intro p
    have : (Finset.univ.filter fun X ↦ P X p) = Finset.univ.filter fun X : Fin (s + 1) → Fin n ↦
        HasChain (rank σ) (favorite σ) (p.removeNth X) (favorite σ (X p)) Finset.univ d := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hasChain_erase_iff]
    rw [this, card_filter_draw p (fun i τ ↦ HasChain (rank σ) (favorite σ) τ (favorite σ i)
      Finset.univ d)]
    rfl
  rw [hswap, Finset.sum_congr rfl fun p _ ↦ hp p, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  have e : (s + 1) * ∑ i, chainScore d σ (favorite σ i) =
      2 ^ (d - 1) * (2 * ∑ i, chainScore d σ (favorite σ i)) := by rw [hs, h2]; ring
  rw [e, mul_comm] at hsum
  have this := hsum
  exact Nat.le_of_mul_le_mul_left this (by positivity)

/-- The chain rule's winner has welfare at least `τ β n / (2 s)`, with `s = 2 ^ d - 1`. -/
lemma welfare_chainRule (hd : 1 ≤ d) (σ : Profile n (m + 1)) (x : Instance d n (m + 1))
    (hx : x.Realizes σ) :
    3 / (4 * d) * (2 / (1 + Real.sqrt (4 * d - 3))) * n ≤
      2 * (2 ^ d - 1 : ℕ) * x.socialWelfare (chainRule d n m σ) := by
  classical
  set j := chainRule d n m σ
  set s := 2 ^ d - 1
  set κ : ℝ := 3 / (4 * d) * (2 / (1 + Real.sqrt (4 * d - 3)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero]
    exact mul_nonneg (by positivity) (x.socialWelfare_nonneg _)
  have hs1 : 1 ≤ s := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  -- the score of the winner is at least `n ^ s / 2`
  have hscore : n ^ s ≤ 2 * chainScore d σ j := by
    have h1 := pow_le_two_mul_sum_chainScore hd σ
    have h2 : ∑ i, chainScore d σ (favorite σ i) ≤ n * chainScore d σ j := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ chainScore_le (d := d) σ
        (favorite σ i)
      simpa using this
    have : n * n ^ s ≤ n * (2 * chainScore d σ j) := by
      rw [← pow_succ']; nlinarith
    exact Nat.le_of_mul_le_mul_left this hn
  -- sum the utilities of drawn voters over all draws
  have hdraws : (s : ℝ) * n ^ s' * x.socialWelfare j =
      ∑ τ : Fin s → Fin n, ∑ a, x.utility (τ a) j := by
    rw [sum_draws s hs1 (fun i ↦ x.utility i j), hs', Nat.add_sub_cancel]
    rfl
  have hchain : κ * chainScore d σ j ≤ ∑ τ : Fin s → Fin n, ∑ a, x.utility (τ a) j := by
    unfold chainScore
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun τ hτ ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ ↦ Finset.sum_nonneg fun a _ ↦ x.utility_nonneg _ _))
    rw [Nat.cast_one, mul_one]
    exact chain_utility x σ hx hd τ j (Finset.mem_filter.1 hτ).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscore' : (n : ℝ) ^ s ≤ 2 * chainScore d σ j := by exact_mod_cast hscore
  have hκ : 0 ≤ κ := by positivity
  have key : κ * n ^ s ≤ 2 * (s * n ^ s' * x.socialWelfare j) := by
    rw [hdraws]; nlinarith
  rw [hs', pow_succ] at key
  have hpos : (0 : ℝ) < n ^ s' := by positivity
  have : (κ * n) * n ^ s' ≤ (2 * (s' + 1 : ℕ) * x.socialWelfare j) * n ^ s' := by
    push_cast at key ⊢; nlinarith
  have := le_of_mul_le_mul_right this hpos
  rw [hs']; exact this

/-- The chain rule has distortion at most `(4/3) d (1 + √(4d - 3)) (2^d - 1)`. -/
theorem distortion_chainRule_le (hd : 1 ≤ d) :
    distortion d (chainRule d) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (d : ℝ) * (1 + Real.sqrt (4 * (d : ℝ) - 3)) *
        ((2 : ℝ) ^ d - 1)) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : 0 ≤ Real.sqrt (4 * (d : ℝ) - 3) := Real.sqrt_nonneg _
  have h2 : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hg : (0 : ℝ) ≤ (4 / 3 : ℝ) * d * (1 + Real.sqrt (4 * (d : ℝ) - 3)) * (2 ^ d - 1) :=
    mul_nonneg (by positivity) (by linarith)
  refine distortion_le_ofReal _ hg fun n m σ x hx k ↦ ?_
  have hw := welfare_chainRule hd σ x hx
  have hk : x.socialWelfare k ≤ n := by
    calc x.socialWelfare k ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ utility_le_one x i k
      _ = n := by simp
  have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = 2 ^ d - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl
  rw [hcast] at hw
  set S := x.socialWelfare (chainRule d n m σ)
  set r := Real.sqrt (4 * (d : ℝ) - 3)
  have e : (4 / 3 : ℝ) * d * (1 + r) * (2 ^ d - 1) * (3 / (4 * d) * (2 / (1 + r))) =
      2 * (2 ^ d - 1) := by
    field_simp
  have hS := x.socialWelfare_nonneg (chainRule d n m σ)
  have : (4 / 3 : ℝ) * d * (1 + r) * (2 ^ d - 1) * (3 / (4 * d) * (2 / (1 + r)) * n) ≤
      (4 / 3 : ℝ) * d * (1 + r) * (2 ^ d - 1) * (2 * (2 ^ d - 1) * S) :=
    mul_le_mul_of_nonneg_left hw hg
  rw [← mul_assoc, e] at this
  have h3 : (0 : ℝ) < 2 * (2 ^ d - 1) := by linarith
  have e2 : (4 / 3 : ℝ) * d * (1 + r) * (2 ^ d - 1) * (2 * (2 ^ d - 1) * S) =
      2 * (2 ^ d - 1) * ((4 / 3 : ℝ) * d * (1 + r) * (2 ^ d - 1) * S) := by ring
  rw [e2] at this
  exact hk.trans (le_of_mul_le_mul_left this h3)

end LinearDistortion
