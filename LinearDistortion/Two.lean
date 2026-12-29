module

public import LinearDistortion.Copeland
public import LinearDistortion.LowerBound

@[expose] public section

noncomputable section

/-! Dimension two: the Copeland rule has distortion at most three, and this is optimal.

Write `t i` for the first coordinate of voter `i` and `a j` for that of candidate `j`.
Then the welfare of `j` is `A + a j * B` with `A = ∑ (1 - t i)` and `B = ∑ (2 t i - 1)`.
If `|B| ≤ n / 2`, every welfare lies between `n / 4` and `3 n / 4`. Otherwise a strict
majority of voters ranks candidates by `a` (or by `-a`), and Copeland picks the best one. -/

namespace LinearDistortion

open scoped ENNReal

variable {n m : ℕ}

lemma utility_two (x : Instance 2 n m) (i : Fin n) (j : Fin m) :
    x.utility i j = (1 - (x.voter i).weights 0) +
      (x.candidate j).weights 0 * (2 * (x.voter i).weights 0 - 1) := by
  have hv := Convexity.StdSimplex.total_fin_two (x.voter i)
  have hc := Convexity.StdSimplex.total_fin_two (x.candidate j)
  simp only [Instance.utility, dotProduct, Fin.sum_univ_two]
  rw [show (x.voter i).weights 1 = 1 - (x.voter i).weights 0 by linarith,
    show (x.candidate j).weights 1 = 1 - (x.candidate j).weights 0 by linarith]
  ring

lemma welfare_two (x : Instance 2 n m) (j : Fin m) :
    x.socialWelfare j = (∑ i, (1 - (x.voter i).weights 0)) +
      (x.candidate j).weights 0 * ∑ i, (2 * (x.voter i).weights 0 - 1) := by
  simp only [Instance.socialWelfare, utility_two, Finset.sum_add_distrib, Finset.mul_sum]

lemma weight_le_one {d : ℕ} (w : Convexity.StdSimplex ℝ (Fin d)) (t : Fin d) :
    w.weights t ≤ 1 := by
  have h := w.total_of_fintype
  rw [← h]
  exact Finset.single_le_sum (fun s _ ↦ w.nonneg s) (Finset.mem_univ t)

/-- If voter `i` cares more about the first coordinate, it ranks candidates by it. -/
lemma ranks_by_first (x : Instance 2 n (m + 1)) (σ : Profile n (m + 1)) (hx : x.Realizes σ)
    (i : Fin n) (s : ℝ) (hs : 0 < s * (2 * (x.voter i).weights 0 - 1)) (a b : Fin (m + 1))
    (hab : s * (x.candidate b).weights 0 < s * (x.candidate a).weights 0) :
    σ i a < σ i b := by
  rcases lt_trichotomy (σ i a) (σ i b) with h | h | h
  · exact h
  · exact absurd (congrArg (x.candidate ·) ((σ i).injective h)) (by
      intro he; rw [he] at hab; exact lt_irrefl _ hab)
  · have := hx i b a h
    rw [utility_two, utility_two] at this
    have h1 : (2 * (x.voter i).weights 0 - 1) *
        ((x.candidate a).weights 0 - (x.candidate b).weights 0) ≤ 0 := by linarith
    have h2 := mul_pos hs (show 0 < s * ((x.candidate a).weights 0 - (x.candidate b).weights 0)
      by linarith)
    have h3 := mul_nonneg (sq_nonneg s) (neg_nonneg.2 h1)
    nlinarith

/-- In dimension two the Copeland rule loses at most a factor three. -/
lemma copeland_two (σ : Profile n (m + 1)) (x : Instance 2 n (m + 1)) (hx : x.Realizes σ)
    (k : Fin (m + 1)) : x.socialWelfare k ≤ 3 * x.socialWelfare (copeland n m σ) := by
  set j := copeland n m σ
  set t : Fin n → ℝ := fun i ↦ (x.voter i).weights 0
  set A := ∑ i, (1 - t i)
  set B := ∑ i, (2 * t i - 1)
  have hA : A = n - ∑ i, t i := by simp [A, Finset.sum_sub_distrib]
  have hB : B = 2 * ∑ i, t i - n := by simp [B, Finset.sum_sub_distrib, Finset.mul_sum]
  set ak := (x.candidate k).weights 0
  set aj := (x.candidate j).weights 0
  have hk : x.socialWelfare k = A + ak * B := welfare_two x k
  have hj : x.socialWelfare j = A + aj * B := welfare_two x j
  have ak0 : 0 ≤ ak := Convexity.StdSimplex.weights_nonneg 0
  have aj0 : 0 ≤ aj := Convexity.StdSimplex.weights_nonneg 0
  have ak1 := weight_le_one (x.candidate k) 0
  have aj1 := weight_le_one (x.candidate j) 0
  by_cases hbig : 2 * B ≤ n ∧ -(n : ℝ) ≤ 2 * B
  · rw [hk, hj]
    have e1 : 0 ≤ 3 * n / 4 - A := by linarith [hbig.1, hbig.2]
    have e2 : 0 ≤ 3 * n / 4 - (A + B) := by linarith [hbig.1, hbig.2]
    have e3 : 0 ≤ A - n / 4 := by linarith [hbig.1, hbig.2]
    have e4 : 0 ≤ A + B - n / 4 := by linarith [hbig.1, hbig.2]
    nlinarith [mul_nonneg (sub_nonneg.2 ak1) e1, mul_nonneg ak0 e2,
      mul_nonneg (sub_nonneg.2 aj1) e3, mul_nonneg aj0 e4]
  have hsw := x.socialWelfare_nonneg j
  rcases not_and_or.1 hbig with hpos | hneg
  · -- a strict majority cares more about the first coordinate
    push Not at hpos
    set P := Finset.univ.filter fun i ↦ 1 / 2 < t i
    have hT : ∑ i, t i ≤ ∑ i, (1 / 2 + 1 / 2 * if 1 / 2 < t i then 1 else 0) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := weight_le_one (x.voter i) 0
      split_ifs with h <;> simp only [t] at h ⊢ <;> linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hT
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hT
    have hP : n < 2 * P.card := by
      have : (n : ℝ) < 2 * P.card := by rw [hB] at hpos; linarith
      exact_mod_cast this
    have hmax := copeland_maximizes m σ (fun c ↦ (x.candidate c).weights 0) P hP (fun i hi a b hab ↦
      ranks_by_first x σ hx i 1 (by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, t] at hi; linarith) a b
        (by simpa using hab)) k
    rw [hk, hj] at *
    have : 0 ≤ B := by linarith
    nlinarith
  · -- a strict majority cares more about the second coordinate
    push Not at hneg
    set P := Finset.univ.filter fun i ↦ t i < 1 / 2
    have hT : ∑ i, (1 / 2 - 1 / 2 * if t i < 1 / 2 then 1 else 0) ≤ ∑ i, t i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have : 0 ≤ (x.voter i).weights 0 := Convexity.StdSimplex.weights_nonneg 0
      split_ifs with h <;> simp only [t] at h ⊢ <;> linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at hT
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hT
    have hP : n < 2 * P.card := by
      have : (n : ℝ) < 2 * P.card := by rw [hB] at hneg; linarith
      exact_mod_cast this
    have hmax := copeland_maximizes m σ (fun c ↦ -(x.candidate c).weights 0) P hP
      (fun i hi a b hab ↦ ranks_by_first x σ hx i (-1) (by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, t] at hi; linarith) a b
        (by simpa using hab)) k
    rw [hk, hj] at *
    have : B ≤ 0 := by linarith
    nlinarith

/-- In dimension two the least distortion of a ranking-only rule is exactly three. -/
theorem distortion_two :
    (∃ f : Rule, distortion 2 f ≤ 3) ∧ (∀ f : Rule, 3 ≤ distortion 2 f) := by
  refine ⟨⟨copeland, ?_⟩, fun f ↦ ?_⟩
  · have := distortion_le_ofReal (d := 2) copeland (by norm_num : (0 : ℝ) ≤ 3)
      (fun n m σ x hx k ↦ copeland_two σ x hx k)
    simpa using this
  · have := le_distortion 2 le_rfl f
    norm_num at this
    exact this

end LinearDistortion
