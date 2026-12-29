module

public import Mathlib

@[expose] public section

noncomputable section

/-! The two geometric lemmas behind the upper bound, for vectors with nonnegative entries
summing to one. Throughout, `τ = 3 / (4 d)` and `β = 2 / (1 + √(4 d - 3))`. -/

namespace LinearDistortion

/-- If `⟨v, v⟩ ≤ ⟨v, p⟩`, then `p` puts mass at least `β` on the coordinates where
`v ≥ 3 / (4 d)`. -/
theorem mass_on_large_coords {d : ℕ} (hd : 1 ≤ d) (v p : Fin d → ℝ)
    (hv1 : ∑ ℓ, v ℓ = 1) (hp0 : ∀ ℓ, 0 ≤ p ℓ) (hp1 : ∑ ℓ, p ℓ = 1)
    (hvp : ∑ ℓ, v ℓ * v ℓ ≤ ∑ ℓ, v ℓ * p ℓ) :
    2 / (1 + Real.sqrt (4 * d - 3)) ≤
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ 3 / (4 * d) ≤ v ℓ), p ℓ := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h, hh⟩ := Finite.exists_max v
  set τ : ℝ := 3 / (4 * d)
  set A := Finset.univ.filter (fun ℓ ↦ τ ≤ v ℓ)
  set b := ∑ ℓ ∈ A, p ℓ
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun ℓ _ ↦ hp0 ℓ
  have hcompl : ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ¬ τ ≤ v ℓ), p ℓ = 1 - b := by
    rw [← hp1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ ↦ τ ≤ v ℓ)]; ring
  -- the upper bound (19)
  have h19 : ∑ ℓ, v ℓ * p ℓ ≤ v h * b + τ * (1 - b) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ ↦ τ ≤ v ℓ), ← hcompl,
      Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun ℓ _ ↦ ?_) (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    · exact mul_le_mul_of_nonneg_right (hh ℓ) (hp0 ℓ)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hℓ
      exact mul_le_mul_of_nonneg_right hℓ.le (hp0 ℓ)
  -- the lower bound, comparing `v` with `q = b e_h + (1 - b) z`
  set q : Fin d → ℝ := fun ℓ ↦ (if ℓ = h then b else 0) + (1 - b) / d
  have hpt : ∀ ℓ, v ℓ * (q ℓ - v ℓ) ≤ (q ℓ - 1 / d) ^ 2 / 4 + (q ℓ - v ℓ) / d := by
    intro ℓ
    have := sq_nonneg (v ℓ - (q ℓ + 1 / d) / 2)
    have e : v ℓ * (q ℓ - v ℓ) - (q ℓ - v ℓ) / d =
        (q ℓ - 1 / d) ^ 2 / 4 - (v ℓ - (q ℓ + 1 / d) / 2) ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) ↦ hpt ℓ
  have hq1 : ∑ ℓ, q ℓ = 1 := by
    simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hvq : ∑ ℓ, v ℓ * q ℓ = b * v h + (1 - b) / d := by
    simp only [q, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_mul, hv1]
    ring
  have hqq : ∑ ℓ, (q ℓ - 1 / d) ^ 2 = b ^ 2 * (1 - 1 / d) := by
    have : ∀ ℓ, (q ℓ - 1 / d) ^ 2 =
        (if ℓ = h then b ^ 2 * (1 - 2 / d) else 0) + b ^ 2 / d ^ 2 := by
      intro ℓ; simp only [q]; split_ifs <;> field_simp <;> ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    hvq, hq1, hv1] at hsum
  rw [hqq] at hsum
  -- combine: 1 - b ≤ b² (d - 1)
  have hkey : 1 - b ≤ b ^ 2 * (d - 1) := by
    have h1 : (1 - b) * (1 / d - τ) ≤ b ^ 2 * (1 - 1 / d) / 4 := by
      have := hvp.trans h19
      have e : (1 - b) * (1 / d - τ) = (1 - b) / d - τ * (1 - b) := by ring
      have e' : ((1 : ℝ) - 1) / d = 0 := by simp
      rw [e'] at hsum
      linarith
    have : 1 / d - τ = 1 / (4 * d) := by simp only [τ]; field_simp; ring
    rw [this] at h1
    have h2 : (1 - b) * (1 / (4 * d)) * (4 * d) ≤ b ^ 2 * (1 - 1 / d) / 4 * (4 * d) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e1 : (1 - b) * (1 / (4 * d)) * (4 * d) = 1 - b := by field_simp
    have e2 : b ^ 2 * (1 - 1 / d) / 4 * (4 * d) = b ^ 2 * (d - 1) := by field_simp
    linarith
  -- solve the quadratic
  set s := Real.sqrt (4 * d - 3)
  have hs1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hss : s ^ 2 = 4 * d - 3 := Real.sq_sqrt (by linarith)
  rw [div_le_iff₀ (by linarith)]
  by_contra hlt
  push Not at hlt
  set u := b * (1 + s)
  have hu0 : 0 ≤ u := by positivity
  have e : 4 * (1 - b) * (1 + s) ^ 2 ≤ 4 * b ^ 2 * (d - 1) * (1 + s) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ 4 * (1 + s) ^ 2)
    linarith
  have e2 : 4 * b ^ 2 * (d - 1) * (1 + s) ^ 2 = u ^ 2 * (s - 1) * (s + 1) := by
    have : 4 * ((d : ℝ) - 1) = (s - 1) * (s + 1) := by nlinarith
    simp only [u]; nlinarith
  have e3 : 4 * (1 - b) * (1 + s) ^ 2 = 4 * (1 + s) * ((1 + s) - u) := by simp only [u]; ring
  rw [e2, e3] at e
  have e4 : 4 * ((1 + s) - u) ≤ u ^ 2 * (s - 1) := by
    have hpos : 0 < 1 + s := by linarith
    have : (1 + s) * (4 * ((1 + s) - u)) ≤ (1 + s) * (u ^ 2 * (s - 1)) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  have hu2 : u ^ 2 < 4 := by nlinarith
  nlinarith

lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

/-- A chain of length `d` gives total utility at least `τ β`: each member must use a new
coordinate, so the members together cover all coordinates. -/
theorem chain_welfare {d : ℕ} (τ β : ℝ) (hτ : 0 < τ) (hβ : β ≤ 1)
    (A : Fin d → Finset (Fin d)) (P : Fin d → Fin d → ℝ) (c w : Fin d → ℝ)
    (hP0 : ∀ b ℓ, 0 ≤ P b ℓ) (hc0 : ∀ ℓ, 0 ≤ c ℓ) (hc1 : ∑ ℓ, c ℓ = 1) (hw0 : ∀ a, 0 ≤ w a)
    (hA : ∀ a, β ≤ ∑ ℓ ∈ A a, P a ℓ) (hw : ∀ a b, a < b → τ * ∑ ℓ ∈ A a, P b ℓ ≤ w a)
    (hwc : ∀ a, τ * ∑ ℓ ∈ A a, c ℓ ≤ w a) :
    τ * β ≤ ∑ a, w a := by
  by_contra hlt
  push Not at hlt
  classical
  let B : ℕ → Finset (Fin d) := fun b ↦ (Finset.univ.filter fun a : Fin d ↦ a.val < b).biUnion A
  have hgrow : ∀ b, b ≤ d → b ≤ (B b).card := by
    intro b
    induction b with
    | zero => intro _; exact Nat.zero_le _
    | succ b ih =>
      intro hb
      set a0 : Fin d := ⟨b, hb⟩
      have hB : B (b + 1) = B b ∪ A a0 := by
        ext ℓ
        simp only [B, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · rintro ⟨a, ha, hℓ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
          · exact Or.inl ⟨a, ha, hℓ⟩
          · right; have : a = a0 := Fin.ext ha; rwa [← this]
        · rintro (⟨a, ha, hℓ⟩ | hℓ)
          · exact ⟨a, by omega, hℓ⟩
          · exact ⟨a0, by simp [a0], hℓ⟩
      have hnot : ¬ A a0 ⊆ B b := by
        intro hsub
        have h1 : ∑ ℓ ∈ A a0, P a0 ℓ ≤ ∑ ℓ ∈ B b, P a0 ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ℓ _ _ ↦ hP0 a0 ℓ)
        have h2 : ∑ ℓ ∈ B b, P a0 ℓ ≤
            ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.val < b), ∑ ℓ ∈ A a, P a0 ℓ :=
          sum_biUnion_le _ _ _ (hP0 a0)
        have h3 : τ * ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.val < b),
            ∑ ℓ ∈ A a, P a0 ℓ ≤ ∑ a, w a := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum fun a ha ↦ hw a a0 ?_) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact Fin.lt_def.2 ha
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a _ _ ↦ hw0 a)
        have := hA a0
        nlinarith
      rw [hB]
      have : B b ⊂ B b ∪ A a0 := by
        rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
        obtain ⟨ℓ, hℓ, hℓ'⟩ := Finset.not_subset.1 hnot
        exact ⟨ℓ, Finset.mem_union_right _ hℓ, hℓ'⟩
      have := Finset.card_lt_card this
      have := ih (by omega)
      omega
  have hall : B d = Finset.univ := Finset.eq_univ_of_card _ (by
    have := hgrow d le_rfl
    have := Finset.card_le_univ (B d)
    simp only [Fintype.card_fin] at this ⊢
    omega)
  have h1 : ∑ ℓ ∈ B d, c ℓ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.val < d),
      ∑ ℓ ∈ A a, c ℓ := sum_biUnion_le _ _ _ hc0
  rw [hall, hc1] at h1
  have h2 : τ * ∑ a ∈ Finset.univ.filter (fun a : Fin d ↦ a.val < d), ∑ ℓ ∈ A a, c ℓ ≤
      ∑ a, w a := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun a _ ↦ hwc a)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ ↦ hw0 a))
  nlinarith

end LinearDistortion
