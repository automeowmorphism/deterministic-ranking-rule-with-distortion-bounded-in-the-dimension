module

public import LinearDistortion.Basic

@[expose] public section

noncomputable section

/-! The Copeland rule: pick a candidate beating the most others by a strict majority. -/

namespace LinearDistortion

variable {n M : ℕ}

/-- The voters ranking `a` above `b`. -/
def above (σ : Profile n M) (a b : Fin M) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ σ i a < σ i b

/-- A strict majority ranks `a` above `b`. -/
def Beats (σ : Profile n M) (a b : Fin M) : Prop := n < 2 * (above σ a b).card

open Classical in
/-- The number of candidates that `a` beats. -/
def copelandScore (σ : Profile n M) (a : Fin M) : ℕ :=
  (Finset.univ.filter fun b ↦ Beats σ a b).card

/-- A candidate with the largest Copeland score. -/
def copeland : Rule := fun _ _ σ ↦ Classical.choose (Finite.exists_max (copelandScore σ))

lemma copelandScore_le (n m : ℕ) (σ : Profile n (m + 1)) (b : Fin (m + 1)) :
    copelandScore σ b ≤ copelandScore σ (copeland n m σ) :=
  Classical.choose_spec (Finite.exists_max (copelandScore σ)) b

lemma not_beats_and_beats (σ : Profile n M) (a b : Fin M) : ¬ (Beats σ a b ∧ Beats σ b a) := by
  rintro ⟨h1, h2⟩
  have hd : Disjoint (above σ a b) (above σ b a) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [above, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact lt_asymm hi hi'
  have := Finset.card_union_of_disjoint hd
  have := Finset.card_le_univ (above σ a b ∪ above σ b a)
  simp only [Fintype.card_fin] at this
  unfold Beats at h1 h2
  omega

/-- If a strict majority of voters `P` ranks candidates by a score `g`, the Copeland
winner maximizes `g`. -/
lemma copeland_maximizes (m : ℕ) (σ : Profile n (m + 1)) (g : Fin (m + 1) → ℝ)
    (P : Finset (Fin n)) (hP : n < 2 * P.card)
    (hg : ∀ i ∈ P, ∀ a b, g b < g a → σ i a < σ i b) (k : Fin (m + 1)) :
    g k ≤ g (copeland n m σ) := by
  set j := copeland n m σ
  by_contra hlt
  replace hlt := not_le.1 hlt
  obtain ⟨k0, hk0⟩ := Finite.exists_max g
  have hjk : g j < g k0 := lt_of_lt_of_le hlt (hk0 k)
  have hPbeats : ∀ a b, g b < g a → Beats σ a b := by
    intro a b hab
    have : P ⊆ above σ a b := fun i hi ↦ by
      simp only [above, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hg i hi a b hab
    unfold Beats
    have := Finset.card_le_card this
    omega
  classical
  have hsub : (Finset.univ.filter fun b ↦ Beats σ j b) ⊂
      (Finset.univ.filter fun b ↦ Beats σ k0 b) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j, ?_, ?_⟩
      · simpa using hPbeats k0 j hjk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        unfold Beats above at h
        simp at h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases (hk0 b).lt_or_eq with hb' | hb'
      · exact hPbeats k0 b hb'
      · exact absurd ⟨hb, hPbeats b j (hb' ▸ hjk)⟩ (not_beats_and_beats σ j b)
  have h1 := Finset.card_lt_card hsub
  have h2 := copelandScore_le n m σ k0
  unfold copelandScore at h2
  exact absurd (lt_of_lt_of_le h1 (by convert h2)) (lt_irrefl _)

end LinearDistortion
