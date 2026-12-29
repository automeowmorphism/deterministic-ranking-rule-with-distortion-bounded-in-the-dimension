module

public import LinearDistortion.Basic
public import LinearDistortion.Bits

@[expose] public section

noncomputable section

/-! The lower bound `1 + d 2^(d-2)` for every ranking-only rule.

Voters and candidates are the numbers below `2 ^ k`, with `d = k + 1`. Voter `y` ranks
candidate `a` at position `a xor y`. Whatever candidate `x` a rule picks, put candidate `x` at
the last vertex and voter `x` at the centre; every other voter or candidate `c` sits at the
vertex given by the highest bit of `c xor x`. -/

namespace LinearDistortion

open scoped ENNReal

variable {k m : ℕ}

lemma xor_lt (hm : m + 1 = 2 ^ k) (a b : Fin (m + 1)) : a.val ^^^ b.val < m + 1 := by
  exact lt_of_lt_of_eq (Nat.xor_lt_two_pow (lt_of_lt_of_eq a.2 hm) (lt_of_lt_of_eq b.2 hm))
    hm.symm

/-- Voter `y` ranks candidate `a` at position `a xor y`. -/
def xorPerm (hm : m + 1 = 2 ^ k) (y : Fin (m + 1)) : Fin (m + 1) ≃ Fin (m + 1) :=
  Function.Involutive.toPerm (fun a ↦ ⟨a.val ^^^ y.val, xor_lt hm a y⟩)
    (fun a ↦ by ext; exact xor_xor_cancel _ _)

/-- The profile used for the lower bound. -/
def xorProfile (hm : m + 1 = 2 ^ k) : Profile (m + 1) (m + 1) := xorPerm hm

lemma xorProfile_apply (hm : m + 1 = 2 ^ k) (y a : Fin (m + 1)) :
    (xorProfile hm y a).val = a.val ^^^ y.val := rfl

lemma xor_ne_zero {x c : Fin (m + 1)} (h : c ≠ x) : c.val ^^^ x.val ≠ 0 := by
  intro h0; exact h (Fin.ext (eq_of_xor_eq_zero h0))

lemma log2_xor_lt (hm : m + 1 = 2 ^ k) {x c : Fin (m + 1)} (h : c ≠ x) :
    (c.val ^^^ x.val).log2 < k :=
  (Nat.log2_lt (xor_ne_zero h)).2 (hm ▸ xor_lt hm c x)

/-- The vertex of a candidate or voter `c` once the rule has picked `x`. -/
def vertex (hm : m + 1 = 2 ^ k) (x c : Fin (m + 1)) : Fin (k + 1) :=
  if h : c = x then Fin.last k else ⟨(c.val ^^^ x.val).log2, by
    have := log2_xor_lt hm h; omega⟩

lemma vertex_self (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) : vertex hm x x = Fin.last k := by
  simp [vertex]

lemma vertex_of_ne (hm : m + 1 = 2 ^ k) {x c : Fin (m + 1)} (h : c ≠ x) :
    (vertex hm x c).val = (c.val ^^^ x.val).log2 := by
  simp [vertex, h]

lemma vertex_ne_last (hm : m + 1 = 2 ^ k) {x c : Fin (m + 1)} (h : c ≠ x) :
    vertex hm x c ≠ Fin.last k := by
  intro he
  have h1 := vertex_of_ne hm h
  rw [he, Fin.val_last] at h1
  have := log2_xor_lt hm h; omega

/-- The centre of the simplex. -/
def centre (k : ℕ) : Convexity.StdSimplex ℝ (Fin (k + 1)) :=
  simplexOfFun (fun _ ↦ 1 / (k + 1)) (fun _ ↦ by positivity) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp)

/-- The candidate reached by flipping bit `t` of `x`, or `x` itself for the last vertex. -/
def atVertex (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) (t : Fin (k + 1)) : Fin (m + 1) :=
  if ht : t.val < k then ⟨x.val ^^^ 2 ^ t.val, lt_of_lt_of_eq (Nat.xor_lt_two_pow
    (lt_of_lt_of_eq x.2 hm) (Nat.pow_lt_pow_right (by norm_num) ht)) hm.symm⟩
  else x

lemma atVertex_val (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) {t : Fin (k + 1)} (ht : t.val < k) :
    (atVertex hm x t).val = x.val ^^^ 2 ^ t.val := by
  simp [atVertex, ht]

lemma vertex_atVertex (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) (t : Fin (k + 1)) :
    vertex hm x (atVertex hm x t) = t := by
  by_cases ht : t.val < k
  · have hv := atVertex_val hm x ht
    have h2 : (atVertex hm x t).val ^^^ x.val = 2 ^ t.val := by
      rw [hv, Nat.xor_comm x.val, xor_xor_cancel]
    have hne : atVertex hm x t ≠ x := by
      intro h
      rw [h, Nat.xor_self] at h2
      exact (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) h2.symm
    ext
    rw [vertex_of_ne hm hne, h2, Nat.log2_two_pow]
  · have : atVertex hm x t = x := by simp [atVertex, ht]
    rw [this, vertex_self]; ext; simp; omega

/-- The realization that makes the chosen candidate `x` bad. -/
def badInstance (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) : Instance (k + 1) (m + 1) (m + 1) where
  candidate c := Convexity.StdSimplex.single (vertex hm x c)
  voter v := if v = x then centre k else Convexity.StdSimplex.single (vertex hm x v)
  expressive v := by
    by_cases hv : v = x
    · simp only [hv, ite_true, centre, coe_simplexOfFun]
      have : (fun _ : Fin (k + 1) ↦ (1 / (k + 1 : ℝ))) =
          ∑ t : Fin (k + 1), (1 / (k + 1 : ℝ)) • (Pi.single t 1 : Fin (k + 1) → ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      refine Submodule.sum_mem _ fun t _ ↦ ?_
      have hmem : (Pi.single t 1 : Fin (k + 1) → ℝ) ∈ PointedCone.hull ℝ
          (Set.range fun j ↦ ⇑(Convexity.StdSimplex.single (R := ℝ) (vertex hm x j)).weights) :=
        PointedCone.subset_hull ⟨atVertex hm x t, by simp only [vertex_atVertex, coe_single]⟩
      have := Submodule.smul_mem _ (⟨1 / (k + 1 : ℝ), by positivity⟩ : NNReal) hmem
      simpa [NNReal.smul_def] using this
    · simp only [hv, ite_false]
      exact PointedCone.subset_hull ⟨v, rfl⟩

lemma badInstance_utility_self (hm : m + 1 = 2 ^ k) (x c : Fin (m + 1)) :
    (badInstance hm x).utility x c = 1 / (k + 1) := by
  simp only [Instance.utility, badInstance, ite_true, centre, coe_simplexOfFun, coe_single,
    dotProduct_single, mul_one]

lemma badInstance_utility_of_ne (hm : m + 1 = 2 ^ k) {x v : Fin (m + 1)} (hv : v ≠ x)
    (c : Fin (m + 1)) :
    (badInstance hm x).utility v c = if vertex hm x c = vertex hm x v then 1 else 0 := by
  simp only [Instance.utility, badInstance, hv, ite_false, coe_single, dotProduct_single,
    mul_one, Pi.single_apply]

lemma badInstance_realizes (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) :
    (badInstance hm x).Realizes (xorProfile hm) := by
  intro y a b hab
  by_cases hy : y = x
  · subst hy; simp [badInstance_utility_self]
  rw [badInstance_utility_of_ne hm hy, badInstance_utility_of_ne hm hy]
  by_cases hb : vertex hm x b = vertex hm x y
  · by_cases ha : vertex hm x a = vertex hm x y
    · simp only [ha, hb, ↓reduceIte, ge_iff_le, le_refl]
    exfalso
    have hbx : b ≠ x := fun h ↦ vertex_ne_last hm hy (by rw [← hb, h, vertex_self])
    set r := (y.val ^^^ x.val).log2
    have hbr : (b.val ^^^ x.val).log2 = r := by
      rw [← vertex_of_ne hm hbx, hb, vertex_of_ne hm hy]
    have h1 : b.val ^^^ y.val < 2 ^ r := by
      rw [← xor_xor_xor b.val y.val x.val]
      exact xor_lt_of_log2_eq (xor_ne_zero hbx) (xor_ne_zero hy) hbr rfl
    have h2 : 2 ^ r ≤ a.val ^^^ y.val := by
      rw [← xor_xor_xor a.val y.val x.val]
      refine le_xor_of_log2_ne (xor_ne_zero hy) rfl ?_
      by_cases hax : a = x
      · left; simp [hax]
      · right; intro h
        apply ha; ext
        rw [vertex_of_ne hm hax, vertex_of_ne hm hy, h]
    have := hab
    rw [Fin.lt_def, xorProfile_apply, xorProfile_apply] at this
    omega
  · simp only [hb, ↓reduceIte, ge_iff_le]
    split_ifs <;> norm_num

lemma badInstance_welfare_chosen (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) :
    (badInstance hm x).socialWelfare x = 1 / (k + 1) := by
  unfold Instance.socialWelfare
  rw [Finset.sum_eq_single x]
  · exact badInstance_utility_self hm x x
  · intro v _ hv
    rw [badInstance_utility_of_ne hm hv, vertex_self]
    simp only [(vertex_ne_last hm hv).symm, ↓reduceIte]
  · simp

/-- The voters whose vertex is the top bit, listed by the other bits. -/
def topVoter (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) (i : Fin (2 ^ (k - 1))) :
    Fin (m + 1) :=
  ⟨(i.val + 2 ^ (k - 1)) ^^^ x.val, by
    have h2 : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    refine lt_of_lt_of_eq (Nat.xor_lt_two_pow ?_ (lt_of_lt_of_eq x.2 hm)) hm.symm
    have := i.2; omega⟩

lemma topVoter_xor (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) (i : Fin (2 ^ (k - 1))) :
    (topVoter hk hm x i).val ^^^ x.val = i.val + 2 ^ (k - 1) := by
  simp only [topVoter]; exact xor_xor_cancel _ _

lemma topVoter_injective (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) :
    Function.Injective (topVoter hk hm x) := by
  intro i j h
  have := congrArg (fun c : Fin (m + 1) ↦ c.val ^^^ x.val) h
  simp only [topVoter_xor] at this
  exact Fin.ext (by omega)

lemma topVoter_ne (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) (i : Fin (2 ^ (k - 1))) :
    topVoter hk hm x i ≠ x := by
  intro h
  have := topVoter_xor hk hm x i
  rw [h, Nat.xor_self] at this
  have : 0 < 2 ^ (k - 1) := by positivity
  omega

lemma topVoter_log2 (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1))
    (i : Fin (2 ^ (k - 1))) : ((topVoter hk hm x i).val ^^^ x.val).log2 = k - 1 := by
  rw [topVoter_xor, Nat.log2_eq_iff (by positivity)]
  have h2 : 2 ^ (k - 1 + 1) = 2 ^ (k - 1) + 2 ^ (k - 1) := by rw [pow_succ]; ring
  have := i.2
  constructor <;> omega

lemma badInstance_welfare_top (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) :
    1 / (k + 1) + 2 ^ (k - 1) ≤
      (badInstance hm x).socialWelfare (topVoter hk hm x ⟨0, by positivity⟩) := by
  set t := topVoter hk hm x ⟨0, by positivity⟩
  set S := Finset.univ.map ⟨topVoter hk hm x, topVoter_injective hk hm x⟩
  have hxS : x ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rintro ⟨i, hi⟩; exact topVoter_ne hk hm x i hi
  have hsub : insert x S ⊆ Finset.univ := Finset.subset_univ _
  unfold Instance.socialWelfare
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun v _ _ ↦ (badInstance hm x).utility_nonneg v t))
  rw [Finset.sum_insert hxS, badInstance_utility_self]
  have hS : ∑ v ∈ S, (badInstance hm x).utility v t = 2 ^ (k - 1) := by
    rw [Finset.sum_map]
    have : ∀ i : Fin (2 ^ (k - 1)),
        (badInstance hm x).utility (topVoter hk hm x i) t = 1 := by
      intro i
      have heq : vertex hm x t = vertex hm x (topVoter hk hm x i) := by
        ext
        rw [vertex_of_ne hm (topVoter_ne hk hm x _), vertex_of_ne hm (topVoter_ne hk hm x _),
          topVoter_log2, topVoter_log2]
      rw [badInstance_utility_of_ne hm (topVoter_ne hk hm x i)]
      simp only [heq, ↓reduceIte]
    simp [this]
  rw [hS]

/-- Every ranking-only rule has distortion at least `1 + d 2^(d-2)` in dimension `d ≥ 2`. -/
theorem le_distortion (d : ℕ) (hd : 2 ≤ d) (f : Rule) :
    ENNReal.ofReal (1 + (d : ℝ) * (2 : ℝ) ^ (d - 2)) ≤ distortion d f := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hm : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  set x := f (2 ^ k - 1 + 1) (2 ^ k - 1) (xorProfile hm)
  refine ofReal_le_distortion f (xorProfile hm) (badInstance hm x) (badInstance_realizes hm x)
    (topVoter hk hm x ⟨0, by positivity⟩) ?_ ?_
  · rw [badInstance_welfare_chosen]; positivity
  · rw [badInstance_welfare_chosen]
    refine le_trans (le_of_eq ?_) (badInstance_welfare_top hk hm x)
    have : k + 1 - 2 = k - 1 := by omega
    rw [this]; push_cast; field_simp

end LinearDistortion
