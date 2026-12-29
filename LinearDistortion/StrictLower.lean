module

public import LinearDistortion.LowerBound
public import LinearDistortion.StrictVoter

@[expose] public section

noncomputable section

/-! The lower bound `1 + d 2^(d-2)` over realizations where no voter is indifferent.

Same profile as in `LowerBound`. If the rule picks `x`, label every voter and candidate `c` by
`c xor x`, and use the positions of `StrictCand` and `StrictVoter` with a small `δ` and
`ε = δ / (4 (k + 1) 2^(k + 1))`. As `δ → 0` the welfare ratio tends to `1 + d 2^(d-2)`. -/

namespace LinearDistortion

open scoped ENNReal Topology
open Filter

variable {d k m : ℕ}

lemma ratio_le_strictDistortion {n : ℕ} (f : Rule) (σ : Profile n (m + 1))
    (x : Instance d n (m + 1)) (h : x.Realizes σ) (hs : x.StrictUtilities) (k : Fin (m + 1)) :
    ENNReal.ofReal (x.socialWelfare k) / ENNReal.ofReal (x.socialWelfare (f n m σ)) ≤
      strictDistortion d f := by
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le m (le_iSup_of_le σ
    (le_iSup_of_le x (le_iSup_of_le h (le_iSup_of_le hs le_rfl))))))
  exact ENNReal.div_le_div_right (le_iSup (fun k ↦ ENNReal.ofReal (x.socialWelfare k)) k) _

/-- The small parameter for candidates. -/
def epsOf (k : ℕ) (δ : ℝ) : ℝ := δ / (4 * ((k + 1) * 2 ^ (k + 1)))

lemma epsOf_pos {δ : ℝ} (hδ : 0 < δ) : 0 < epsOf k δ := by unfold epsOf; positivity

lemma epsOf_le {δ : ℝ} (hδ : 0 < δ) : epsOf k δ ≤ δ / 4 := by
  unfold epsOf
  apply div_le_div_of_nonneg_left hδ.le (by norm_num)
  have : (1 : ℝ) ≤ (k + 1) * 2 ^ (k + 1) := by
    have h1 : (1 : ℝ) ≤ k + 1 := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  linarith

lemma lt_two_pow (hm : m + 1 = 2 ^ k) (a : Fin (m + 1)) : a.val < 2 ^ k := lt_of_lt_of_eq a.2 hm

lemma xor_lt_two_pow' (hm : m + 1 = 2 ^ k) (a x : Fin (m + 1)) : a.val ^^^ x.val < 2 ^ k :=
  Nat.xor_lt_two_pow (lt_two_pow hm a) (lt_two_pow hm x)

/-- Each voter lies in the cone of the candidates `x xor 2^r` and `x`. -/
lemma voterPos_mem_hull (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (y : ℕ) :
    voterPos k δ y ∈ PointedCone.hull ℝ
      (Set.range fun a : Fin (m + 1) ↦ candPos k (epsOf k δ) (a.val ^^^ x.val)) := by
  set ε := epsOf k δ
  set v := voterPos k δ y
  have hε := epsOf_pos (k := k) hδ
  have hε4 := epsOf_le (k := k) hδ
  have hε1 : 0 < 1 - ε := by linarith
  have hv0 := voterPos_nonneg (k := k) hδ.le (by linarith) y
  -- the candidate at vertex `t`, as a position
  have hcand : ∀ t : Fin (k + 1), (if t = Fin.last k then candPos k ε 0
      else candPos k ε (2 ^ t.val)) ∈
      Set.range fun a : Fin (m + 1) ↦ candPos k ε (a.val ^^^ x.val) := by
    intro t
    refine ⟨atVertex hm x t, ?_⟩
    by_cases ht : t.val < k
    · have htl : t ≠ Fin.last k := by intro h; rw [h] at ht; simp at ht
      simp only [htl, ↓reduceIte, atVertex_val hm x ht]
      rw [Nat.xor_comm x.val, xor_xor_cancel]
    · have htl : t = Fin.last k := Fin.ext (by have := t.2; simp; omega)
      have : atVertex hm x t = x := by simp [atVertex, ht]
      simp only [this, Nat.xor_self]
      simp [htl]
  have hpow : ∀ t : Fin (k + 1), t ≠ Fin.last k →
      candPos k ε (2 ^ t.val) = (1 - ε) • Pi.single t 1 + ε • Pi.single (Fin.last k) 1 := by
    intro t ht
    have h0 : (2 : ℕ) ^ t.val ≠ 0 := by positivity
    rw [candPos_of_ne h0, Nat.log2_two_pow, Nat.xor_self, candPos_zero]
    have htk : t.val < k := by
      have := t.2; have : t.val ≠ k := fun h ↦ ht (Fin.ext h); omega
    congr 3
    simp [bitVertex, htk]
  set μ := v (Fin.last k) - ε / (1 - ε) * ∑ t ∈ Finset.univ.erase (Fin.last k), v t
  have hμ : 0 ≤ μ := by
    have hlast := voterPos_last_ge (k := k) hδ.le (by linarith) y
    have hs : ∑ t ∈ Finset.univ.erase (Fin.last k), v t ≤ 1 := by
      rw [← voterPos_sum (k := k) (δ := δ) y]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun t _ _ ↦ hv0 t)
    have h2 : ε / (1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ hε1]; nlinarith
    have h3 : 2 * ε ≤ δ / (2 * (k + 1)) := by
      simp only [ε, epsOf]
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
      have := mul_nonneg (mul_nonneg hδ.le (by positivity : (0 : ℝ) ≤ k + 1)) (sub_nonneg.2 h1)
      nlinarith
    have : ε / (1 - ε) * ∑ t ∈ Finset.univ.erase (Fin.last k), v t ≤ ε / (1 - ε) :=
      mul_le_of_le_one_right (by positivity) hs
    linarith
  set coef : Fin (k + 1) → ℝ := fun t ↦ if t = Fin.last k then μ else v t / (1 - ε)
  have hcoef : ∀ t, 0 ≤ coef t := by
    intro t; simp only [coef]; split_ifs
    · exact hμ
    · exact div_nonneg (hv0 t) hε1.le
  have hdecomp : v = ∑ t, coef t • (if t = Fin.last k then candPos k ε 0
      else candPos k ε (2 ^ t.val)) := by
    ext ℓ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last k))]
    simp only [coef, ↓reduceIte, candPos_zero]
    rw [Finset.sum_congr rfl fun t ht ↦ by
      simp only [Finset.ne_of_mem_erase ht, ↓reduceIte]
      rw [hpow t (Finset.ne_of_mem_erase ht)]]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hℓ : ℓ = Fin.last k
    · subst hℓ
      simp only [↓reduceIte, mul_one]
      have : ∀ t ∈ Finset.univ.erase (Fin.last k),
          v t / (1 - ε) * ((1 - ε) * (if Fin.last k = t then 1 else 0) + ε) =
            ε / (1 - ε) * v t := by
        intro t ht
        simp only [Ne.symm (Finset.ne_of_mem_erase ht), ↓reduceIte, mul_zero, zero_add]
        ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      simp only [μ]; ring
    · simp only [hℓ, ↓reduceIte, mul_zero, add_zero, zero_add]
      rw [Finset.sum_eq_single ℓ]
      · simp only [↓reduceIte, mul_one]; field_simp
      · intro t _ htl
        simp only [Ne.symm htl, ↓reduceIte]; ring
      · intro h; exact absurd (Finset.mem_erase.2 ⟨hℓ, Finset.mem_univ ℓ⟩) h
  rw [hdecomp]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have := Submodule.smul_mem _ (⟨coef t, hcoef t⟩ : NNReal) (PointedCone.subset_hull (hcand t))
  simpa [NNReal.smul_def] using this

lemma voterPos_le_basePos {δ : ℝ} (hδ : 0 ≤ δ) (y : ℕ) (ℓ : Fin (k + 1)) :
    voterPos k δ y ℓ ≤ basePos k y ℓ + δ := by
  unfold voterPos
  have h0 := basePos_nonneg (k := k) y ℓ
  have hw := rawWeight_pos (k := k) y ℓ
  have hT := rawTotal_pos (k := k) y
  have : rawWeight k y ℓ / rawTotal k y ≤ 1 := by
    rw [div_le_one hT]
    exact Finset.single_le_sum (fun s _ ↦ (rawWeight_pos y s).le) (Finset.mem_univ _)
  nlinarith

lemma epsOf_lt_gap {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (y : ℕ) :
    epsOf k δ < (1 - epsOf k δ) * (δ / rawTotal k y) := by
  have hε := epsOf_le (k := k) hδ
  have hT := rawTotal_pos (k := k) y
  have h1 : δ / ((k + 1) * 2 ^ (k + 1)) ≤ δ / rawTotal k y :=
    div_le_div_of_nonneg_left hδ.le hT (rawTotal_le y)
  have h2 : epsOf k δ = δ / ((k + 1) * 2 ^ (k + 1)) / 4 := by
    unfold epsOf; rw [div_div, mul_comm _ (4 : ℝ)]
  have h3 : 0 < δ / ((k + 1) * 2 ^ (k + 1)) := by positivity
  have h4 : 7 / 8 * (δ / rawTotal k y) ≤ (1 - epsOf k δ) * (δ / rawTotal k y) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- The instance: candidate `a` and voter `y` sit at the positions of `a xor x` and `y xor x`. -/
def strictInstance (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) : Instance (k + 1) (m + 1) (m + 1) where
  candidate a := simplexOfFun (candPos k (epsOf k δ) (a.val ^^^ x.val))
    (candPos_nonneg (epsOf_pos hδ).le (by linarith [epsOf_le (k := k) hδ]) _)
    (candPos_sum _)
  voter y := simplexOfFun (voterPos k δ (y.val ^^^ x.val))
    (voterPos_nonneg hδ.le (by linarith) _) (voterPos_sum _)
  expressive y := by
    simpa only [coe_simplexOfFun] using voterPos_mem_hull hm x hδ hδ1 (y.val ^^^ x.val)

section Instance

variable (hm : m + 1 = 2 ^ k) (x : Fin (m + 1)) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)

lemma strictInstance_utility (y a : Fin (m + 1)) :
    (strictInstance hm x hδ hδ1).utility y a =
      candUtil (ε := epsOf k δ) (voterPos k δ (y.val ^^^ x.val)) (a.val ^^^ x.val) := by
  simp [Instance.utility, strictInstance, candUtil]

lemma strictInstance_lt (y a b : Fin (m + 1)) (h : xorProfile hm y a < xorProfile hm y b) :
    (strictInstance hm x hδ hδ1).utility y b < (strictInstance hm x hδ hδ1).utility y a := by
  rw [strictInstance_utility, strictInstance_utility]
  have hab : a ≠ b := by rintro rfl; exact lt_irrefl _ h
  have hab' : a.val ^^^ x.val ≠ b.val ^^^ x.val := fun he ↦ hab (Fin.ext (by
    have := congrArg (· ^^^ x.val) he; simpa [xor_xor_cancel] using this))
  rw [Fin.lt_def, xorProfile_apply, xorProfile_apply] at h
  have hb := (lt_iff_testBit_log2_xor h.ne).1 h
  rw [xor_xor_xor] at hb
  have hd := testBit_log2_xor (Fin.val_ne_of_ne hab)
  refine candUtil_lt (epsOf_pos hδ) (by linarith [epsOf_le (k := k) hδ])
    (voterPos_nonneg hδ.le (by linarith) _) (voterPos_le_one hδ.le (by linarith) _)
    (voterPos_bitOrder hδ.le (by linarith) (xor_lt_two_pow' hm y x)) (epsOf_lt_gap hδ hδ1 _)
    _ _ (xor_lt_two_pow' hm a x) (xor_lt_two_pow' hm b x) hab' ?_
  rw [xor_xor_xor]
  simp only [Nat.testBit_xor] at hb ⊢
  revert hb hd
  cases a.val.testBit (a.val ^^^ b.val).log2 <;> cases b.val.testBit (a.val ^^^ b.val).log2 <;>
    cases y.val.testBit (a.val ^^^ b.val).log2 <;>
    cases x.val.testBit (a.val ^^^ b.val).log2 <;> simp

lemma strictInstance_realizes : (strictInstance hm x hδ hδ1).Realizes (xorProfile hm) :=
  fun y a b h ↦ (strictInstance_lt hm x hδ hδ1 y a b h).le

lemma strictInstance_strict : (strictInstance hm x hδ hδ1).StrictUtilities := by
  intro y a b hab
  have : xorProfile hm y a ≠ xorProfile hm y b := fun h ↦ hab ((xorProfile hm y).injective h)
  rcases lt_or_gt_of_ne this with h | h
  · exact (strictInstance_lt hm x hδ hδ1 y a b h).ne'
  · exact (strictInstance_lt hm x hδ hδ1 y b a h).ne

lemma strictInstance_welfare_chosen :
    (strictInstance hm x hδ hδ1).socialWelfare x ≤ 1 / (k + 1) + 2 ^ k * δ := by
  unfold Instance.socialWelfare
  have hterm : ∀ y, (strictInstance hm x hδ hδ1).utility y x ≤
      δ + if y = x then 1 / ((k : ℝ) + 1) else 0 := by
    intro y
    rw [strictInstance_utility, Nat.xor_self, candUtil_zero]
    by_cases hy : y = x
    · subst hy
      simp only [Nat.xor_self, ↓reduceIte]
      have := voterPos_le_basePos (k := k) hδ.le 0 (Fin.last k)
      simp only [basePos, ↓reduceIte] at this; linarith
    · simp only [hy, ↓reduceIte, add_zero]
      exact voterPos_last_le hδ.le (xor_ne_zero hy) (xor_lt_two_pow' hm y x)
  refine le_trans (Finset.sum_le_sum fun y _ ↦ hterm y) ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ↓reduceIte,
    nsmul_eq_mul]
  have hm' : (m : ℝ) + 1 = 2 ^ k := by exact_mod_cast hm
  push_cast
  have : ((m : ℝ) + 1) * δ = 2 ^ k * δ := by rw [hm']
  linarith

lemma strictInstance_welfare_pos : 0 < (strictInstance hm x hδ hδ1).socialWelfare x := by
  unfold Instance.socialWelfare
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun y _ ↦ (strictInstance hm x hδ hδ1).utility_nonneg y x) (Finset.mem_univ x))
  rw [strictInstance_utility, Nat.xor_self, candUtil_zero]
  have := voterPos_zero_ge (k := k) hδ.le (Fin.last k)
  have : 0 < (1 - δ) / (k + 1) := div_pos (by linarith) (by positivity)
  linarith

lemma strictInstance_utility_top (hk : 1 ≤ k) (y : Fin (m + 1)) :
    (1 - epsOf k δ) * voterPos k δ (y.val ^^^ x.val) (bitVertex k (k - 1)) ≤
      (strictInstance hm x hδ hδ1).utility y (atVertex hm x ⟨k - 1, by omega⟩) := by
  have ht : (⟨k - 1, by omega⟩ : Fin (k + 1)).val < k := by simp only; omega
  rw [strictInstance_utility, atVertex_val hm x ht, Nat.xor_comm x.val, xor_xor_cancel,
    candUtil_of_ne _ (by positivity), Nat.log2_two_pow]
  have hε := epsOf_pos (k := k) hδ
  have := (candUtil_bounds (k := k) hε.le (by linarith [epsOf_le (k := k) hδ])
    (voterPos k δ (y.val ^^^ x.val)) (voterPos_nonneg hδ.le (by linarith) _)
    (voterPos_le_one hδ.le (by linarith) _) ((2 ^ (k - 1)) ^^^ 2 ^ (k - 1))).1
  exact le_add_of_nonneg_right (mul_nonneg hε.le this)

lemma strictInstance_welfare_top (hk : 1 ≤ k) :
    (1 - epsOf k δ) * (1 - δ) * (2 ^ (k - 1) + 1 / (k + 1)) ≤
      (strictInstance hm x hδ hδ1).socialWelfare (atVertex hm x ⟨k - 1, by omega⟩) := by
  set t := atVertex hm x ⟨k - 1, by omega⟩
  set S := Finset.univ.map ⟨topVoter hk hm x, topVoter_injective hk hm x⟩
  have hxS : x ∉ S := by
    simp only [S, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rintro ⟨i, hi⟩; exact topVoter_ne hk hm x i hi
  unfold Instance.socialWelfare
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert x S))
    (fun v _ _ ↦ (strictInstance hm x hδ hδ1).utility_nonneg v t))
  rw [Finset.sum_insert hxS, Finset.sum_map]
  have hε1 : 0 ≤ 1 - epsOf k δ := by linarith [epsOf_le (k := k) hδ]
  have h0 : (1 - epsOf k δ) * ((1 - δ) / (k + 1)) ≤ (strictInstance hm x hδ hδ1).utility x t := by
    refine le_trans ?_ (strictInstance_utility_top hm x hδ hδ1 hk x)
    rw [Nat.xor_self]
    exact mul_le_mul_of_nonneg_left (voterPos_zero_ge hδ.le _) hε1
  have hi : ∀ i, (1 - epsOf k δ) * (1 - δ) ≤
      (strictInstance hm x hδ hδ1).utility (topVoter hk hm x i) t := by
    intro i
    refine le_trans ?_ (strictInstance_utility_top hm x hδ hδ1 hk _)
    have := voterPos_bitVertex_ge (k := k) hδ.le (xor_ne_zero (topVoter_ne hk hm x i))
    rw [topVoter_log2] at this
    exact mul_le_mul_of_nonneg_left this hε1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [Function.Embedding.coeFn_mk]
  push_cast at hsum
  have e : (1 - epsOf k δ) * (1 - δ) * (2 ^ (k - 1) + 1 / (k + 1)) =
      2 ^ (k - 1) * ((1 - epsOf k δ) * (1 - δ)) + (1 - epsOf k δ) * ((1 - δ) / (k + 1)) := by
    ring
  linarith

end Instance

/-- The welfare ratio of the instance with parameter `δ`. -/
def strictRatio (k : ℕ) (δ : ℝ) : ℝ :=
  (1 - epsOf k δ) * (1 - δ) * (2 ^ (k - 1) + 1 / (k + 1)) / (1 / (k + 1) + 2 ^ k * δ)

lemma ofReal_strictRatio_le (hk : 1 ≤ k) (hm : m + 1 = 2 ^ k) (f : Rule)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ENNReal.ofReal (strictRatio k δ) ≤ strictDistortion (k + 1) f := by
  set x := f (m + 1) m (xorProfile hm)
  set I := strictInstance hm x hδ hδ1
  have hpos := strictInstance_welfare_pos hm x hδ hδ1
  refine le_trans ?_ (ratio_le_strictDistortion f (xorProfile hm) I
    (strictInstance_realizes hm x hδ hδ1) (strictInstance_strict hm x hδ hδ1)
    (atVertex hm x ⟨k - 1, by omega⟩))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' (I.socialWelfare_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (strictInstance_welfare_top hm x hδ hδ1 hk))
  have hden : 0 < 1 / ((k : ℝ) + 1) + 2 ^ k * δ := by positivity
  have hε1 : 0 ≤ 1 - epsOf k δ := by linarith [epsOf_le (k := k) hδ]
  have hR : 0 ≤ strictRatio k δ := by
    unfold strictRatio
    exact div_nonneg (mul_nonneg (mul_nonneg hε1 (by linarith)) (by positivity)) hden.le
  calc strictRatio k δ * I.socialWelfare x
      ≤ strictRatio k δ * (1 / (k + 1) + 2 ^ k * δ) :=
        mul_le_mul_of_nonneg_left (strictInstance_welfare_chosen hm x hδ hδ1) hR
    _ = _ := by unfold strictRatio; field_simp

lemma tendsto_strictRatio :
    Tendsto (strictRatio k) (𝓝[>] 0) (𝓝 (1 + (k + 1) * 2 ^ (k - 1))) := by
  have hc : ContinuousAt (strictRatio k) 0 := by
    unfold strictRatio epsOf
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    positivity
  have h0 : strictRatio k 0 = 1 + (k + 1) * 2 ^ (k - 1) := by
    unfold strictRatio epsOf; field_simp; ring
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Every ranking-only rule has distortion at least `1 + d 2^(d-2)` in dimension `d ≥ 2`, even
over realizations where no voter is indifferent between two candidates. -/
theorem le_strictDistortion (d : ℕ) (hd : 2 ≤ d) (f : Rule) :
    ENNReal.ofReal (1 + (d : ℝ) * (2 : ℝ) ^ (d - 2)) ≤ strictDistortion d f := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hm : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have e : k + 1 - 2 = k - 1 := by omega
  rw [e]; push_cast
  refine le_of_tendsto (ENNReal.tendsto_ofReal tendsto_strictRatio) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
  exact ofReal_strictRatio_le hk hm f hδ.1 hδ.2.le

end LinearDistortion
