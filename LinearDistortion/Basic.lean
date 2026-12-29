module

public import LinearDistortion.Defs

@[expose] public section

noncomputable section

namespace LinearDistortion

open scoped ENNReal

variable {d n m : ℕ}

namespace Instance

lemma utility_nonneg (x : Instance d n m) (i : Fin n) (j : Fin m) : 0 ≤ x.utility i j := by
  unfold utility dotProduct
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg ((x.voter i).nonneg k) ((x.candidate j).nonneg k)

lemma socialWelfare_nonneg (x : Instance d n m) (j : Fin m) : 0 ≤ x.socialWelfare j :=
  Finset.sum_nonneg fun i _ ↦ x.utility_nonneg i j

end Instance

/-- One realized profile and one candidate bound the distortion from below. -/
lemma ratio_le_distortion (f : Rule) (σ : Profile n (m + 1)) (x : Instance d n (m + 1))
    (h : x.Realizes σ) (k : Fin (m + 1)) :
    ENNReal.ofReal (x.socialWelfare k) / ENNReal.ofReal (x.socialWelfare (f n m σ)) ≤
      distortion d f := by
  refine le_trans ?_ (le_iSup_of_le n (le_iSup_of_le m (le_iSup_of_le σ
    (le_iSup_of_le x (le_iSup_of_le h le_rfl)))))
  exact ENNReal.div_le_div_right (le_iSup (fun k ↦ ENNReal.ofReal (x.socialWelfare k)) k) _

/-- A lower bound from one realized profile with positive chosen welfare. -/
lemma ofReal_le_distortion (f : Rule) (σ : Profile n (m + 1)) (x : Instance d n (m + 1))
    (h : x.Realizes σ) (k : Fin (m + 1)) {L : ℝ} (hpos : 0 < x.socialWelfare (f n m σ))
    (hk : L * x.socialWelfare (f n m σ) ≤ x.socialWelfare k) :
    ENNReal.ofReal L ≤ distortion d f := by
  refine le_trans ?_ (ratio_le_distortion f σ x h k)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hpos)) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul' (x.socialWelfare_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hk

/-- A welfare guarantee for every realization bounds the distortion from above. -/
lemma distortion_le_ofReal (f : Rule) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ (n m : ℕ) (σ : Profile n (m + 1)) (x : Instance d n (m + 1)), x.Realizes σ →
      ∀ k, x.socialWelfare k ≤ g * x.socialWelfare (f n m σ)) :
    distortion d f ≤ ENNReal.ofReal g := by
  refine iSup_le fun n ↦ iSup_le fun m ↦ iSup_le fun σ ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
  refine ENNReal.div_le_of_le_mul (iSup_le fun k ↦ ?_)
  rw [← ENNReal.ofReal_mul hg]
  exact ENNReal.ofReal_le_ofReal (h n m σ x hx k)

end LinearDistortion

namespace LinearDistortion

/-- A point of the simplex given by its weights. -/
def simplexOfFun {X : Type*} [Fintype X] (w : X → ℝ) (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm w
  nonneg := fun i ↦ by simpa using h0 i
  total := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simpa using h1

@[simp] lemma coe_simplexOfFun {X : Type*} [Fintype X] (w : X → ℝ) (h0 h1) :
    ⇑(simplexOfFun w h0 h1).weights = w := by
  ext; simp [simplexOfFun]

@[simp] lemma coe_single {X : Type*} [DecidableEq X] (i : X) :
    ⇑(Convexity.StdSimplex.single (R := ℝ) i).weights = Pi.single i 1 := by
  ext j; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

end LinearDistortion
