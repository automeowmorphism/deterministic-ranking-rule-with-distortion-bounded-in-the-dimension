module

public import LinearDistortion.Two
public import LinearDistortion.Upper
public import LinearDistortion.StrictLower
public import LinearDistortion.Uniform

@[expose] public section

noncomputable section

namespace LinearDistortion

open scoped ENNReal

/-- In dimensions at least two, some rule meets the upper bound and all meet the lower bound. -/
theorem distortion_bounds (d : ℕ) (hd : 2 ≤ d) :
    (∃ f : Rule, distortion d f ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * (d : ℝ) * (1 + Real.sqrt (4 * (d : ℝ) - 3)) *
        ((2 : ℝ) ^ d - 1))) ∧
    (∀ f : Rule, ENNReal.ofReal (1 + (d : ℝ) * (2 : ℝ) ^ (d - 2)) ≤ distortion d f) :=
  ⟨⟨chainRule d, distortion_chainRule_le (by omega)⟩, le_distortion d hd⟩

/-- One ranking rule has finite distortion in every positive dimension. -/
theorem finite_distortion : ∃ f : Rule, ∀ d : ℕ, 1 ≤ d → distortion d f ≠ ∞ := by
  obtain ⟨f, hf⟩ := exists_rule_distortion_le
  exact ⟨f, fun d hd ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf d hd)⟩

end LinearDistortion
