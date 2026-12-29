# A deterministic ranking rule with distortion bounded in the dimension

[Paper](paper.pdf) · [Lean statements](LinearDistortionChallenge.lean) · [Lean proof](LinearDistortion)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Luise Ge, Gregory Kehne and Yevgeniy Vorobeychik, 2025](https://arxiv.org/abs/2510.20020), Conclusion): voters and candidates are points of the standard simplex in ℝᵈ, a voter's utility for a candidate is the inner product of their positions, and every voter lies in the cone spanned by the candidates. Can a deterministic voting rule that sees only the voters' rankings, and not the positions, have distortion bounded in terms of d?

**Answer:** Yes. There is one such rule with distortion at most (4/3)·d·(1 + √(4d − 3))·(d(d + 1)·2ᵈ − 1) in every dimension d ≥ 1.

## Details

- **Lower bound:** for d ≥ 2, every such rule has distortion at least 1 + d·2^(d−2), even when no voter is indifferent between two candidates.
- **For each fixed d ≥ 2:** a rule that may depend on d has distortion at most (4/3)·d·(1 + √(4d − 3))·(2ᵈ − 1). A factor of order √d remains between the two bounds. In dimension two the least distortion is exactly 3, attained by the Copeland rule.
- **Not covered:** randomized rules. As defined, the rule for all d checks infinitely many conditions, and we make no claim about computing it.
- **Known before:** the authors have a deterministic rule with distortion O(d³) that uses the candidates' positions, and randomized rules that see only rankings and have distortion O(d). We found no earlier answer to the question, but could not search everywhere.
- **In Lean:** all our bounds above, with nothing assumed beyond Lean's standard axioms. The statement file says that rules with these bounds exist, and the proof files show which rules they are.
- **Written by:** GPT-6.3 Astra, Claude Opus 5.6 and Claude Opus 5.5. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`LinearDistortionChallenge.lean`](LinearDistortionChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
