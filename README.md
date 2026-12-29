# A deterministic ranking rule with distortion bounded in the dimension

[Paper](paper.pdf) · [Lean statements](LinearDistortionChallenge.lean) · [Lean proof](LinearDistortion)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Luise Ge, Gregory Kehne and Yevgeniy Vorobeychik, 2025](https://arxiv.org/abs/2510.20020), Conclusion): voters and candidates are points of the standard simplex in ℝᵈ, each voter's utility for a candidate is the inner product of their positions, and every voter lies in the cone spanned by the candidates. Their maximum coordinate plurality rule has distortion O(d³), but it uses the candidates' positions. They write: "Since MCP requires access to candidate positions, we leave open whether d-dependent distortion is even *possible* for deterministic rules without such access."

**Answer:** Yes. There is one deterministic rule that sees only the voters' rankings and has distortion at most (4/3)·d·(1 + √(4d − 3))·(d(d + 1)·2ᵈ − 1) in every dimension d ≥ 1. Conversely, for d ≥ 2 every deterministic rule that sees only rankings has distortion at least 1 + d·2^(d−2), even when no voter is indifferent between two candidates.

For each of our upper bounds, the Lean statement file says that some rule meets it; for the one above, one rule for all d. That the rules are the ones described below is proved in the Lean proof files, but is not part of the statement file.

## Details

- **The rule:** a chain of length r for a candidate j in a draw of voters consists of r different positions of the draw, taken in any order, such that the voter at each of them ranks j at least as high as the favourite of the voter at every later one. A candidate j is good if, for every r ≥ 1, at least half of the draws of r(r + 1)·2ʳ − 1 voters, with repetition, contain a chain of length r for j. When there is at least one voter, the favourite of some voter is good, and the rule chooses a good candidate. Its definition does not mention d. As written, it checks infinitely many values of r, and we make no claim about computing it.
- **For each fixed d ≥ 2:** the rule that chooses a candidate with the most draws of 2ᵈ − 1 voters that contain a chain of length d for it has distortion at most (4/3)·d·(1 + √(4d − 3))·(2ᵈ − 1). So for d ≥ 2 the infimum of the distortions of such rules lies between 1 + d·2^(d−2) and O(d^(3/2)·2ᵈ). Together with the O(d³) bound for maximum coordinate plurality, which sees the positions, this gives an exponential gap, in this model, between deterministic rules that see the positions and those that see only rankings.
- **Dimension two:** the least distortion is exactly 3, attained by the Copeland rule.
- **Known before:** randomized rules that see only rankings can have distortion O(d) (Theorem 9 of the paper above), and every deterministic rule has distortion Ω(d²) when there are at least d voters and d candidates (its Theorem 2). We found no earlier answer to the question, searching arXiv, the web and the papers that cite it, but could not search everywhere.
- **Not covered:** randomized rules, and the gap of a factor of order √d between the bounds for a fixed d. The paper's remarks on running time are not formalized.
- **In Lean:** all our theorems above, with nothing assumed beyond Lean's standard axioms. The bounds in O-notation follow from the explicit ones. The comparison with maximum coordinate plurality is not formalized.
- **Written by:** GPT-6.3 Astra, Claude Opus 5.6 and Claude Opus 5.5. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`LinearDistortionChallenge.lean`](LinearDistortionChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
