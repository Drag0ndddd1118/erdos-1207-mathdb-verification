# Erdős Problem #1207 (`JSP-001012`) — Lean 4 (`v4.33.1`) MathDB Verification (`FtpEvalBench.E1207_prove`)

Companion MathDB `leanprover/lean4:v4.33.1` verification repository for **Erdős Problem #1207** (`JSP-001012`, MathDB `pd1bab9a2548`), proving polynomial saving $P_2(n) < n^{1-c}$ (and $P_d(n) \le P_2(n) < n^{1-c}$ for all $d \ge 2$) following Sungchul Lee, Cosmin Pohoata, and Daniel G. Zhu (`arXiv:2607.05374`, July 2026).

- **Toolchain & Mathlib**: `leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (matching `mathdb-lean/problems` `E1207_prove` verbatim).
- **Entry Point**: Root `Submission.lean` imports `FtpEvalBench.E1207_prove` and exports `theorem Submission.solution : Problem.Target`.
- **Hygiene**: Zero `sorry`, zero `admit`, zero `opaque`, zero `import Lean`, zero custom axioms (`#print axioms Submission.solution` strictly `[propext, Classical.choice, Quot.sound]`).
- **Attribution**: Mathematical proof by Lee, Pohoata, and Zhu (`arXiv:2607.05374`); Sawin totally real tower Apache-2.0 Lean 4 modules by Naganori Yamaguchi (`n-yamaguchi-0729/SawinTotallyRealTowers`, credited in `NOTICE`); Erdős #1207 Minkowski-box, norm-sieve, and planar projection formalization by Qin Zhao (`@Drag0ndddd1118`, companion to `Drag0ndddd1118/jsp-001012-formalization`).
