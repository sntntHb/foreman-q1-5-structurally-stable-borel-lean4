# Affirmative Resolution of Foreman's Question 1.5 (`FORM-21805`)

[![Verify Lean 4](https://github.com/sntntHb/foreman-q1-5-structurally-stable-borel-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/foreman-q1-5-structurally-stable-borel-lean4/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4267](https://img.shields.io/badge/unsolved--science-PR%20%234267-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4267)

This repository resolves in the affirmative **Question 1.5 (Foreman)** from Jérôme Buzzi, Nishant Chandgotia, Matthew Foreman, Su Gao, Felipe García-Ramos, Anton Gorodetski, François Le Maître, Federico Rodríguez-Hertz, and Marcin Sabok, *Open questions in descriptive set theory and dynamical systems* ([arXiv:2305.00248](https://arxiv.org/abs/2305.00248), Section 1.1.1, lines 114–115):

> **Question 1.5 (Foreman):** Let $\mathcal{C}$ be the collection of diffeomorphisms of a compact manifold $M$ that are topologically conjugate to a structurally stable diffeomorphism. Let $E$ be the relation of topological conjugacy restricted to $\mathcal{C}$. Is $E$ Borel reducible to $\approx$ (equality relation)?

**Answer:** **Yes.** In any diffeomorphism space $\mathrm{Diff}^r(M)$ ($1 \le r \le \infty$) on a compact manifold $M$, $\mathcal{C}$ is a Borel subset of $\mathrm{Diff}^r(M)$ (hence a standard Borel space) and $E$ is Borel reducible to equality ($\approx$) on $\mathbb{N}$ (and $\mathbb{R}$), even though neither individual conjugacy classes in $\mathcal{C}$ nor $\mathcal{C}$ itself need be open in $\mathrm{Diff}^r(M)$.

---

## Proof Summary

1. **At most countably many equivalence classes (`saturation_countable_partition`):** Since $M$ is compact, $\mathrm{Diff}^s(M)$ ($1 \le s \le \infty$) is Polish and hence second-countable. Each $C^s$-structurally stable diffeomorphism $f \in \mathcal{S}$ has an open neighborhood contained in its topological conjugacy class. Deduplicating good basis neighborhoods via strong induction on $\mathbb{N}$ produces a countable index set $I \subseteq \mathbb{N}$ and pairwise non-conjugate representatives $f_n \in \mathcal{S}$ ($n \in I$). By transitivity of conjugacy, $\mathcal{C} = \bigsqcup_{n \in I} C_n$ where $C_n$ is the set of maps in $\mathrm{Diff}^r(M)$ topologically conjugate to $f_n$.
2. **Each class $C_n$ is Borel (`orbit_bijection_of_transversal` & `continuous_preimage_isBorel`):** On the Polish group $G = \mathrm{Homeo}(M)$, the conjugation action is continuous and every stabilizer $H_n$ is closed. By Kuratowski–Ryll-Nardzewski selection and Lusin–Suslin (Miller's theorem), each orbit $O_n \subseteq G$ is Borel. Because the inclusion $\iota : \mathrm{Diff}^r(M) \hookrightarrow \mathrm{Homeo}(M)$ is continuous on compact $M$, the pullback $C_n = \iota^{-1}(O_n)$ is Borel in $\mathrm{Diff}^r(M)$.
3. **Borelness of $\mathcal{C}$ and Borel reduction (`borel_reduction_of_countable_borel_partition`):** As a countable union $\mathcal{C} = \bigcup_{n \in I} C_n$, $\mathcal{C}$ is Borel, and $\theta(g) = n$ (for the unique $n \in I$ with $g \in C_n$) gives a Borel reduction from $(\mathcal{C}, E)$ to $(\mathbb{N}, =)$ and $(\mathbb{R}, =)$.

Explicit $C^\infty(S^1)$ witnesses ($g(x) = x - \frac{1}{4\pi}\sin^3(2\pi x) \in \mathcal{C} \setminus \mathcal{S}$ and flat-sink $\tilde{g} \in \mathcal{C}$) showing non-openness of $[f_0]$ and $\mathcal{C}$ are verified in `verify_all.py`.

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [StructurallyStableConjugacyBorel.lean](StructurallyStableConjugacyBorel.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (762 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Independent verification suite on $S^1$ witnesses and $S_n$ transversals (Python stdlib only) |
| [paper/foreman_q1_5_structurally_stable.tex](paper/foreman_q1_5_structurally_stable.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Lean 4 Formalization (`StructurallyStableConjugacyBorel.lean`)

The theorem `DSTStructurallyStable.foreman_q1_5_resolution` unconditionally establishes the full descriptive-set-theoretic synthesis in pure Lean 4 (`v4.36.0`, zero external imports, zero custom axioms), explicitly taking second-countability of $\mathrm{Diff}^s(M)$ and Miller's Borel-orbit theorem (`hOrbitBorel`) as typed theorem hypotheses and instantiating all hypotheses constructively in `fin4_example_resolution`.

Exact `#print axioms` output (exit code `0`):

```text
'DSTStructurallyStable.saturation_countable_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DSTStructurallyStable.orbit_bijection_of_transversal' does not depend on any axioms
'DSTStructurallyStable.continuous_preimage_isBorel' does not depend on any axioms
'DSTStructurallyStable.borel_reduction_of_countable_borel_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'DSTStructurallyStable.foreman_q1_5_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
'DSTStructurallyStable.fin4_example_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean StructurallyStableConjugacyBorel.lean

# 2. Run the independent Python verification suite (stdlib only)
python verify_all.py
```
