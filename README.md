# Refuting Apollonian Ising Optimality for Every Coordination Number $q_{\max} \ge 8$

## Verification Status Table

| Result in Paper | Status | Notes on Coverage |
|---|---|---|
| Square-root upper bound on $T_c$ for periodic planar tessellations | PROVEN BY HAND; CHECKED IN LEAN 4 (spectral bound) | Core spectral/algebraic bound formalized in Lean 4; Kac–Ward determinant setup proved analytically in the paper. |
| Refutation of Apollonian $T_c$ optimality for all $q_{\max} \ge 8$ | PROVEN BY HAND; CHECKED BY COMPUTER; CHECKED IN LEAN 4 (algebraic inequalities) | Analytic construction and Kac–Ward determinant evaluation verified in Python and Lean 4. |


This repository contains the manuscript, Lean 4 formalization, and independent Python verification suite accompanying the paper *"Refuting Apollonian Ising Optimality for Every Coordination Number $q_{\max} \ge 8$"* by Nathan Orlando Gowda.

## Main Results

Building on the linear bound of Joseph and Boettcher (*Phys. Rev. E* **113**, 064113, 2026), the logarithmic Apollonian optimality conjecture $T_{\mathrm{c}} \le T_{\mathrm{c}}^*(q_{\max})$ of Joseph, Walsh, and Boettcher (*Phys. Rev. E* **114**, 024133, 2026), and the recent asymptotic $\Theta(\sqrt{q})$ / $q_{\max} = 192$ counterexample of He (Zenodo `10.5281/zenodo.24699098`, Nov. 2026), we resolve the complete low-degree regime for every integer $q_{\max} \ge 8$ and sharpen the spectral upper bound:

1. **Universal Square-Root Upper Bound (Theorem 1.1):** For every simple periodic planar lattice $G$ with $q_{\max} \ge 6$,
   $$\frac{T_{\mathrm{c}}(G)}{J} < \frac{1}{t_{\mathrm{c}}(G)} \le \rho(W(0)) \le \rho(B(0)) < \rho(A(0)) \le \sqrt{12(q_{\max} - 3)},$$
   proved via Euler's formula on the torus, Hakimi's $3$-orientation theorem, Cauchy–Schwarz, and Kac–Ward / non-backtracking domination (and sharpened asymptotically to $\sqrt{8q_{\max} - 16} + 7.75$ via Dvořák–Mohar).
2. **Constructive Square-Root Lower Bound (Theorem 1.2):** Replacing every edge of the triangular lattice by its direct bond plus $m$ parallel length-$2$ paths ($\mathcal{B}_m$, or triangulated fans $\mathcal{F}_m$) yields $q_{\max} = 6(m+1)$ with exact critical equation $K_{\mathrm{c}} + m\operatorname{artanh}(\tanh^2 K_{\mathrm{c}}) = \tfrac{1}{4}\ln 3$, giving
   $$\frac{T_{\mathrm{c}}(\mathcal{F}_m)}{J} > \frac{T_{\mathrm{c}}(\mathcal{B}_m)}{J} > \sqrt{\frac{4m}{\ln 3}} = \sqrt{\frac{2}{3\ln 3}}\,\sqrt{q_{\max} - 6} \qquad (\forall m \ge 1).$$
3. **Exact Refutation of Laves-Star Optimality at $q_{\max} = 12$ (Theorem 1.3):** An $8$-vertex-per-unit-cell convex planar triangulation $\mathcal{C}_{12}^{(2)}$ ($T_{\mathrm{c}}/J \approx 5.023827$) strictly exceeds Laves-Star ($T_{\mathrm{c}}^*(12)/J \approx 5.007050$), certified purely in exact rational arithmetic at $t_0 = 197/1000$; a $17$-vertex depth-$3$ triangulation $\mathcal{C}_{12}^{(3)}$ reaches $T_{\mathrm{c}}/J \approx 5.207067$.
4. **Complete Refutation for All Integers $q_{\max} \ge 8$ (Theorem 1.4):** Combining explicit $\sqrt{3}\times\sqrt{3}$-supercell cavity triangulations for $q \in \{8, 9, 10, 11\}$ and the complete dyadic block $q_0 \in \{12, \dots, 23\}$ (each exceeding $T_{\mathrm{c}}^*(q_0 + 1)$) with iterative triangulation and a local planar degree-bumping lemma yields a counterexample for every integer $q_{\max} \ge 8$. At $q_{\max} = 7$, a uniform $(7,7,7,3)$ triangulation reaches $T_{\mathrm{c}}/J \approx 3.910668$.

## Repository Structure

- `paper/planar_ising_tc_scaling.tex` and `paper/planar_ising_tc_scaling.pdf` — Complete manuscript.
- `lean/SpectralUpperBound.lean` — Lean 4.36.0 proofs of the universal $3$-orientation spectral bound, non-backtracking strict domination, local planar degree-bumping bounds, and dyadic tiling of $[12, \infty)$.
- `lean/CavityRefutation.lean` — Lean 4.36.0 proofs of the closed-form mid-triangle cavity transfer identity, monotonicity lemmas, exact rational certificate that $\mathcal{C}_{12}^{(2)}$ beats Laves-Star, and universal banana lower-bound inequality.
- `code/verify_planar_ising.py` — Independent Python verification suite checking straight-line $3\times 3$-patch planarity, full un-decimated Kac–Ward determinants, spectral upper bounds, the complete Table 1 dyadic block, and banana scaling for $1 \le m \le 200$.

## Reproducing the Verification

```bash
lean lean/SpectralUpperBound.lean
lean lean/CavityRefutation.lean
python code/verify_planar_ising.py
```

## License

MIT License (see `LICENSE`).

## Disclosure

AI tools were used to assist with the computations, verification code, and drafting. The author takes full responsibility for the content.
