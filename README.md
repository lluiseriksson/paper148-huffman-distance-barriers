# Paper 148: Exact Dipole Inner-Product Geometry, Sharp $K = 16$ Phase Transitions, Uniform-Sign Collapse, Odd-$K$ Cyclotomic Dichotomies, and Global Minimax Radii for Huffman Sequences

**Author:** Lluis Eriksson (Independent Researcher, ORCID: [0009-0006-7494-9040](https://orcid.org/0009-0006-7494-9040))  
**Date:** November 28, 2026  
**Repository:** `https://github.com/lluiseriksson/paper148-huffman-distance-barriers` (tag `v1.0.1`)  
**Licenses:** MIT (code, Lean 4 formal proofs, tests, scripts) / CC-BY-4.0 (manuscript & figures)  
**Primary Reference:** P. Huggins, A. Şahin, and E. Erkip, *On the Distance Properties of Huffman Sequences*, `arXiv:2611.34807v1` [cs.IT], 25 Nov 2026.

**`MANIFEST SHA-256`:** `5d22c0012d4cc4d2314a12eb722bb82b97ea44f7eb7e2ebd4a0ac8544a0beff8`

## Main Theorems

1. **Theorem 1 — Exact Dipole Inner-Product Law, Sharp $K = 16$ Refutation, and Universal $O(1/K)$ Ceiling:**
   - Derives the exact closed-form dipole inner product $I_{\mathbf{e}_0-\mathbf{e}_m}(R)$ via Cauchy residue calculus on $|z|=1$ and its factored squared modulus, proving strict monotonicity in $1 - \cos(2\pi m/K)$ ($m=1$ maximizes $|I_{\mathbf{e}_0-\mathbf{e}_m}(R)|$ for all $R>1, K\ge 2$, uniquely up to dihedral reflection $m \leftrightarrow K-m$).
   - Proves that at the even-$K$ crossover root $R_0 \in (1,3)$ of $p_K(R) = R^{2K} - R^{2K-1} - 4R^K - R + 1$, $|I_{\mathbf{s}_2}(R_0)| > |I_{\mathbf{e}_0}(R_0)| = |I_{\mathbf{s}_a}(R_0)|$ holds iff $u_{\mathrm{crit}}(R_0) > 1 - \cos(2\pi/K)$, failing for every even $K \in \{2,4,\dots,14\}$ ($K=14$ ratio $0.9564 < 1$; $K=2$ exact tie) and holding strictly for every even $K \ge 16$ ($K=16$ ratio $1.0096 > 1$, bridged unconditionally to all $K \ge 34$).
   - Establishes the non-asymptotic minimax ceiling $\sup_{R>1} d_{\min}^2(R) < 7E/K$ for all $K \ge 2$ and exact asymptotic limit $C_* E = f_2(x_*) E \approx 6.26130 E < 2\pi E$ (attained strictly above the crossing $x = \pi$ at $x_* \approx 3.20820$).
2. **Theorem 2 — Universal Uniform-Sign Hamming-Weight Collapse & General Residue Formula:**
   - Proves that every uniform-sign pattern $\mathbf{s} \in \{0,1\}^K$ or $\{0,-1\}^K$ of weight $w = \|\mathbf{s}\|_1$ satisfies $I_{\mathbf{s}}(R) = E(R^{K-w}+R^{-(K-w)})/(R^K+R^{-K})$ independent of support, collapsing all $2(2^K-1)$ nonzero uniform-sign patterns onto $K$ real rational curves.
   - Derives the general residue formula for arbitrary $\mathbf{s} \in \{-1,0,1\}^K$, exhibits the $K=4$ non-dihedral collapse $(-1,-1,0,0) \equiv (-1,0,-1,0)$ and a $K=6$ mixed-vs-uniform collision $(-1,0,0,0,-1,1) \equiv (-1,-1,-1,-1,-1,0)$, and tightens distinct-distance upper bounds strictly below Dihedral orbit counts.
3. **Theorem 3 — Complete Odd-$K$ Arithmetic Dichotomy & Cyclotomic Galois Vanishing-DFT Bound:**
   - Using irreducibility of $\Phi_q(X)$ over $\mathbb{Q}$, proves the sharp bound $m_0(\mathbf{s}) \le K/p_{\min}(K)$ for every nonzero balanced pattern $\mathbf{s}$, with equality iff $\mathbf{s}$ has minimal period $p_{\min}(K)$.
   - Separates composite odd $K$ ($d_{\min}^2(R) = \Theta_K(R^{-2K/p_{\min}(K)})$, e.g. $\Theta(R^{-6})$ at $K=9$) from every odd prime $K = p \ge 3$ ($d_{\min}^2(R) = \Theta_p(R^{-2})$, with exact coefficients for $K=3,5$ and twin-dipole $O(p^{-4}R^{-2})$ suppression for all odd primes $p \ge 5$).
4. **Theorem 4 — Exact Global Minimax Radii ($K=2,3,4$) & Unphased vs. Phase-Invariant Separation:**
   - Proves unconditional global minimax optimality over all $D_K \times \mathbb{Z}_2$ orbits at $R_* = \varphi^2$ ($I = 3E/7$, $d_{\min}^2 = 8E/7$) for $K=2$, $R_*^2 + R_*^{-2} = (5+\sqrt{29})/2$ ($|I|^2 = (37+6\sqrt{29})E^2/325$) for $K=3$, and $R_0 = \rho^2$ (plastic ratio squared) for $K=4$, plus unbounded unphased-vs-phase-invariant separation on anti-palindromic patterns.

## Artifacts & Verification

| Artifact | Path | Verification |
|---|---|---|
| Lean 4.36.0 formalization (20 theorems `thm01`–`thm20`) | [`lean/HuffmanDistanceBarriers.lean`](lean/HuffmanDistanceBarriers.lean) | `lean -DwarningAsError=true lean/HuffmanDistanceBarriers.lean` (exit 0, 0 warnings, 0 `sorry`, 0 `Classical.choice`) |
| AST-audited zero-float $\mathbb{Q}$/cyclotomic verifier (`C01`–`C16`) | [`verification/verify_huffman_distances.py`](verification/verify_huffman_distances.py) | `python verification/verify_huffman_distances.py` (0 float violations, `MANIFEST SHA-256: 5d22c0012d4cc4d2314a12eb722bb82b97ea44f7eb7e2ebd4a0ac8544a0beff8`) |
| Adversarial test suite (69 pytest checks) | [`tests/test_adversarial.py`](tests/test_adversarial.py) | `pytest -v tests/test_adversarial.py` (69/69 passed) |
| 300-DPI figure generator & PNGs | [`scripts/generate_figures.py`](scripts/generate_figures.py), [`paper/figures/`](paper/figures) | `python scripts/generate_figures.py` |
| Manuscript & bibliography | [`paper/main.tex`](paper/main.tex), [`paper/references.bib`](paper/references.bib), [`paper/main.pdf`](paper/main.pdf) | `tectonic -X compile --keep-logs paper/main.tex` (exit 0, 0 warnings) |

## Quickstart

```bash
lean -DwarningAsError=true lean/HuffmanDistanceBarriers.lean
python verification/verify_huffman_distances.py
pytest -v tests/test_adversarial.py
python scripts/generate_figures.py
tectonic -X compile --keep-logs paper/main.tex
```
