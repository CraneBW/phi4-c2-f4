# Completion Invariance of the $\phi^4$ $c_2$ Invariant over $\mathbb{F}_4$ and Prime-Power Diagonal Formulas

This repository proves the Brown–Schnetz **$c_2$ completion conjecture over $\mathbb{F}_4$ (modulo $4$)** for all $4$-regular graphs with $n \ge 5$ vertices, establishes unconditional completion and twist invariance modulo $p^{1 + v_p(s)}$ for every prime power $q = p^s$, derives a universal assumption-free cyclic-block diagonal formula for exact point counts modulo $p^s$, exhibits sharp fixed-modulus infinite-sequence obstructions for Martin determination at $q = 4, 8, 9$ (and a $q = 25$ counterexample to the scaled-diagonal ansatz), proves prime-power completion and twist invariance of the twisted Symanzik pencil $A \prod_e x_e + B \Psi_G^2$, and provides exact SHA-256-sealed certificates plus a standalone pure **Lean 4.36.0** formalization.

## Main Results

1. **Resolution of $\mathbb{F}_4$ Completion & Twist Invariance (Theorem A & Corollary 1)**:
   For every polynomial $F \in \mathbb{Z}[x_1,\dots,x_N]$ ($N \ge 1$) of total degree $\le N$ and every prime power $q = p^s$ with $k = v_p(s)$, letting $B(r) = [x^{r\mathbf{1}}] F^r$,
   $$[F]_{p^s} \equiv (-1)^{N+1} B(p-1)^s \pmod{p^{k+1}}.$$
   Applied to any Brown denominator $D^r$ of a decompletion $G = K \setminus v$ (combined with Panzer–Yeats's prime theorem `arXiv:2304.05299` and our 5-invariant multigraph vanishing theorem), for every $4$-regular graph $K$ with $n \ge 5$ vertices (allowing multiedges and self-loops away from $v$) and every loopless vertex $v \in V(K)$:
   $$c_2^{(4)}(K \setminus v) \equiv -\bigl(\mathsf{M}(K)/2\bigr)^2 \pmod{4}.$$
   Consequently:
   - The **only possible residues** of $c_2^{(4)}(K \setminus v)$ are $\{0, 3\} \pmod{4}$ (residues $1$ and $2 \pmod 4$ never occur for $n \ge 5$).
   - **Completion invariance**, **standard twist invariance**, **double-triangle invariance**, and **cut vanishing** hold unconditionally modulo $4$ for all $n \ge 5$.
   - For every prime power $q = p^s$ and $n \ge 6$:
     $$c_2^{(p^s)}(K \setminus v) \equiv -\bigl(-c_2^{(p)}(K \setminus v)\bigr)^s \pmod{p^{1 + v_p(s)}},$$
     yielding unconditional completion, twist, and double-triangle invariance modulo $p^{1 + v_p(s)}$ (e.g., mod $4$ at $q = 4$, mod $8$ at $q = 16$, mod $9$ at $q = 27$).
   - The threshold **$n \ge 5$ is sharp**: at $n = 4$, two loopless $4$-regular multigraphs have the exact same full Martin sequence $\mathsf{M}(K^{[r]}) = (2r)!$ for all $r \ge 1$ yet $c_2^{(q)} = -1$ vs. $0$ at every $q$; allowing a self-loop away from the deleted vertex yields an explicit $4$-vertex counterexample to completion invariance at every $q$.

2. **Exact Cyclic-Block Formula Modulo $p^s$ (Theorem B)**:
   For any $F \in \mathbb{Z}[x_1,\dots,x_N]$ of total degree $\le N$ (with no smoothness, nondegeneracy, or multidegree hypotheses), set $b_j = B(p^j - 1)$ ($b_0 = 1$) and define $w_j$ by Newton's recurrence $w_j = j b_j - \sum_{i=1}^{j-1} w_i b_{j-i}$ (i.e., $\sum_{s\ge 1} w_s T^s = T B'(T)/B(T)$). Then
   $$[F]_{p^s} \equiv (-1)^{N+1} w_s \pmod{p^s}.$$
   For any Brown denominator $D^r$ ($3 \le r < m$) of a connected critical graph $G = K \setminus v$, $c_2^{(p^s)}(G) \equiv -w_s \pmod{p^s}$ (e.g., $w_2 = 2 b_2 - b_1^2$, $w_3 = 3 b_3 - 3 b_1 b_2 + b_1^3$).

3. **Finite-Digit Criterion & Exact Fixed-Modulus Obstructions (Theorem C)**:
   Via a critical-degree proof of Mellit–Vlasenko's block decomposition, the entire infinite sequence $B(t) \bmod q$ ($t \ge 0$) is uniquely determined by $B(0),\dots,B(q-1) \bmod q$.
   - For $q = 4$, $d_t = [x^{t\mathbf{1}}]\Psi_G^{2t} \equiv 0 \pmod{4}$ identically for every $t \ge 1$ and every $n \ge 5$ (while $d_1 \bmod 8$ suffices to recover $c_2^{(4)}$).
   - At $q = 8$, $(P_{4,1}, P_{7,11})$ have identical $(d_t \bmod 8)_{t \ge 0}$ and identical $(\mathsf{M}(K^{[r]}) \bmod 8)_{r \ge 1}$ yet $c_2^{(8)} = 7$ vs. $1$.
   - At $q = 9$, three same-order 8-loop primitive $\phi^4$ graphs $(P_{8,4}, P_{8,16}, P_{8,38})$ have identical $(d_t \bmod 9)_{t \ge 0}$ and identical $(\mathsf{M}(K^{[r]}) \bmod 9)_{r \ge 1}$ yet take three distinct residues $c_2^{(9)} = 8, 0, 5 \pmod 9$.
   - The natural scaled-diagonal candidate $h_j = d_{p^j - 1}/(3 p^{2j})$ agrees on all 41 eight-loop primitives at $q = 4, 8, 9$, yet fails on the 6-vertex octahedron $P_{4,1}$ at $q = 25$ (predicts $9$, true value $24 \pmod{25}$).

4. **All-Prime-Power Martin Determination of the Twisted Symanzik Pencil (Theorem D)**:
   For every prime power $q = p^s$ and every $A, B \in \mathbb{F}_q$, the affine point count $[A \prod_e x_e + B \Psi_G(x)^2]_q \pmod q$ is completely determined by $d_0,\dots,d_{q-1} \bmod q$, hence is completion- and twist-invariant at every prime power $q = p^s$.

5. **Exhaustive Census & Two-Engine Verification**:
   - All $60$ simple $4$-regular $10$-vertex graphs ($286$ vertex orbits: all $41$ eight-loop primitives $P_{8,1},\dots,P_{8,41}$ with $203$ orbits, $8$ graphs with $3$-vertex cuts, and $11$ graphs with $4$-edge cuts or disconnected components), all simple $4$-regular graphs with $5 \le n \le 9$ vertices, all $49$ five-vertex and $15$ four-vertex multigraphs (with loops allowed), $12$ higher-order multigraphs, and $9$-/$10$-loop samples ($P_{9,1}, P_{9,2}, P_{9,166}, P_{10,1}, P_{10,2}, P_{10,330}$): $349$ main-census orbits + $38$ ten-vertex-cut orbits + $95$ boundary orbits, cross-checked across $q = 2, 3, 4, 8, 9, 16$ (and $323$ orbits at $q = 25$) by independent C++ finite-field point counting and exact CRT denominator-diagonal computation, plus $538$ independently recomputed Martin numbers, $9$ explicit twists, and $30$ double-triangle witnesses.
   - All $41$ eight-loop primitives satisfy $c_2^{(q)}(K\setminus v) \equiv c_2^{(q)}(K\setminus w) \pmod q$ at $q = 4, 8, 9, 16$, with $18$ graphs taking $c_2^{(4)} = 3$ and $23$ taking $c_2^{(4)} = 0$.

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Full arXiv-ready LaTeX manuscript and compiled PDF.
- `docs/PROOF_NOTES.md`: Complete Chinese mathematical proof notes and audit tables; `docs/PROBLEM_BRIEF.md`: Stage 0 specification.
- `src/`: Exact Python + C++ (`count.cpp`, `diagonal.cpp`) computational verification suite.
- `tests/`: 42 deterministic `pytest` tests verifying all mathematical theorems, 15 SHA-256 certificates, proof hygiene, native C++ builds, and Lean 4.36.0 audit.
- `certificates/`: 15 JSON certificates sealed by `certificates/manifest.json` (SHA-256).
- `lean/`: Standalone pure **Lean 4.36.0** formalization (zero external dependencies) across 8 modules (`Phi4/{Residues,Four,PrimeField,Cycles,CutWeights,Lifting,DigitBlocks,Witness}.lean`) plus `Audit.lean` (`32/32` theorems, zero warnings, zero `sorry`, zero `Classical.choice`, zero `Lean.ofReduceBool`).

## Quick Verification

```bash
# 1. Run full Python + C++ + certificate + Lean audit test suite (42 tests, ~15s)
pytest -v

# 2. Verify code formatting/lint
ruff check src tests

# 3. Clean Lean 4.36.0 build and axiom audit (requires Lean 4.36.0 on PATH)
cd lean && lake clean && lake build && lake env lean Audit.lean
```

## Key References

- E. Panzer & K. Yeats, *Feynman symmetries of the Martin and $c_2$ invariants of regular graphs*, Combinatorial Theory **5**(1) (2025), #10, [arXiv:2304.05299](https://arxiv.org/abs/2304.05299).
- M. S. Esipova & K. Yeats, *A result on the $c_2$ invariant for powers of primes*, [arXiv:2206.06835](https://arxiv.org/abs/2206.06835).
- O. Schnetz, *Geometries in perturbative quantum field theory*, [arXiv:1905.08083](https://arxiv.org/abs/1905.08083).
- F. Brown & O. Schnetz, *A K3 in $\phi^4$*, Duke Math. J. **161** (2012), 1817–1862, [arXiv:1006.4064](https://arxiv.org/abs/1006.4064).
- F. Brown, O. Schnetz & K. Yeats, *Properties of $c_2$ invariants of Feynman graphs*, Adv. Theor. Math. Phys. **18** (2014), 323–362, [arXiv:1203.0188](https://arxiv.org/abs/1203.0188).
- S. Hu, O. Schnetz, J. Shaw & K. Yeats, *Further investigations into the graph theory of $\phi^4$-periods and the $c_2$ invariant*, Ann. Inst. Henri Poincaré D **9** (2022), 473–524, [arXiv:1812.08751](https://arxiv.org/abs/1812.08751).
- M. Vlasenko, *Higher Hasse–Witt matrices*, Indag. Math. **29** (2018), 1411–1424, [arXiv:1605.06440](https://arxiv.org/abs/1605.06440).
- A. Mellit & M. Vlasenko, *Dwork's congruences for the constant terms of powers of a Laurent polynomial*, Int. J. Number Theory **12** (2016), 313–321, [arXiv:1306.5811](https://arxiv.org/abs/1306.5811).

## License

MIT License — see [LICENSE](LICENSE).
