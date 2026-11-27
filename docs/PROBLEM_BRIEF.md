# Problem 7: $\phi^4$ Feynman Graph $c_2$ Invariant at Prime Powers ($\mathbb{F}_4$ and General $q = p^s$)

## 1. Exact Problem Statement and Novelty Verification (as of November 2026)

Let $K$ be a $4$-regular graph with $n = |V(K)| \ge 6$ vertices (allowed to have multiedges, though primitive $\phi^4$ graphs are simple and cyclically $6$-edge-connected). For any vertex $v \in V(K)$ without self-loops, its **decompletion** $G = K \setminus v$ has $n-1$ vertices, $m = 2(n-2)$ edges, and loop number (first Betti number) $\ell = n-2 = m/2$.

Associate an indeterminate $x_e$ to each edge $e \in E(G)$. The **dual Kirchhoff (first Symanzik) polynomial** is
$$\Psi_G(x) = \sum_{T} \prod_{e \notin T} x_e \in \mathbb{Z}[x_1,\dots,x_m],$$
where $T$ runs over all spanning trees of $G$ (and the Kirchhoff polynomial is $\widetilde{\Psi}_G(x) = \sum_T \prod_{e \in T} x_e$). For any prime power $q = p^s$ ($p$ prime, $s \ge 1$), let
$$\llbracket F \rrbracket_q := \bigl|\{x \in \mathbb{F}_q^N : F(x) = 0\}\bigr| \in \mathbb{Z}_{\ge 0}.$$
By Schnetz (2011) and Brown–Schnetz (`arXiv:1006.4064`), for every connected graph $G$ with $\ge 3$ vertices and $\ge 2$ edges (and trivially if disconnected), $q^2 \mid \llbracket \Psi_G \rrbracket_q$, defining the **$c_2$ invariant** as a residue modulo $q$:
$$c_2^{(q)}(G) \equiv \frac{\llbracket \Psi_G \rrbracket_q}{q^2} \pmod{q} \in \mathbb{Z}/q\mathbb{Z}.$$

### What Is Proved vs. What Is Explicitly Open (Verified Against Primary Sources)

Local primary references are already downloaded in `references/` (gitignored — do not commit them):
- `references/2304.05299_src/main.tex` — E. Panzer & K. Yeats, *Feynman symmetries of the Martin and $c_2$ invariants of regular graphs*, `arXiv:2304.05299v2` (Aug 2024; *Combinatorial Theory* 5(1), #10, 2025), plus ancillary Martin sequence data `references/2304.05299_src/anc/Martin4.txt` (all primitive $\phi^4$ graphs up to 11 loops, with $\mathsf{M}(P_{\ell,k}^{[r]})$ up to $r = 8$ at 8 loops, $r = 10$ at 7 loops, etc.).
- `references/2206.06835_src/main.tex` — M. S. Esipova & K. Yeats, *A result on the $c_2$ invariant for powers of primes*, `arXiv:2206.06835v5` (2022–2023).
- `references/1905.08083_src/main.tex` — O. Schnetz, *Geometries in perturbative quantum field theory*, `arXiv:1905.08083v3` (2019), including denominator reduction, quadratic denominator reduction, and F. Knop's Chevalley–Warning–Ax appendix for double covers.
- Additional verified literature context: Brown–Schnetz `arXiv:1006.4064`, Brown–Schnetz–Yeats `arXiv:1203.0188`, Doryn `arXiv:1508.03484` / `1610.00668`, Hu–Yeats `arXiv:2206.07223`, Schnetz `arXiv:2505.02578` (*The five-twist identity for Feynman periods*, May 2025).

**Proved in the literature:**
1. **Panzer–Yeats Theorem 1.5 / 6.2 (`2304.05299v2`)**: For every $4$-regular graph $K$ with $|V(K)| \ge 6$, every vertex $v \in V(K)$, and every **prime $p$**,
   $$c_2^{(p)}(K \setminus v) \equiv \frac{\mathsf{M}(K^{[p-1]})}{3p} \pmod{p}$$
   (meaning: for $p \neq 3$, $p \mid \mathsf{M}(K^{[p-1]})$ and $3^{-1}(\mathsf{M}(K^{[p-1]})/p) \pmod p$; for $p=3$, $9 \mid \mathsf{M}(K^{[2]})$ and $\mathsf{M}(K^{[2]})/9 \pmod 3$).
   Here $\mathsf{M}(K^{[r]})$ is the Martin invariant of the $r$-fold edge duplication $K^{[r]}$, which equals the normalized diagonal coefficient (Corollary 5.8):
   $$\mathsf{M}(K^{[r]}) = \frac{(r!)^{2(n-2)}}{(2r)!} \bigl[x_1^r \cdots x_m^r\bigr] \Psi_{K \setminus v}^{2r} = \frac{(r!)^{2(n-2)}}{(2r)!} \bigl[x_1^r \cdots x_m^r\bigr] \widetilde{\Psi}_{K \setminus v}^{2r}.$$
   Since $\mathsf{M}(K^{[r]})$ depends only on $K$ and satisfies product (3-vertex cut), twist (4-vertex cut), and planar duality identities for **every positive integer $r \ge 1$**, this settled **completion invariance** ($c_2^{(p)}(K \setminus v) \equiv c_2^{(p)}(K \setminus w) \pmod p$) and **twist invariance** for **all primes $p$**.
2. **Esipova–Yeats Theorem 1 (`2206.06835v5`)**: For every primitive divergent $G$ and every prime power $q = p^s$,
   $$c_2^{(q)}(G) \equiv (-1)^{s+1}\bigl(c_2^{(p)}(G)\bigr)^s \pmod{p}.$$
   In particular, for $q = 4$ ($p=2, s=2$), $c_2^{(4)}(G) \equiv c_2^{(2)}(G) \pmod 2$: the **low bit (mod 2)** of $c_2^{(4)}(K \setminus v)$ is already proved completion-invariant and twist-invariant.
3. **Brown–Schnetz Denominator Reduction (`1006.4064` Cor. 28 & Thm. 29; `1905.08083` Thm. `denredthm`)**: Holds **at ALL prime powers $q = p^s$ modulo $q$**:
   - Whenever $G$ is connected with $2h_1(G) \le |E(G)|$ and a $3$-valent vertex $w$ (neighbors $a,b,c$, incident edges $1,2,3$, $H = G \setminus w = K \setminus \{v,w\}$),
     $$c_2^{(q)}(G) \equiv -\llbracket D_G^3(1,2,3) \rrbracket_q = -\bigl\llbracket \Psi_H \, \Phi_H^{\{a,b\},\{c\}} \bigr\rrbracket_q \pmod{q}.$$
   - More generally, whenever the $r$-invariant $D_G^r(e_1,\dots,e_r)$ ($3 \le r < |E(G)|$) exists,
     $$c_2^{(q)}(G) \equiv (-1)^r \llbracket D_G^r(e_1,\dots,e_r) \rrbracket_q \pmod{q}.$$
   - For all **odd** prime powers $q$, Schnetz's quadratic denominator reduction (`1905.08083` §5) also gives $c_2^{(q)}(G) \equiv (-1)^{r-1} ({}^r\Psi_G^2)_q \pmod q$.
4. **Doryn (`1508.03484`)**: Planar duality $c_2^{(q)}(G) \equiv c_2^{(q)}(G^\star) \pmod q$ holds at all prime powers $q$.

**Explicitly STILL OPEN (as of November 2026):**
1. **Prime-Power Completion Conjecture** (Brown–Schnetz `1006.4064` Conj. 4; Panzer–Yeats `2304.05299v2` lines 428, 1736–1744):
   For every $4$-regular graph $K$ with $|V(K)| \ge 6$, all vertices $v, w \in V(K)$, and prime powers $q = p^s$ ($s \ge 2$):
   $$c_2^{(q)}(K \setminus v) \equiv c_2^{(q)}(K \setminus w) \pmod{q}.$$
   The **first open case** is **$q = 4$** ($\mathbb{F}_4$, modulo $4$), where only the **second binary bit** $\bigl(c_2^{(4)}(K \setminus v) - c_2^{(2)}(K \setminus v)\bigr)/2 \pmod 2$ is unknown! Next open cases: $q = 8, 9, 16, p^2, p^s$.
2. **Prime-Power Martin Determination** (Panzer–Yeats `2304.05299v2` lines 478, 1736):
   Can $c_2^{(4)}(K \setminus v) \pmod 4$ — or more generally $c_2^{(q)}(K \setminus v) \pmod q$ for $q = p^2$ or all $q = p^s$ — be expressed **purely in terms of the Martin sequence** $\mathsf{M}(K^\bullet) = (\mathsf{M}(K^{[1]}), \mathsf{M}(K^{[2]}), \dots)$ (or the diagonal sequence $d_r = [x^r]\Psi_{K \setminus v}^{2r}$)?
   Note that **any** formula expressing $c_2^{(q)}(K \setminus v) \pmod q$ solely in terms of $\mathsf{M}(K^\bullet)$ **immediately proves**:
   - Prime-power **completion invariance** at $q$,
   - Prime-power **twist invariance** at $q$,
   - Prime-power **3-vertex-cut (product) and 4-edge-cut vanishing** at $q$,
   - Prime-power **planar duality** at $q$!
3. **Prime-Power Twist, Double-Triangle, and Schnetz Conjecture 2**:
   - Does $c_2^{(q)}$ satisfy twist invariance ($c_2^{(q)}(K_1 \setminus v) \equiv c_2^{(q)}(K_2 \setminus w) \pmod q$) and double-triangle invariance modulo $q$ for $q = 4, 8, 9, \dots$?
   - Does Schnetz's Conjecture 2 (`1905.08083` Conj. 2: $c_2^{(p)}(G_1) \equiv c_2^{(p)}(G_2) \pmod p$ for all primes $p \implies c_2^{(q)}(G_1) \equiv c_2^{(q)}(G_2) \pmod q$ for all prime powers $q$) hold, and how do graphs like $P_{8,36}$ and $P_{8,37}$ (which both have $c_2^{(2)} = 1$ yet $c_2^{(8)} \equiv +1$ vs $-1 \pmod 8$) behave at $q = 4$ and $q = 9$?

---

## 2. Critical Mathematical Observations and Anti-Tunnel-Vision Attack Strategy

### Crucial Warning on Small Graphs (Polynomial Point Counts!)
For every graph $G$ with fewer than $14$ edges ($|E(G)| \le 12$, i.e., $4$-regular completions $K$ with $|V(K)| \le 8$, $\ell \le 6$ loops), $\llbracket \Psi_G \rrbracket_q$ is a **polynomial** in $q$ (Schnetz 2011; `2304.05299` line 1705). Whenever $\llbracket \Psi_G \rrbracket_q = \sum_i c_i(G) q^i \in \mathbb{Z}[q]$, $c_2^{(q)}(G) \equiv c_2(G) \pmod q$ for a single fixed integer $c_2(G)$, so completion invariance at infinitely many primes ALREADY determines $c_2(G)$ and trivially implies completion invariance at all prime powers!
- Even at $\ell = 7$ loops ($|V(K)| = 9$, $m = 14$ edges), all $11$ primitive $\phi^4$ graphs $P_{7,1},\dots,P_{7,11}$ are known to be linearly reducible / have polynomial point counts (though **non-primitive** or general $4$-regular multigraphs at $n = 8, 9$ should still be checked!).
- Genuine **non-polynomial** $\phi^4$ graphs (K3 surfaces, modular forms, Calabi–Yau varieties) begin at **$\ell = 8$ loops** ($|V(K)| = 10$, $m = 16$ edges — famously $P_{8,37}$ is the Brown–Schnetz K3 graph; $P_{8,30}, P_{8,31}, P_{8,35}, P_{8,36}, P_{8,37}, P_{8,38}, P_{8,39}, P_{8,40}, P_{8,41}$ include modular/non-polynomial geometries!) and proliferate at $\ell = 9, 10$ loops ($|V(K)| = 11, 12$, $m = 18, 20$ edges)!
- **Therefore**: Any empirical test or counterexample search MUST reach **$\ell = 8, 9, 10$ loops** (especially graphs with non-polynomial $c_2$ AND multiple non-isomorphic decompletions $K \setminus v \not\cong K \setminus w$, including pairs of non-adjacent vertices and vertices in distinct automorphism orbits)!

### Why Naive Chevalley–Warning Fails Modulo $q = p^s$ — And Concrete Paths Beyond It

Esipova–Yeats (`2206.06835` Lemma 3) observed that summing $1 - F(x)^{q-1}$ over $\mathbb{F}_q^n$ only works modulo $p = \mathrm{char}(\mathbb{F}_q)$, not modulo $q = p^s$. There are **FOUR** genuinely distinct mathematical avenues to break past the mod-$p$ barrier (do NOT lock onto only one; test and combine them!):

#### Avenue 1: Teichmüller / Galois-Ring / Witt-Vector Lift of Chevalley–Warning Modulo $q = p^s$
Consider the unramified ring $W_s(\mathbb{F}_q) \cong \mathbb{Z}_p[\zeta_{q-1}]/p^s$ (for $q = 4$, this is the Galois ring $\mathrm{GR}(4,2) = (\mathbb{Z}/4\mathbb{Z})[\omega]/(\omega^2+\omega+1)$ of order $16$, with Teichmüller set $T = \{0, 1, \omega, \omega^2\}$).
- For any $z \in \mathbb{Z}_p[\zeta_{q-1}]$, write $M_q := p^{s-1}(q-1)$ (for $q=4$, $M_4 = 2 \cdot 3 = 6$; for $q=8$, $M_8 = 4 \cdot 7 = 28$; for $q=9$, $M_9 = 3 \cdot 8 = 24$).
  - If $p \mid z$, then $z^{M_q} \equiv 0 \pmod{p^s}$ (check $p=2, s \ge 2$: $M_q = 2^{s-1}(2^s - 1) \ge s$ always!).
  - If $p \nmid z$, then $z^{q-1} \in 1 + p\mathbb{Z}_p[\zeta_{q-1}]$, and raising to the $p^{s-1}$-th power gives $z^{p^{s-1}(q-1)} \equiv 1 \pmod{p^s}$! (Verify carefully for $p=2$: $(1 + 2u)^2 = 1 + 4(u+u^2) \equiv 1 \pmod 4$, and by induction $(1 + 2u)^{2^{s-1}} \equiv 1 \pmod{2^s}$ for all $s \ge 1$!)
- Furthermore, over $T = \{0\} \cup \mu_{q-1}$, the exact power sum in $\mathbb{Z}[\zeta_{q-1}]$ is:
  $$\sum_{t \in T} t^k = \begin{cases} q & \text{if } k = 0, \\ q - 1 & \text{if } k > 0 \text{ and } (q-1) \mid k, \\ 0 & \text{otherwise.} \end{cases}$$
- **Immediate Exact Congruence Modulo $q$** for ANY polynomial $F \in \mathbb{Z}[x_1,\dots,x_N]$ ($N \ge 1$):
  $$\llbracket F \rrbracket_q \equiv \sum_{x \in T^N} \bigl(1 - F(x)^{M_q}\bigr) \equiv -\sum_{\substack{\alpha \in ((q-1)\mathbb{Z}_{>0})^N}} (q-1)^N [x^\alpha] F^{M_q} \equiv (-1)^{N+1} \sum_{\substack{\alpha \in ((q-1)\mathbb{Z}_{>0})^N}} [x^\alpha] F^{M_q} \pmod{q}!$$
  *(Double-check the case where $F$ has a constant term or some $\alpha_i = 0$: any term with $z(\alpha) \ge 1$ zeros in $\alpha$ carries a factor $q^{z(\alpha)} \equiv 0 \pmod q$, so it vanishes identically mod $q$!)*
- **LOOK AT WHAT THIS GIVES FOR $q = 4$ ($M_4 = 6$) ON $D_G^3 = \Psi_H \Phi_H^{ab,c}$** (homogeneous of degree $N = m-3$ in $N$ variables, each variable having degree $\le 2$ in $D_G^3$):
  $$c_2^{(4)}(G) \equiv -\llbracket D_G^3 \rrbracket_4 \equiv (-1)^N \sum_{\substack{b \in \{1,2,3,4\}^N \\ \sum_{i=1}^N b_i = 2N}} \bigl[x_1^{3b_1} \cdots x_N^{3b_N}\bigr] \bigl(\Psi_H \Phi_H^{ab,c}\bigr)^6 \pmod{4}!$$
  Notice:
  - The diagonal term $b = (2,2,\dots,2)$ is $[x_1^6 \cdots x_N^6] (D_G^3)^6$, which is a pure diagonal coefficient (related to $N_{6,6}$ and $\mathsf{M}(K^{[6]})$!).
  - What about the **non-diagonal** terms $b \neq (2,\dots,2)$?! Do they cancel modulo $4$, reduce to diagonals via $2$-adic Lucas / multinomial congruences / Prüfer / edge-duplication symmetries, OR reduce to a combination of $\mathsf{M}(K^{[r]})$?!
  - Even better: what happens if you apply the Teichmüller lift to $\Psi_G$ **directly** (mod $q^3$, i.e. mod $64$ for $q=4$, or via $W_3(\mathbb{F}_4)$ / Dwork–Katz!) OR to $D_G^5$ / $D_G^r$?!

#### Avenue 2: $p$-adic Cohomology, Dwork Crystals, Higher Hasse–Witt Matrices, and the Martin Sequence $\mathsf{M}(K^\bullet)$
Wait: **DON'T** stop at $F^{M_q}$! Remember Panzer–Yeats's explicit hint (`2304.05299v2`, line 478):
> *"The determination of $c_2$ at prime powers, the Hepp bound, and the period integral, all in terms of only the Martin sequence, are work in progress with Francis Brown."*
Think deeply about WHY Francis Brown, Erik Panzer, and Karen Yeats expect $c_2^{(q)}(K \setminus v) \pmod q$ to be determined **purely by the Martin sequence** $\mathsf{M}(K^{[r]})$!
- Recall: $d_r(G) := [x_1^r \cdots x_m^r] \Psi_G^{2r} = \frac{(2r)!}{(r!)^m} \mathsf{M}(K^{[r]})$ are the diagonal Taylor coefficients of $1/(1 - t \Psi_G)$ (and also $e_r(G) := [x_1^r \cdots x_m^r] \Psi_G^r$? Wait: $\deg \Psi_G = m/2$, so $[x_1^r \cdots x_m^r] \Psi_G^{2r}$ is the ONLY balanced power!).
- Wait: **what about $c_2^{(p^s)}(G) \pmod{p^s}$ via the Frobenius / Zeta function / Cartier operator / Gauss–Manin / Dwork–Katz–Vlasenko higher Hasse–Witt congruences**?
  - For a prime $p$, $c_2^{(p)}(G)$ is related to the coefficient $d_{p-1}$ (via $\frac{\mathsf{M}(K^{[p-1]})}{3p} \pmod p$, and via Lemma `lem:c2-from-diag`: $[x_1^{p-1} \cdots x_m^{p-1}] \Psi_G^{2(p-1)} \equiv -3p^2 c_2^{(p)}(G) \pmod{p^3}$!).
  - **TEST THIS HYPOTHESIS IMMEDIATELY!**
    What is $[x_1^{q-1} \cdots x_m^{q-1}] \Psi_G^{2(q-1)}$ (i.e. $\mathsf{M}(K^{[q-1]})$!) modulo powers of $p$ when $q = p^s$ (starting with $q = 4$, $r = 3$, $\mathsf{M}(K^{[3]})$; and $q = 8$, $r = 7$, $\mathsf{M}(K^{[7]})$; and $q = 9$, $r = 8$, $\mathsf{M}(K^{[8]})$)?!
    Wait:
    - Does $\mathsf{M}(K^{[3]})$ modulo $2^k$ (or a polynomial/rational combination of $\mathsf{M}(K^{[1]}), \mathsf{M}(K^{[2]}), \mathsf{M}(K^{[3]}), \dots$, or $d_r$ for $r = 1, 2, 3, \dots$) determine $c_2^{(4)}(K \setminus v) \pmod 4$?!
    - Wait: recall **Dwork's / Beukers–Vlasenko's theorem** for $1$-parameter families or **Katz's / Ax–Katz / Witt-vector trace formulas**!
      For a hypersurface $X = \{F = 0\} \subset \mathbb{G}_m^n$ or $\mathbb{A}^n$ of degree $d = n$ (or $d = m/2$ with $\Psi_G^2$!), the number of points over $\mathbb{F}_{p^s}$ is given by the trace of the $s$-th power of Frobenius $\mathrm{Tr}(\mathrm{Frob}_p^s)$ on rigid/crystalline cohomology!
      Wait: if $X$ is a $1$-dimensional or $2$-dimensional motive (like a modular form of weight $k$, $a_p = -c_2^{(p)}$), then by the Hecke / Euler factor $1 - a_p T + \chi(p) p^{k-1} T^2$:
      $$a_{p^2} = a_p^2 - 2 \chi(p) p^{k-1} \equiv a_p^2 \pmod{p^{k-1}}!$$
      **WHOA!! WAIT A SECOND!! STOP AND CHECK THAT!!**
      If $k \ge 3$ (Schnetz's Conjecture `nowt2` says every modular $\phi^4$ graph has weight $k \ge 3$!), then for a modular form of weight $k \ge 3$:
      $$\text{For } q = p^2: \quad a_{p^2} = a_p^2 - 2\chi(p)p^{k-1} \equiv a_p^2 \pmod{p^2} \quad (\text{since } k-1 \ge 2)!!$$
      Wait — what about $q = 4$ ($p = 2, s = 2$)?! If $k = 3$, then $2 \chi(2) 2^{3-1} = 8 \chi(2) \equiv 0 \pmod 4$ (and even for $k = 2$, $2 \chi(2) 2^1 = 4 \chi(2) \equiv 0 \pmod 4$!!)!
      WAIT A MINUTE!! What about **bad reduction** at $p = 2$, or **non-modular / K3 / higher-dimensional** motives, OR **weight-0 / Legendre-symbol** $c_2$ invariants?!
      Check **Legendre symbols** (Table 3 of `1905.08083`, e.g., $-c_2^{(q)} = (-3/q)$ or $(-4/q)$ or $(2/q)$ or $(5/q)$):
      - For ANY Dirichlet character / Legendre symbol $\chi(q) = (D/q)$ over $\mathbb{F}_q$ with $q = p^2$:
        Every element of $\mathbb{F}_p$ is a SQUARE in $\mathbb{F}_{p^2}$, so for odd $p \nmid D$, $(D / p^2) = +1 = (D/p)^2$!
        Wait: what at $q = 4$?! For $D = -3$, $-c_2^{(q)} = (-3/q)$:
        Check the Dodgson pair $(x+y+z)(xy+xz+yz)$ at $q = 2$ and $q = 4$!!
        At $q = 2$: $x+y+z = 0$ and $xy+xz+yz = 0 \implies$ only $(0,0,0)$ and $(1,1,1)$? Check!
        At $q = 4$: $x+y+z = 0$ and $xy+xz+yz = 0$ has $x^2 + xy + y^2 = 0 \implies (x - \omega y)(x - \omega^2 y) = 0$!!
        Over $\mathbb{F}_2$, $x^2 + xy + y^2 = 0$ has only $(0,0)$, so $c_2^{(2)} \equiv 0 \pmod 2$ (wait: check exact point count!).
        Over $\mathbb{F}_4$, $x^2 + xy + y^2 = (x+\omega y)(x+\omega^2 y) = 0$ SPLITS! Its solutions $(x,y,z)$ with $z = x+y$ are: $(0,0,0)$ plus $6$ nonzero solutions ($y \in \mathbb{F}_4^\times$, $x \in \{\omega y, \omega^2 y\}$), total $7 \equiv 3 \equiv -1 \pmod 4$, vs at $q=2$: only $(0,0,0)$, total $1 \equiv 1 \pmod 2$!
        Wait: $1 \pmod 2$ vs $3 \equiv -1 \pmod 4$!!
        LOOK AT THAT: $c_2^{(2)} \equiv 1 \pmod 2$ and $c_2^{(4)} \equiv -1 \pmod 4$ — they agree mod $2$, AND the sign at $q=4$ is $-1 \pmod 4$, whereas for $K_5$ ($c_2^{(q)} \equiv -1 \pmod q$) we ALSO have $c_2^{(2)} \equiv 1 \pmod 2$ and $c_2^{(4)} \equiv -1 \pmod 4$!
        Wait: what about $D = 5$ or $D = -4$ or $P_{8,36}$ vs $P_{8,37}$ at $q = 4$?!
        COMPUTE THEM IMMEDIATELY! Never guess when exact computation over $\mathbb{F}_4$ takes milliseconds!

#### Avenue 3: Exact Computational Exploration & Counterexample Hunt (Two Independent Engines!)
Before committing to a proof strategy, build **TWO completely independent exact $c_2^{(q)}$ engines** (and cross-validate them thoroughly!):
1. **Engine A (Direct Denominator Reduction + Fast C++ Exact $\mathbb{F}_q$ Point Counter)**:
   - Given any $4$-regular graph $K$ and vertex $v$:
     - Compute the $3$-invariant $D_{K \setminus v}^3 = \Psi_H \Phi_H^{ab,c}$ (and $5$-invariant $D^5$, and iterate Brown's denominator reduction $D^r \mapsto D^{r+1}$ as far as linear factorization goes, preserving $c_2^{(q)}(K \setminus v) \equiv (-1)^r \llbracket D^r \rrbracket_q \pmod q$ for **ALL** prime powers $q$!).
     - Compile a fast C++ exact point counter over $\mathbb{F}_4, \mathbb{F}_8, \mathbb{F}_9, \mathbb{F}_{16}, \mathbb{F}_{25}$ (using bit-packed $\mathbb{F}_4$/$\mathbb{F}_8$ arithmetic, homogeneity reduction $x_1 \in \{0,1\}$, and linearity/quadratic evaluation in the last variable!).
     - Cross-check directly against the raw Kirchhoff/Symanzik definition $\llbracket \Psi_{K \setminus v} \rrbracket_q / q^2 \pmod q$ on small graphs ($|V(K)| \le 8$) so there is ZERO possibility of a sign or convention error!
2. **Engine B (Exact Polynomial / Teichmüller / Diagonal / Martin Engine)**:
   - Directly compute the Teichmüller extraction $\sum_{b} [x^{3b}] (D^3)^6 \pmod 4$ on small/medium graphs AND verify it agrees with Engine A on every single case!
   - Implement exact Martin invariants $\mathsf{M}(K^{[r]})$ (via both the Martin transition recursion and diagonal extraction, cross-checked against `references/2304.05299_src/anc/Martin4.txt`!).
   - Enumerate/construct:
     - **ALL** 4-regular simple graphs (and selected 4-regular multigraphs) for $n = 6, 7, 8, 9$ vertices,
     - **ALL** 41 primitive $\phi^4$ graphs at $\ell = 8$ loops ($n = 10$ vertices, $P_{8,1}$ through $P_{8,41}$, including K3/modular/unexplained pairs $P_{8,30}, P_{8,36}, P_{8,31}, P_{8,35}, P_{8,37}, P_{8,41}$!),
     - **Non-isomorphic decompletions** at $\ell = 9$ and $\ell = 10$ loops ($n = 11, 12$, especially non-polynomial / high-Martin / low-symmetry graphs, plus twists and Schnetz's 5-twists if constructible!).
   - **Check systematically**:
     1. Does $c_2^{(4)}(K \setminus v) \pmod 4$ EVER differ between two vertices $v, w \in V(K)$? (Also check $q = 8, 9, 16$!)
     2. Does $c_2^{(4)}(K_1 \setminus v) \pmod 4$ EVER differ across a twist? Across a double-triangle? Across the unexplained pairs $(P_{8,30}, P_{8,36})$ and $(P_{8,31}, P_{8,35})$?
     3. What is the **EXACT empirical relationship** between $c_2^{(4)}(K \setminus v) \pmod 4$ (and $c_2^{(8)} \pmod 8$, $c_2^{(9)} \pmod 9$) and the Martin sequence $\mathsf{M}(K^{[1]}), \mathsf{M}(K^{[2]}), \mathsf{M}(K^{[3]}), \dots$ (or diagonal coefficients $d_r$)?
        - **Specifically test** $\mathsf{M}(K^{[3]})$ modulo $2^k$, $\mathsf{M}(K^{[1]})$ modulo $2^k$, $\mathsf{M}(K^{[2]})$ modulo $2^k$, and Dwork/Stienstra/Vlasenko combinations of $d_r$!
        - **Specifically check** if $c_2^{(4)}(K \setminus v) \pmod 4$ can take BOTH values $\{0, 2\}$ (when $c_2^{(2)} = 0$) and BOTH values $\{1, 3\}$ (when $c_2^{(2)} = 1$) across $\phi^4$ graphs! (Wait: remember $K_5$ has $c_2^{(4)} \equiv 3 \pmod 4$, whereas what graphs have $c_2^{(4)} \equiv 1 \pmod 4$ or $c_2^{(4)} \equiv 2 \pmod 4$? Finding explicit graphs achieving ALL 4 residues $\{0, 1, 2, 3\} \pmod 4$ is essential to test any candidate formula non-vacuously!)

#### Avenue 4: Exact Proof Construction (Whichever Truth the Evidence Reveals!)
Depending on what the exact computations and algebra reveal:
- **Outcome 1 (Positive Breakthrough — Prime-Power Completion / Martin Formula!)**:
  - Prove an exact theorem settling $c_2^{(4)}(K \setminus v) \pmod 4$ (and push as far as possible: $q = 2^s$, $q = p^2$, or **ALL prime powers $q = p^s$**!) — either:
    - Expressing $c_2^{(q)}(K \setminus v) \pmod q$ in terms of the Martin sequence $\mathsf{M}(K^\bullet)$ / diagonal coefficients / a completion-and-twist-invariant Martin-like recursion, **OR**
    - Directly proving completion invariance $c_2^{(q)}(K \setminus v) \equiv c_2^{(q)}(K \setminus w) \pmod q$ (and twist/product/double-triangle invariance) via a Teichmüller / Witt-vector / $p$-adic cohomology / denominator-reduction / Prüfer-bijection argument!
  - Make sure every single hypothesis is sharp (e.g. vertex count lower bound $n \ge 6$ or $n \ge 5$, multiedges/self-loops, whether primitive/c6ec is needed or all 4-regular graphs work!).
- **Outcome 2 (Counterexample Breakthrough!)**:
  - If ANY $4$-regular graph $K$ ($|V(K)| \ge 6$) has $c_2^{(q)}(K \setminus v) \not\equiv c_2^{(q)}(K \setminus w) \pmod q$ for $q = 4$ (or $q = 8, 9$), certify it via TWO independent exact methods (direct point count + denominator reduction + Teichmüller extraction), check whether it is primitive c6ec or non-primitive, and characterize the exact obstruction!
- **Outcome 3 (Exact Structural / Partial-to-Complete Theorems if Full General $q$ Has a Genuine Barrier)**:
  - Even if full $q = p^s$ hits a deep obstruction, do NOT settle for weak heuristics: prove **unconditional, sharp, publication-grade theorems** (for instance: full $q = 4$ completion & twist invariance, OR exact Teichmüller/Witt-vector representation + exact Martin congruences + sharp classification of when diagonal terms suffice + exact resolution of $c_2^{(4)}$ across all $\ell \le 8$ (and beyond) + exact families/operations like double-triangle, 4-edge cuts, 3-vertex cuts, twists, and exact obstruction pinpointing where prime-power lifts genuinely diverge from primes!).

---

## 3. Environment, Deliverables, and Verification Standards

### Environment
- Workspace: `/home/ran/问题/phi4-c2-f4`
- Python venv: `/home/ran/问题/phi4-c2-f4/.venv/bin/python` (`pytest 9.2.0`, `sympy 1.14.0`, `python-flint 0.9.0`, `numpy 2.5.5`, `networkx 3.7`, `mpmath 1.3.0`)
- C/C++ compilers: `/usr/bin/g++`, `/usr/bin/gcc` (use `-O3 -march=native` for fast exact $\mathbb{F}_q$ point-counting/enumeration; put clean C/C++ source in `src/` or `native/` if used, and ensure tests compile or run cleanly and reproducibly!).
- Lean 4.36.0 toolchain: `/home/ran/问题/.elan/toolchains/leanprover--lean4---v4.36.0/bin` (`lean`, `lake`). Add to `PATH` when building/checking Lean.

### Required Repository Structure & Deliverables (NO `git commit` / `git push` by Codex)
1. **`docs/PROOF_NOTES.md`**:
   - Complete, self-contained, publication-grade mathematical exposition of all definitions, lemmas, main theorems, proofs, and exact computational tables/certificates.
   - Check carefully that there are ZERO corrupted escape sequences or control characters in LaTeX math (add a unit test checking `docs/PROOF_NOTES.md` for balanced math delimiters and absence of control chars!).
   - Be 100% honest and crisp about what is formally proved vs. computationally verified vs. still open.
2. **`src/` & `tests/`**:
   - Clean, modular, exact Python (and optional fast C++ with Python bindings/subprocess wrapper) implementation of:
     - Kirchhoff/Symanzik & spanning forest polynomials,
     - Brown's denominator reduction ($D^3, D^4, D^5, \dots$),
     - TWO independent exact $c_2^{(q)}$ evaluators (raw Kirchhoff $\llbracket \Psi_G \rrbracket_q / q^2 \pmod q$ on small graphs, denominator-reduction exact $\mathbb{F}_q$ point counting, AND Teichmüller / Galois-ring coefficient extraction!),
     - Exact Martin invariant & sequence engine cross-checked against Panzer–Yeats's data,
     - Automated verification of every theorem, lemma, edge case, and graph census claimed in `docs/PROOF_NOTES.md`.
   - Full `pytest -v` test suite passing 100% cleanly and deterministically (avoid excessive runtime; keep core `pytest -v` fast, e.g. under 1–2 minutes, while heavy census outputs are cached/certified cleanly with exact verification scripts).
3. **`certificates/`**:
   - JSON certificates + `certificates/manifest.json` with SHA-256 digests of every exact computational table/witness (e.g., all $\ell \le 8$ primitive $\phi^4$ graphs and all their non-isomorphic decompletions with exact $c_2^{(2)}, c_2^{(4)}, c_2^{(8)}, c_2^{(9)}$, Martin invariants, and cross-checks!).
4. **`lean/` (Standalone Pure Lean 4.36.0 Formalization — Zero External Dependencies)**:
   - Clean `lean/lakefile.toml` + `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`) + modular Lean 4 library + `lean/Audit.lean` (`#print axioms` on every exported theorem!).
   - Formalize the **core algebraic & combinatorial theorems** in pure Lean 4.36.0 (e.g., the Galois-ring / Teichmüller indicator theorem over $\mathbb{Z}[\omega]/4\mathbb{Z}[\omega]$ and general $W_s(\mathbb{F}_q)$, exact power-sum orthogonality over $T = \{0,1,\omega,\omega^2\}$, exact mod-4 / mod-$q$ polynomial point-count extraction identities, exact denominator-reduction / Dodgson / Martin algebraic identities proved in the paper, and exact small-graph/witness evaluations!).
   - **Strict Lean hygiene**:
     - `lake clean && lake build && lake env lean Audit.lean` must exit 0 with **0 warnings**, **0 `sorry`**, **0 `admit`**, **0 custom axioms**, **0 `Classical.choice`**, **0 `Lean.ofReduceBool`** (only standard constructive axioms `propext`, `Quot.sound` at most — or zero axioms!).
5. **Do NOT commit or push to Git, and do NOT modify anything inside `references/`**. Antigravity will independently audit all proofs, tests, certificates, and Lean builds, write the final arXiv LaTeX paper (`paper/main.tex` -> `paper/main.pdf`), and publish the GitHub repository.
