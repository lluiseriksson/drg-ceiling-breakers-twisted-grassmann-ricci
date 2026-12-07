# Breaking and Closing the Quantum Ricci Triangle Ceiling on Distance-Regular Graphs (`ARR-2026-7P63PBWP1H9E5S2S`)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR Persistent Record:** https://airr.science/papers/ARR-2026-7P63PBWP1H9E5S2S/  
**License:** Code (MIT), Manuscript (CC-BY-4.0)

## Highlights
1. **First $c_2 \ge 2$ Ceiling Breakers Across $D = 2, 3, 4$:** Exact characterization $x(a_1 - x) > 2(1 - 1/v)$ at $c_2 = 2$, proving that **Conway--Smith ($63$v, $D = 4, c_2 = 2$)** and **Hall--Doro ($65$v, $D = 3, c_2 = 2$)** strictly break the universal triangle ceiling at $\kappa_{\mathrm{BE}}^{\mathrm{cb}} = 3/4 < 3/4 + 1/v$ (while $\overline{T(7)}$ saturates at $67/84$), AND that the $231$-vertex **Cameron strongly regular graph** $\mathrm{srg}(231, 30, 9, 3)$ ($D = 2, c_2 = \mu = 3$, constructed from the $77$ hexads of $S(3, 6, 22)$ in $[24, 12, 8]$) strictly breaks the ceiling at $\kappa_{\mathrm{BE}}^{\mathrm{cb}} = 19/12 < 2083/924$ (deficit $-155/231$, multiplicity $5$).
2. **Complete Latin-Square $L_g(n)$ and Steiner $S(2, K, V)$ Closure + Exhaustive $\mu \ge 2$ SRG Audit ($v \le 2000$):** Clique decomposition + Weyl bound + concave parabola endpoint closure prove unconditional ceiling saturation across all $L_g(n)$ and $S(2, K, V)$ despite $\mathcal{M} < 0$. Exhaustive scan across all $\mu \in [2, 1001]$ up to $v \le 2000$ partitions all $136$ feasible $\mathcal{M} < 0$ SRG tuples into $124$ unique geometric graphs (Connor--Hoffman, Shrikhande, Bose--Bruck), $1$ resolved $D = 2, \mu = 3$ ceiling breaker (Cameron), and $11$ unclassified/open tuples ($10$ with $\mu = 2$ plus pseudo-$GQ$ $(1408, 84, 20, 4)$).
3. **All-$(q, e)$ Spectral Diagonalization & Galois Separation of van Dam--Koolen Twisted Grassmann Graphs $\widetilde{J}_q(2e+1, e)$:** Constructive orthogonal diagonalization of BOTH vertex orbits for all $e \ge 2$ and all prime powers $q \ge 2$, proving the universal quadratic factor $P_{q,e}(x) = x^2 - (q^2 [e]_q - q - 2)x - (q^3 [e]_q - q - 1)$ (multiplicity $[e]_q - 1$), Diophantine square-sandwich $\mathbb{Q}$-irreducibility, global ceiling saturation, and strict irrational Galois separation $f(x_+(q, e)) < \lambda_1^{\min}(J_q(2e+1, e))$ for all $(q, e)$.
4. **Golay-Code Coset & Sporadic Arbitrary-Diameter DRGs:** Complete exact curvatures across all five binary and ternary Golay coset graphs (including twice-punctured $[22, 12, 6]$) and twelve flagship sporadic DRGs.

## Dual Machine Verification
- **Layer 1 (Lean 4.36.0, `Init`-only):** `lean -DwarningAsError=true lean/DrgCeilingBreakersTwistedGrassmann.lean` (21 theorems, 0 `sorry`, 0 custom axioms, 0 `native_decide`).
- **Layer 2 (Zero-Float Exact $\mathbb{Q}$ Python):** `python3 verify/verify_zero_float.py` (`AST_AUDIT=ZERO_FLOAT_AST_CLEAN`, 6 suites, `master_sha256 = d6614c43b668bf34e187d1e8bf7b49b6c4b48ed242f0616decf0ff062a712370`).
