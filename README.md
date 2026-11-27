# Exact Directed-Torus DAG Obstructions, Universal All-n Partial-Transpose Indecomposability, and Fourier Collapse Thresholds for Tensor Powers of Generalized Choi Maps

**Author:** Lluis Eriksson  
**Standard:** AIRR-FOUNDER-1.0  
**Licenses:** MIT (code, Lean 4 formalization, tests, certificates) / CC-BY-4.0 (manuscript & figures)

## Overview

Whether there exist non-trivial (neither completely positive nor completely copositive) **tensor-stable positive (TSP)** linear maps $\Phi : M_d(\mathbb{C}) \to M_d(\mathbb{C})$ — maps whose arbitrary tensor powers $\Phi^{\otimes n}$ remain positive for all $n \ge 1$ — is a landmark open problem in quantum information theory (Müller-Hermes, Reeb, and Wolf, *J. Math. Phys.* 57, 015202, 2016) directly tied to the existence of NPT bound entanglement.

This repository settles the full $c = 0$ indecomposable face of the three-parameter generalized Choi family $\Phi[a, b, c] : M_3(\mathbb{C}) \to M_3(\mathbb{C})$ (Cho–Kye–Lee 1992) and provides explicit finite-copy obstructions extending into the strictly positive interior $c > 0$:

1. **Theorem 1 (Universal Non-$2$-Positivity & All-$n$ Partial-Transpose Indecomposability):**
   - For every $a < 2$ and every $b > 0$, $\Phi[a, b, 0]$ is never $2$-positive (rank-2 witness $A = \bigl(\begin{smallmatrix} 1 & 0 & -1 \\ 1 & 1 & 0 \\ 0 & 1 & 1 \end{smallmatrix}\bigr)$ with $\det A = 0$, zero $b$-weight, and $\langle\mathrm{vec}(A)|C_{\Phi[a,b,0]}|\mathrm{vec}(A)\rangle = 3(a - 2) < 0$ independent of $b$).
   - For every $0 \le a < 2$, $b > 0$, and **every** $n \ge 1$, $\Phi[a, b, 0]^{\otimes n}$ is strictly **partial-transpose indecomposable**: it cannot be expressed as $\sum_{S \subseteq [n]} \mathcal{C}_S \circ T_S$ with all $\mathcal{C}_S$ completely positive.
2. **Theorem 2 (Directed-Torus DAG Limit Law on $\vec{G}_{3,n}$ & Sharp $b \to +\infty$ Thresholds):**
   - For every acyclic support $S \subset \vec{G}_{3,n}$ (edges $u \to u + e \pmod 3$, $e \in \{0,1\}^n \setminus \{0\}$), choosing amplitudes $x_u = \varepsilon^{|S| - 1 - \mathrm{top}(u)}$ eliminates all $b$-contributions as $\varepsilon \to 0^+$ and isolates the exact $b$-independent principal submatrix $M_S(a)_{uv} = (-1)^{d_H(u,v)} a^{n - d_H(u,v)}$.
   - Exhaustive $2^9 = 512$-subset classification of $\vec{G}_{3,2}$ yields exact DAG counts by size $(1, 9, 36, 75, 63, 0, 0, 0, 0, 0)$ (maximum DAG size $4$) and exact universal $2$-copy threshold $a_*(2) \approx 1.71298487$, the unique positive root of $Q_4(a) = a^4 - 2a^3 + 2a^2 - 2a - 1 = 0$ (attained by $S_2 = \{(0,2),(2,0),(0,0),(1,1)\}$ with $\det M_{S_2}(a) = (a^2 - 1)(a + 1)^2 Q_4(a)$).
   - Explicit acyclic supports $S_3 \subset \vec{G}_{3,3}$ ($|S_3| = 8$) and $S_4 \subset \vec{G}_{3,4}$ ($|S_4| = 16$) push the $b \to +\infty$ obstruction threshold to $a_*(3) > 1.950079$ and $a_*(4) > 1.997061$ ($99.853\%$ of the completely positive boundary $a = 2$). By contrast, the Boolean subcube $Q_n = \{0,1\}^n$ achieves only $a_*(Q_n) = 1$, proving coordinate $2$ is strictly essential.
3. **Theorem 3 (Exact $n$-Copy Fourier Collapse Law & Unconditional Non-Existence of TSP Maps on the Entire $c = 0$ Face + Interior $c > 0$ Extension):**
   - The rank-2 Fourier family $|\Psi_n(t)\rangle = |0\rangle \otimes |\chi_0\rangle^{\otimes(n-1)} + t |1\rangle \otimes |\chi_1\rangle^{\otimes(n-1)}$ yields the exact 3-parameter $n$-copy necessary inequality $[a(a+b+c-2)^{n-1} + \sqrt{bc}(a+b+c+1)^{n-1}]^2 \ge |(a - 2) + b\bar{\omega} + c\omega|^{2(n-1)}$.
   - At $c = 0$: (i) total $2$-copy collapse for all $0 \le a \le 1$ and all $b > 0$; (ii) exact closed-form $2$-copy threshold $b_{\mathrm{F}}(a) = \frac{(2 - a)(2a^2 + 1 + \sqrt{3(4a^2 - 1)})}{2(a^2 - 1)}$; (iii) **unconditional non-existence of tensor-stable positive maps across the entire $c = 0$ indecomposable face $a < 2, b > 0$**, with explicit finite-copy Bernoulli bound and linear asymptotic law $b_{\mathrm{F}}^{(n)}(a) = \frac{3(2 - a)}{2\ln a}(n - 1) + \frac{2 - a}{2} + O(n^{-1})$; (iv) explicit full $9\times 9$ exact Eisenstein $\mathbb{Q}(\omega)$ $LDL^*$ refutations of $2$-copy positivity for strictly interior ($c > 0$) positive indecomposable maps such as $\Phi[1, 1, 1/10]$, $\Phi[1, 2, 1/20]$, and $\Phi[3/2, 1, 1/50]$.

## Independent Verification & Reproducibility

- **Lean 4.36.0 (`lean/ChoiTensorPowerPositivity.lean`):** 20 constructive theorems, `0 sorry`, `0 Classical.choice`, `0 custom axioms`, zero external dependencies (`lean -DwarningAsError=true ChoiTensorPowerPositivity.lean`).
- **Zero-Float Exact Python Verifier (`verification/verify_choi_tensor_power.py`):** AST-audited pure Python standard library (`int`/`Fraction` + exact Eisenstein ring $\mathbb{Q}(\omega)$ Hermitian $LDL^*$), generating 16 deterministic SHA-256 certificates (`MANIFEST.json` SHA-256: `8886df3f2804427ac293e1060904b7aa02b958b7a42ca36b4344102f14381b75`).
- **Adversarial Test Suite (`tests/test_adversarial.py`):** 56 automated tests (`pytest tests/test_adversarial.py`).

## AI Disclosure

Manuscript drafting, algebraic exploration, Lean 4 formalization, exact Python certificate generation, and adversarial testing were performed by Lluis Eriksson using Google Antigravity, with every mathematical theorem independently verified by Lean 4.36.0 and zero-float rational/Eisenstein arithmetic.
