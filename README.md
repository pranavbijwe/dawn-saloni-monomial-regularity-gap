# Complete Resolution of Dawn–Saloni Conjecture B (`conjgap`) for Every `r >= 0`

**Status:** `COMPLETE_CLOSURE` — Conjecture B of B. Dawn and K. Saloni, *The Eisenbud–Ulrich Conjecture for Monomial Ideals in Two Variables: Counterexamples and a Formula for Regularity*, [`arXiv:2612.35244v1`](https://arxiv.org/abs/2612.35244v1) (Dec 21, 2026), Section 9 (`conjgap`).

---

## Main Theorem

For every integer $`r \ge 0`$ there exists an $`(x,y)`$-primary monomial ideal $`I \subset k[x,y]`$ generated in one degree with

```math
\mathrm{reg} R(I) - \mathrm{reg} F(I) = r .
```

Hence Conjecture B (`conjgap`) is true for all $`r \ge 0`$.

---

## Explicit Parametric Family

Let $`S \subset \{0,\dots,d\}`$ with $`\{0,d\} \subseteq S`$, $`I = (x^s y^{d-s} : s \in S)`$, $`\mathrm{gcd}(S) = 1`$, and define $`\Sigma = \langle S\rangle`$, $`T = \{d-s:s\in S\}`$, $`\Theta = \langle T\rangle`$, $`D_n = \Sigma \cap (nd-\Theta)`$.

For every $`r \ge 1`$ set $`k = r + 1`$, $`p = 2r+3 = 2k+1`$, $`q = 6r+8 = 3p-1`$, and $`A = p(q-p) = p(2p-1)`$. Take

```math
S_r = \{0,\; pm,\; qm,\; d\}.
```

For $`r \ge 5`$ (so $`p \ge 13`$ is odd), put

```math
t = 2p-21,\qquad K = 2+tp = 2p^2-21p+2,
```
```math
d = p(q-p)+qK = 6p^3 - 63p^2 + 26p - 2,
```
```math
m = \frac{3p^2-33p+28}{2},\qquad k = \frac{p-1}{2}.
```

For $`r = 1,2,3,4`$ use the same $`p,q,k,A`$ and the following table (all satisfy $`d = p(q-p)+qK`$):

| $`r`$ | $`p`$ | $`q`$ | $`t`$ | $`K`$ | $`d`$ | $`m`$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 1 | 5 | 14 | 7 | 37 | 563 | 25 |
| 2 | 7 | 20 | 6 | 44 | 971 | 32 |
| 3 | 9 | 26 | 14 | 128 | 3481 | 91 |
| 4 | 11 | 32 | 22 | 244 | 8039 | 174 |

In every case $`r \ge 1`$, the exact Bézout identity

```math
k d - m A = 1
```

holds, hence $`\mathrm{gcd}(m,d) = 1`$ and $`\mathrm{gcd}(pm,qm,d) = 1`$.

For $`r = 0`$ take $`S_0 = \{0,1,2\}`$, i.e. $`I = (x^2,xy,y^2)`$; then $`\Sigma = \Theta = \mathbb N`$, $`M(I) = 0`$, and $`\mathrm{reg} R(I) = \mathrm{reg} F(I)`$.

---

## Proof Architecture

The complete self-contained proof is in [`PROOF.md`](PROOF.md).

1. **Normal-form Lemmas 1–3 and Corollary 4.** For $`S = \{0,pm,qm,d\}`$ with $`\mathrm{gcd}(m,d)=1`$, $`qm<d`$, $`d>\phi(\langle p,q\rangle)`$, assume the monotonicity hypothesis

   ```math
   \text{(MON)}\qquad c(N+d)\ge c(N)+m\quad\text{for all }N\in\langle p,q\rangle ,
   ```

   where $`c(N)=\min\{i+j: ip+jq=N\}`$. Lemma 1 describes $`KS`$, $`\Sigma`$, $`\Theta`$; Lemma 2 gives the unique normal form $`x=mN^*+e^*d`$ with $`N^*\in Q:=\{N\in\langle p,q\rangle:N-d\notin\langle p,q\rangle\}`$; Lemma 3 characterizes membership in $`\Sigma`$, $`KS`$, $`\Theta`$. Corollary 4 yields $`D_K=KS`$ (so $`F(I)`$ is Cohen–Macaulay), $`a_2+2=\max_{N\in Q} c(N)`$, $`\phi_\Sigma = m\max Q-d`$, and $`\phi_\Theta=(c(N)-1)d-mN`$ at its maximizer.

2. **Verification of `(MON)`.** Every $`N\in\langle p,q\rangle`$ has a unique canonical form $`N=pj+qk_0`$ with $`0\le j<q`$ and $`c(N)=j+k_0`$. Adding $`d=p(q-p)+qK`$ changes the canonical cost by $`K+q-p`$ if $`j<p`$ and by $`K`$ if $`j\ge p`$; hence $`c(N+d)\ge c(N)+K\ge c(N)+m`$. Thus $`F(I)`$ is Cohen–Macaulay and $`\mathrm{reg} F(I)=a_2+2`$.

3. **Exact $`C_{\max}`$ and maximizers on $`Q`$.** For gaps $`g`$, the formula for $`c(d+g)`$ gives $`c(d+g)\le K+q-2`$ with equality exactly for $`g=h:=p^2-4p+1`$ and $`g=F:=pq-p-q`$. For $`N<d`$ in $`\langle p,q\rangle`$, the integer $`\Delta_j=q-2-L(j)`$ satisfies the strict bound (4), so $`c(N)\le K+q-3`$. Therefore

   ```math
   C_{\max}:=\max_{N\in Q} c(N)=K+q-2,\qquad
   \{N\in Q: c(N)=C_{\max}\}=\{d+h,\ d+F\}.
   ```

   Also $`\max Q=d+F`$, so $`\phi_\Sigma=m(d+F)-d`$.

4. **Exact $`\phi_\Theta`$ and the Frobenius sum.** Maximizing $`V(N)=(c(N)-1)d-mN`$ on $`Q`$ at $`N_T=d+h`$ uses the cleared-denominator inequality (6): for upper $`N=d+g`$ ($`g<h`$), $`m_1+n_1>\lambda(pm_1+qn_1)`$ or $`m_2+n_2>\lambda(pm_2+qn_2-A)`$; for lower $`N<d`$, $`\lambda(p^2-p) < (p-4)/3`$ for $`p\ge13`$, with exact finite margins $`17,62,98,213>0`$ for $`p=5,7,9,11`$. Thus $`\phi_\Theta=(C_{\max}-1)d-m(d+h)`$, and the Bézout identity gives

   ```math
   \phi_\Sigma+\phi_\Theta+1=(C_{\max}+k-2)\,d=:n_0\,d.
   ```

5. **Split-level witness and the gap.** Since $`pm\ge2`$ and $`d-qm\ge2`$, we have $`\phi_\Sigma,\phi_\Theta\ge1`$. Setting $`u=\phi_\Sigma`$ gives

   ```math
   0 < u < u+1 = n_0 d-\phi_\Theta < n_0 d,
   ```

   so $`[u,u+1]\subseteq[0,n_0d]`$ meets $`\Sigma`$ at $`u+1`$ and $`n_0d-\Theta`$ at $`u`$, while missing $`D_{n_0}`$. Hence $`n_0`$ is a split level; Theorem C bounds every split level above by $`n_0`$, so $`M(I)=n_0`$. Finally

   ```math
   \mathrm{reg} F(I)=C_{\max},\qquad
   \mathrm{reg} R(I)=\max(C_{\max},n_0+1)=C_{\max}+k-1,
   ```
   ```math
   \mathrm{reg} R(I)-\mathrm{reg} F(I)=(C_{\max}+k-1)-C_{\max}=k-1=r .
   ```

---

## Verification & Formalization Artifacts

| File | Description |
| :--- | :--- |
| [`PROOF.md`](PROOF.md) | Complete self-contained proof with all exposition repairs incorporated, native math delimiters, GitHub-flavored Markdown math hygiene. |
| [`lean/DawnSaloniConjB.lean`](lean/DawnSaloniConjB.lean) | Standalone zero-Mathlib **Lean 4.37.1** formalization (`set_option autoImplicit false`, **81 theorems**, `0` warnings, `0` sorrys, `0` custom axioms, `0` `native_decide`). Covers integrality of $`m`$, Bézout/gcd, all $`r\ge5`$ and small-case inequalities, canonical cost and `(MON)`, the Lemma 3/Corollary 4 arithmetic core including `D_K = KS`, $`a_2+2=C_{\max}`$, $`\phi_\Sigma,\phi_\Theta`$, inequality (4), cleared upper/lower (6), exact small-`p` margins, Frobenius sum/containment, and the final gap for all $`r\ge1`$ plus the $`r=0`$ case. |
| [`verify/verify_dawn_saloni.py`](verify/verify_dawn_saloni.py) | Exact standalone Python/SymPy verifier: raw-definition positive controls (Example D(i), D(ii), Theorem E $`j=3`$, non-CM Example F, $`r=0`$); raw-definition zero-lemma brute force on $`r=1,\dots,5`$; exhaustive $`Q`$ + Apéry verification for $`r=1,\dots,20`$ (up to $`d=361671`$); symbolic all-$`r\ge5`$ certificate; 7 Red-Beam planted-error mutations. Runtime `~4.7s`. |
| [`verify/replay.sh`](verify/replay.sh) | Deterministic one-command replay: runs the Python verifier and Lean audit/type-check. |

### Quick Replay

```bash
bash verify/replay.sh
```

Manual Lean audit (requires Lean 4.37.1 on `PATH`):

```bash
lean lean/DawnSaloniConjB.lean
python3 -B verify/verify_dawn_saloni.py
```

---

## Author & Transparent AI Disclosure

- **Sole human author:** Pranav Bijwe (MIT License).
- **AI assistance:** The proof, parametric family discovery, Lean 4 formalization, and verification packaging were produced using an experimental multi-agent workflow combining **Gemini 4 Neon** (orchestration and isolated 5-Gate Blind Skeptical Referee verification) and **DeepSeek** (parametric family discovery, complete proof, Lean 4 formalization, and verification packaging). All mathematical claims are self-contained and machine-checked via the standalone Lean 4.37.1 formalization and exact Python verifier; the ideal-theoretic bridge from the combinatorial invariants to $`\mathrm{reg}\,R(I)`$ and $`\mathrm{reg}\,F(I)`$ uses Theorems A, B, and C of `arXiv:2612.35244v1`.

## License

MIT License — see [`LICENSE`](LICENSE).
