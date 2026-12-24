# Proof of Conjecture B (Dawn–Saloni)

**Theorem.** For every integer $`r\ge 0`$ there exists an $`(x,y)`$-primary monomial ideal
$`I\subset k[x,y]`$ generated in one degree with
```math
\mathrm{reg} R(I)-\mathrm{reg} F(I)=r .
```
Hence Conjecture B (`conjgap`) of Dawn–Saloni (arXiv:2612.35244v1) is true for all $`r\ge0`$.

We use the notation and Theorems A, B, C of arXiv:2612.35244v1:
for $`S\subseteq\{0,\dots,d\}`$ containing $`0,d`$, put $`\Sigma=\langle S\rangle`$,
$`T=\{d-s:s\in S\}`$, $`\Theta=\langle T\rangle`$, $`D_n=\Sigma\cap(nd-\Theta)`$,
$`nS=S+\cdots+S`$ ($`n`$ times), $`a_1=\max\{n\ge1:D_n\ne nS\}`$,
$`a_2=\max\{n\in\mathbb Z:(\mathbb Z\setminus\Sigma)\cap(nd-(\mathbb Z\setminus\Theta))\ne\emptyset\}`$,
$`M(I)`$ the largest split level, $`\mathrm{reg}F(I)=\max(a_1+1,a_2+2)`$,
$`\mathrm{reg}R(I)=\max(\mathrm{reg}F(I),M(I)+1)`$ (Theorem A),
$`F(I)`$ is Cohen–Macaulay iff $`D_n=nS`$ for all $`n\ge1`$ (Theorem B), and
every split level satisfies $`nd\le\phi_\Sigma+\phi_\Theta+1`$ (Theorem C).

## 1. A general normal-form lemma

Let $`p<q`$ be coprime positive integers, $`P=\langle p,q\rangle`$, and let
$`m,d\in\mathbb Z_{>0}`$ satisfy $`\mathrm{gcd}(m,d)=1`$, $`qm<d`$, and $`d>pq-p-q=:\phi(P)`$. Put
```math
S=\{0,pm,qm,d\},\qquad T=\{0,d-pm,d-qm,d\}.
```
For $`N\in P`$ let $`c(N)=\min\{i+k: ip+kq=N\}`$ (well-defined since $`\mathrm{gcd}(p,q)=1`$).
Let $`Q=\{N\in P:N-d\notin P\}`$. Assume the monotonicity hypothesis
```math
\text{(MON)}\qquad c(N+d)\ge c(N)+m\quad\text{for all }N\in P .
```

**Lemma 1.** For $`K\ge0`$,
$`KS=\{mN+\ell d: N\in P,\ \ell\ge0,\ c(N)+\ell\le K\}`$;
$`\Sigma=\{mN+\ell d:N\in P,\ell\ge0\}`$;
$`\Theta=\{td-mN:N\in P,\ t\ge c(N)\}`$.
*Proof.* A sum of $`K`$ elements of $`S`$ is $`m(ip+kq)+\ell d`$ with $`i,k,\ell\ge0`$,
$`i+k+\ell\le K`$ (using $`i`$ copies of $`pm`$, $`k`$ of $`qm`$, $`\ell`$ of $`d`$, rest $`0`$).
For fixed $`N=ip+kq\in P`$ this is possible iff $`c(N)+\ell\le K`$. Taking unions over $`K`$
gives $`\Sigma`$. Similarly $`T`$-sums are $`(i+k+\ell)d-m(ip+kq)=td-mN`$ with
$`t\ge c(N)`$. $`\square`$

**Lemma 2 (normal form).** Every $`x\in\mathbb Z`$ has a unique representation
$`x=mN^*+e^*d`$ with $`N^*\in P`$, $`N^*-d\notin P`$ (i.e. $`N^*\in Q`$), $`e^*\in\mathbb Z`$.
*Proof.* Since $`\mathrm{gcd}(m,d)=1`$, solutions $`(N,e)`$ to $`x=mN+ed`$ form
$`(N_0+sd,e_0-sm)`$. Because $`d\in P`$ (as $`d>\phi(P)`$) and $`P`$ is closed under addition,
the set of $`s`$ with $`N_0+sd\in P`$ is nonempty (for large $`s`$), upward closed, and
bounded below (it lies in $`\mathbb N`$), so has a least element $`s_0`$; then
$`N^*=N_0+s_0d\in P`$ and $`N^*-d\notin P`$. $`\square`$

**Lemma 3.** Let $`(N^*,e^*)`$ be the normal form of $`x\in\mathbb Z`$ and $`K\in\mathbb Z`$.
Then:
(a) $`x\in\Sigma\iff e^*\ge0`$;
(b) for $`K\ge0`$, $`x\in KS\iff e^*\ge0`$ and $`c(N^*)+e^*\le K`$;
(c) $`Kd-x\in\Theta\iff c(N^*)+e^*\le K`$.
*Proof.* Any representation $`x=m(N_0+sd)+(e_0-sm)d`$ with $`N_0+sd\in P`$ has
$`s=s_0+t`$, $`t\ge0`$, hence $`N_s=N^*+td`$ and $`e_s=e^*-tm`$. By (MON) and induction,
$`c(N_s)\ge c(N^*)+tm`$ for $`t\ge0`$; thus $`e_s\le e^*`$ and
$`c(N_s)+e_s\ge c(N^*)+tm+e^*-tm=c(N^*)+e^*`$. By Lemma 1 each of the three
statements is equivalent to its holding for some solution with $`N_s\in P`$; the
inequalities show this happens iff it holds for the normal form $`(N^*,e^*)`$. $`\square`$

**Corollary 4.** Assume (MON). Then $`D_K=KS`$ for every $`K\ge0`$; in particular
$`F(I)`$ is Cohen–Macaulay (Theorem B). Moreover
```math
a_2+2=\max_{N\in Q}c(N),\qquad
\phi_\Sigma=m\max Q-d,\qquad
\phi_\Theta=\max_{N\in Q}\big((c(N)-1)d-mN\big).
```
*Proof.* By Lemma 3(a),(c),
$`D_K=\{x:mN^*+e^*d,\ e^*\ge0,\ c(N^*)+e^*\le K\}=KS`$ by (b).
Also $`x\in Z_K:= (\mathbb Z\setminus\Sigma)\cap(Kd-(\mathbb Z\setminus\Theta))`$
iff $`e^*\le-1`$ and $`c(N^*)+e^*>K`$; an integer $`e\le-1`$ with $`e>K-c(N^*)`$ exists
iff $`e=-1`$ works, i.e. $`K\le c(N^*)-2`$. Hence
$`a_2=\max_{N\in Q}c(N)-2`$. Similarly $`x\notin\Sigma\iff e^*\le-1`$, so
$`\phi_\Sigma=\max_{N\in Q}(mN-d)=m\max Q-d`$, and
$`y\notin\Theta\iff -y`$ has normal form $`(N^*,e^*)`$ with $`c(N^*)+e^*>0`$, hence
$`y\le(c(N^*)-1)d-mN^*`$ with equality at $`e^*=1-c(N^*)`$, so
$`\phi_\Theta=\max_{N\in Q}V(N)`$, $`V(N)=(c(N)-1)d-mN`$. $`\square`$

## 2. The parametric family

For $`r\ge1`$ put $`k=r+1`$ and
```math
p=2r+3=2k+1,\qquad q=6r+8=6k+2=3p-1,\qquad
A=p(q-p)=p(2p-1),\qquad k=\frac{p-1}{2}.
```
Thus $`p\ge5`$ is odd and $`q=3p-1`$. Define $`S=\{0,pm,qm,d\}`$ with:

* for $`r\ge5`$ ($`p\ge13`$):
```math
t=2p-21,\qquad
d=p(q-p)+q(2+tp)=6p^{3}-63p^{2}+26p-2,\qquad
K=2+tp=2p^{2}-21p+2,
```
```math
m=\frac{3p^{2}-33p+28}{2};
```
* for $`r=1,2,3,4`$: use the same formulas with the following $`(p,q,K,t,d,m)`$ (all satisfy
$`d=p(q-p)+qK`$, $`K=2+tp`$, $`kd=1+mA`$):
```math
\begin{array}{c|ccccc}
r&p&q&t&d&m\\ \hline
1&5&14&7&563&25\\
2&7&20&6&971&32\\
3&9&26&14&3481&91\\
4&11&32&22&8039&174
\end{array}
```
(in these four cases $`K=37,44,128,244`$ respectively).

In every case the identity
```math
kd-mA=1 \qquad\text{(1)}
```
holds (immediate expansion from the displayed formulas). Consequently
$`\mathrm{gcd}(m,d)=1`$ and $`\mathrm{gcd}(S)=\mathrm{gcd}(pm,qm,d)=1`$.

Below, for the analytic estimates we assume $`p\ge13`$ (the four small cases satisfy the
same displayed inequalities; the only analytic lower estimate requiring $`p\ge13`$ is the $`N<d`$ case of (6), which is verified directly at the end of this section).

**Basic inequalities ($`p\ge13`$).**
```math
h:=p^{2}-4p+1>0,\quad F:=\phi(P)=pq-p-q=3p^{2}-5p+1=h+A,
```
```math
m>0,\qquad m\le K\iff p^{2}-9p-24\ge0,
```
```math
d-qm\ge 2\iff 3p^{3}-24p^{2}-65p+20\ge 0,\qquad d>F,\quad d>q.
```
(In fact $`2(d-qm)=3p^3-24p^2-65p+24\ge 1714`$ for $`p\ge13`$, and $`d-qm=213,331,1115,2471\ge 213`$ for $`p=5,7,9,11`$ respectively; hence $`pm\ge 125\ge 2`$ and $`d-qm\ge 2`$ in every case.)
Also $`q-p=2p-1`$ and $`d`$ has canonical coordinates $`(J_d,K)`$ with $`J_d=q-p`$:
```math
d=p(q-p)+qK,\qquad 0\le q-p<q. \qquad\text{(2)}
```
Put
```math
\lambda=\frac{k}{A}=\frac{p-1}{2p(2p-1)}.
```
Then $`\lambda p<1`$, $`\lambda q<1`$ (the latter is $`3p^{2}-4p+1<4p^{2}-2p`$), and
$`\lambda A=k`$.

### Verification of (MON)

Every $`N\in P`$ has a unique canonical form
```math
N=pj+qk_0,\qquad 0\le j\le q-1,\ k_0\ge0,
```
in which every other representation uses fewer $`q`$'s and has at least as many terms;
indeed replacing $`q`$ copies of $`p`$ by $`p`$ copies of $`q`$ decreases cost as $`q>p`$.
Hence $`c(N)=j+k_0`$ and $`c(N+pq)=c(N)+p`$.
Adding $`d=p(q-p)+qK`$ to $`N=pj+qk_0`$ gives $`p(j+q-p)+q(k_0+K)`$. Therefore
```math
c(N+d)-c(N)=
\begin{cases}
K+q-p,& j<p,\\
K,& j\ge p.
\end{cases}
```
Thus $`\min(c(N+d)-c(N))=K\ge m`$, proving (MON) for every $`N\in P`$.

By Corollary 4, $`F(I)`$ is Cohen–Macaulay, $`a_1=-\infty`$,
$`\mathrm{reg}F(I)=a_2+2=\max_{N\in Q}c(N)`$, and the formulas for
$`\phi_\Sigma,\phi_\Theta`$ hold.

### The set $`Q`$ and the maximum of $`c`$

Since $`d>F`$, $`P`$ contains every integer $`>F`$, so
```math
Q=(P\cap[0,d-1])\ \cup\ \{d+g: g\notin P,\ 0<g\le F\}.
```
In particular $`\max Q=d+F`$.

Let $`g`$ be a gap of $`P`$, with canonical form $`g=pj+qk_g`$, $`0\le j\le q-1`$, $`k_g\le-1`$.
Adding $`d`$ (coordinates $`(q-p,K)`$) and reducing $`j`$ modulo $`q`$ gives:
```math
c(d+g)=\begin{cases}
K+q-p+j+k_g,& j<p,\\
K+j+k_g,& j\ge p.
\end{cases} \qquad\text{(3)}
```
Thus $`c(d+g)\le K+q-2`$, with equality iff
$`(j,k_g)=(p-1,-1)`$ (giving $`g=h`$) or $`(j,k_g)=(q-1,-1)`$ (giving $`g=F`$).
Indeed in the first case $`g=p(p-1)-q=p^2-4p+1=h`$; in the second $`g=F`$.

For $`N<d`$ in $`P`$ canonical $`(j,k_0)`$, $`k_0\le K+\lfloor(p(q-p-j)-1)/q\rfloor`$, so
```math
c(N)\le K+L(j),\qquad L(j):=j+\Big\lfloor\frac{p(q-p-j)-1}{q}\Big\rfloor .
```
Setting $`r_0=q-j\in\{1,\dots,q\}`$ and using $`\lfloor X\rfloor\le X`$,
```math
q-2-L(j)\ge \frac{(q-p)r_0-2q+p^2+1}{q}
\ge \frac{(2p-1)-2(3p-1)+p^2+1}{3p-1}
=\frac{p^2-4p+2}{3p-1}>\frac{p-4}{3},
```
so the integer $`\Delta_j:=q-2-L(j)`$ satisfies
```math
\Delta_j\ge \Big\lfloor\frac{p-1}{3}\Big\rfloor. \qquad\text{(4)}
```
Consequently every $`N<d`$ in $`Q`$ satisfies $`c(N)\le K+q-3`$. Combining with (3):
```math
C_{\max}:=\max_{N\in Q}c(N)=K+q-2,\qquad
\{N\in Q:c(N)=C_{\max}\}=\{d+h,\ d+F\}. \qquad\text{(5)}
```
Hence $`a_2+2=C_{\max}=K+q-2`$.

### $`\phi_\Sigma,\phi_\Theta`$ and their sum

By Corollary 4 and $`\max Q=d+F`$,
```math
\phi_\Sigma=m(d+F)-d.
```
Put $`N_T=d+h`$. By (5), $`c(N_T)=C_{\max}`$, and $`N_T=d+h`$ is the smaller of the two
maxima of $`c`$ on $`Q`$. We claim it maximizes $`V(N)=(c(N)-1)d-mN`$ on $`Q`$.
Let $`\lambda=k/A`$. From (1), $`\frac md=\lambda-\frac1{Ad}<\lambda`$.
Since for $`N>N_T`$ one has $`V(N_T)-V(N)=d(C_{\max}-c(N))+m(N-N_T)>0`$ (or
$`m(F-h)>0`$ for $`N=d+F`$), it suffices to check $`N<N_T`$; for these it suffices to prove
```math
C_{\max}-c(N)>\lambda(N_T-N). \qquad\text{(6)}
```
*Upper $`N=d+g`$, $`g<h`$:* Write $`g=pj+qk_g`$ with $`k_g\le-1`$.
If $`j<p`$, put $`m_1=p-1-j`$, $`n_1=-1-k_g`$. Then $`m_1+n_1>0`$,
$`C_{\max}-c(d+g)=m_1+n_1`$, and $`h-g=pm_1+qn_1`$; hence
$`\lambda(h-g)=\lambda p\,m_1+\lambda q\,n_1<m_1+n_1`$ because $`\lambda p,\lambda q<1`$.
If $`j\ge p`$, put $`m_2=q-1-j`$, $`n_2=-1-k_g`$; then
$`C_{\max}-c(d+g)=m_2+n_2`$ and
$`h-g=pm_2+qn_2-A`$ (since $`h=F-A`$), so
$`\lambda(h-g)=\lambda p\,m_2+\lambda q\,n_2-\lambda A<m_2+n_2`$.
This proves (6) for upper $`N`$.

*Lower $`N<d`$:* By (4) and $`N<N_T`$ we have for fixed $`j`$ and maximal $`k`$:
if $`k_0`$ is decreased by $`1`$, $`C_{\max}-c(N)`$ increases by $`1`$ while
$`\lambda(N_T-N)`$ increases by $`\lambda q<1`$; hence it suffices to consider
$`k_0=K+\lfloor(p(q-p-j)-1)/q\rfloor`$. For this largest $`N_j<d`$ with coordinate $`j`$,
the distance satisfies $`d-N_j\in\{1,\dots,q\}`$, so
```math
\lambda(N_T-N_j)\le \lambda(h+q)\le\lambda(p^2-p)
=\frac{(p-1)^2}{2(2p-1)}.
```
For $`p\ge13`$, $`\frac{p-4}{3}>\frac{(p-1)^2}{2(2p-1)}`$
(equivalent to $`p^2-12p+5>0`$), and by the proof of (4) the integer
$`C_{\max}-c(N_j)=\Delta_j>\frac{p-4}{3}`$; hence (6) holds.
For the four small values $`p=5,7,9,11`$, direct evaluation of the integers
$`\Delta_j A-k(h+s_j)`$ ($`0\le j<3p-1`$, where $`s_j=d-N_j\in[1,q]`$) gives minimum
$`17,62,98,213>0`$ respectively, so (6) also holds there.

Therefore $`\phi_\Theta=V(N_T)`$:
```math
\phi_\Theta=(C_{\max}-1)d-m(d+h).
```
Now use (1), $`F-h=A`$, and $`N_T=d+h`$:
```math
\phi_\Sigma+\phi_\Theta+1
=m(d+F)-d+(C_{\max}-1)d-m(d+h)+1
=(C_{\max}-2)d+mA+1=(C_{\max}-2)d+kd.
```
Put
```math
n_0:=C_{\max}+k-2=\frac{\phi_\Sigma+\phi_\Theta+1}{d}. \qquad\text{(7)}
```

### The largest split level and the gap

By Theorem C every split level $`n`$ satisfies $`n\le n_0`$ by (7).

We show $`n_0`$ is a split level. Since $`pm\ge 2`$ and $`d-qm\ge 2`$, we have $`1\notin\Sigma`$ and $`1\notin\Theta`$, so $`\phi_\Sigma\ge 1`$ and $`\phi_\Theta\ge 1`$; in particular $`n_0\ge 1`$. Set $`u:=\phi_\Sigma`$. Since $`\phi_\Sigma`$ is the
Frobenius number of $`\Sigma`$, we have $`u\notin\Sigma`$ and $`u+1\in\Sigma`$.
By (7), $`n_0d-u=\phi_\Theta+1\in\Theta`$ and $`n_0d-(u+1)=\phi_\Theta\notin\Theta`$, whence
$`0 < u < u+1 = n_0d-\phi_\Theta < n_0d`$.
Therefore the interval $`[u,u+1]\subseteq[0,n_0d]`$ meets $`\Sigma`$ (at $`u+1`$) and $`n_0d-\Theta`$ (at $`u`$), and it
does not meet $`D_{n_0}`$ because $`u\notin\Sigma`$ and $`u+1\notin n_0d-\Theta`$.
Thus $`n_0`$ is a split level, so $`M(I)=n_0`$.

Finally, since $`F(I)`$ is Cohen–Macaulay and $`k\ge2`$,
```math
\mathrm{reg}F(I)=a_2+2=C_{\max},\qquad
\mathrm{reg}R(I)=\max(\mathrm{reg}F(I),M(I)+1)
=\max(C_{\max},n_0+1)=C_{\max}+k-1 .
```
Therefore
```math
\mathrm{reg}R(I)-\mathrm{reg}F(I)=(C_{\max}+k-1)-C_{\max}=k-1=r .
```
For $`r=0`$ take $`S=\{0,1,2\}`$ ($`I=(x^2,xy,y^2)`$): $`\Sigma=\Theta=\mathbb N`$, so $`M(I)=0`$
and $`\mathrm{reg}R(I)=\mathrm{reg}F(I)`$. This completes the proof. $`\square`$
