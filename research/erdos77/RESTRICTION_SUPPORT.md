# Restriction support near the extremal Ramsey order

Write $M_k=R(k,k)-1$ and $N=M_k$. A catalogue of $L$ extremizers is a list of $L$ color-preserving isomorphism classes on $N$ vertices. Its restriction support at order $n$ consists of all labeled colorings on $[n]$ obtained by pulling back an induced subgraph of a catalogue representative under any injection. A restriction law may choose the host, subset and labeling by any rule.

For a choice of $1\le r\le k-2$, fix a $(k-r)$-avoiding coloring $A$ on $a=M_{k-r}$ vertices and an $(r+1)$-avoiding coloring $B$ on $m=M_{r+1}$ vertices. Take $n=a+m$ and $d=am$. Any of the $2^d$ red–blue colorings of the cut yields a $k$-avoiding coloring on $[n]$, with $A$ and $B$ fixed on specified disjoint labels. The parts of a monochromatic clique have sizes at most $k-r-1$ and $r$, respectively. In particular $n\le N$. The same counts below apply if either part is trimmed before fixing its coloring.

## Cut distance under the free-cut law

For a fixed catalogue and $0\le\alpha<1/2$, the probability that a fair random cut is within Hamming distance $\alpha d$ of the cut of any labeled catalogue restriction is at most
$$
L(N)_n\exp[-d(\ln2-h(\alpha))],
\qquad
h(\alpha)=-\alpha\ln\alpha-(1-\alpha)\ln(1-\alpha).
\tag{1}
$$
Use $h(0)=0$ and the falling factorial $(N)_n=N!/(N-n)!$. Indeed, there are at most $L(N)_n$ center cuts, and a radius-$\lfloor\alpha d\rfloor$ ball has at most $\exp(dh(\alpha))$ words by the binomial bound. This comparison allows the restriction to disagree with both prescribed interiors.

A smaller count applies if comparison is only with restrictions agreeing with $A$ and $B$ on the designated labels. For $j\ge n$, define
$$
C_j=\binom ja\binom{j-a}{m}|\operatorname{Aut}(A)|\,|\operatorname{Aut}(B)| .
$$
Each host on $j$ vertices gives at most $C_j$ injections whose pullback agrees with the two interiors. Choose the two images as unordered subsets, and on each image every isomorphism is determined by any one isomorphism and an automorphism of the prescribed part. Thus (1) holds with $LC_N$ in place of $L(N)_n$ for such comparisons. In particular, at distance zero every restriction representing a point of the free-cut cube must match the interiors, so the sharper count applies to exact coverage of that cube.

## Uniform law on all avoiders

The probability bounds for a fair random cut concern a law with the two interiors fixed. A separate counting argument gives the uniform-law statement. Any one $n$-vertex isomorphism class meets the free-cut cube in at most $C_n$ distinct labeled colorings, so there are at least $2^d/C_n$ classes of $k$-avoiders on $n$ vertices. A single catalogue host contains at most $\binom Nn$ isomorphism classes of induced $n$-vertex graphs. For the uniform law on labeled $n$-vertex avoiders one can do the counting with multiplicities. A representative $T$ meets the cube in at most $C_n/|\operatorname{Aut}(T)|$ labeled colorings, since every labeling yielding a given coloring has exactly $|\operatorname{Aut}(T)|$ equivalent labelings. Summing over classes gives
$$
\#\{\text{labeled }n\text{-vertex }k\text{-avoiders}\}\ \ge\ \frac{n!2^d}{C_n}.
$$
In the ratio for support mass, the $n!$ cancels with the labeling factor in $(N)_n$. Therefore the uniform labeled law assigns the catalogue restriction support mass at most
$$
L\binom Nn C_n\,2^{-d}.
\tag{2}
$$
The same bound holds for the uniform law on isomorphism classes. Every law supported on these restrictions has total variation distance from the corresponding uniform avoiding law at least one minus the bound in (2).

## Proximity to the maximum

The Ramsey ratio theorem gives a fixed $K>1$ with $M_j/M_{j-1}\le K$ for $j\ge3$, after adjusting the constant to account for subtracting one. Hence $N/n\le K^r$ at every index. Also $\ln N=O(k)$, and the classical random-coloring lower bound gives $M_j\ge c\,2^{j/2}$ for an absolute $c>0$. [Conlon, Fox and Sudakov, remark following Lemma 5.5](https://people.math.ethz.ch/~sudakovb/essays-in-combinatorics3.pdf#page=14)

- Take $r=\lceil4\log_2 k\rceil$. Then $n\ge N/k^{O(1)}$, $m/k\to\infty$ and $m=o(a)$, the last assertion following from the Pascal upper bound for $M_{r+1}$ and the exponential lower bound for $M_{k-r}$. For $\ln L=o(d)$, (1) is $\exp(-\Omega_\alpha(d))$ for every fixed $\alpha<1/2$, even with arbitrary interiors in the comparison. The uniform support mass has the same exponential bound, already by counting at most $L(N)_n$ restrictions against $2^d$ distinct avoiders.
- Take $r=\lceil4\log_2\ln k\rceil$. Now $n\ge N/(\ln k)^{O(1)}$, $m/\ln k\to\infty$ and $m=o(a)$. The automorphism estimate for colorings with both clique caps below $k$ gives $|\operatorname{Aut}(A)|\le(2k-3)^a$ and $|\operatorname{Aut}(B)|\le(2k-3)^m$. Thus $\ln C_n\le n\ln2+n\ln(2k-3)=O(n\ln k)$. Also $\ln\binom Nn\le n\ln(eN/n)=O(n(1+r))$. Both are $o(d)$, so (2) gives mass $\exp(-\Omega(d))$ for $\ln L=o(d)$. For cut distance against restrictions with matching interiors, $\ln C_N\le \ln\binom Nn +\ln C_n=o(d)$, giving the same tail $\exp(-\Omega_\alpha(d))$ as above. [Automorphism estimate](EXTREMIZER_SYMMETRY.md)

In particular, at the polylogarithmic loss, for a catalogue to represent even a fixed positive fraction of the uniform law it must have $\ln L\ge(\ln2-o(1))d$. This is a necessary size bound for a covering catalogue. The argument gives no lower bound on the fraction of these avoiders that extend to extremal order even when the catalogue contains every extremizer. The free-cut construction itself gives the additive order inequality $M_k\ge M_{k-r}+M_{r+1}$.

## Constant-factor orders from an exponential automorphism bound

For each fixed \(\lambda>0\) there is \(C_\lambda<\infty\) such that any \(k\)-avoider on \(u\ge e^{\lambda k}\) vertices has at most \(\exp(C_\lambda u)\) color-preserving automorphisms. The argument below uses this theorem only on \(A\). [Automorphism bound at exponential order](RAMSEY_AUTOMORPHISMS.md)

Fix \(0<\lambda<(\ln2)/2\), and choose a sufficiently large **fixed** \(r\) with \(m=M_{r+1}\) satisfying
$$
m\ln2\ \ge\ 4\bigl(C_\lambda+\ln2+2+r\ln K\bigr).
\tag{3}
$$
Such an \(r\) exists because \(M_{r+1}\) grows exponentially in \(r\). For all sufficiently large \(k\), the extremal block \(A\) has \(a=M_{k-r}\ge e^{\lambda k}\) vertices and \(n=a+m\ge K^{-r}N\). Bound the automorphism order of the fixed block \(B\) by \(m!\). Then
$$
\begin{aligned}
\ln C_n &\le n\ln2+C_\lambda a+\ln(m!),\\
\ln\binom Nn &\le n(1+r\ln K).
\end{aligned}
$$
The sum of these bounds is at most \((C_\lambda+\ln2+2+r\ln K)n\) for all sufficiently large \(k\), since \(m\) is fixed. By (3) it is at most \(mn\ln2/4\), which is at most \(d\ln2/2\) once \(a\ge m\). Thus at this constant-fraction order, a catalogue of \(L\) hosts has uniform support mass at most \(L\exp[-(\ln2)d/2]\). The same estimate bounds the fraction of free cuts lying in that catalogue's support, using \(C_N=\binom Nn C_n\).

Let \(U_k\) count all extremal isomorphism classes and let \(p_k\) be the probability that a uniform \(k\)-avoider at \(n\) occurs as an induced subgraph of some extremizer. Then
$$
p_k\ \le\ \min\{1,U_k\exp[-(\ln2)d/2]\}.
$$
In particular, either \(p_k\le \exp[-(\ln2)d/4]\) or \(U_k\ge \exp[(\ln2)d/4]\). These alternatives hold for the uniform labeled law and for the uniform law on classes, with \(p_k\) defined using the respective law. Here \(d=m(n-m)\) is proportional to \(N\), with constants depending only on the fixed \(r\) and \(K\). A restriction law supported on a subexponential catalogue therefore has total variation distance \(1-\exp[-\Omega(N)]\) or greater from uniform at this order.

## Many distinct extendable types after a prescribed number of deletions

Fix \(0<\varepsilon,c<1\). Put \(N=M_k\) and let \(N^\varepsilon\le d\le(1-c)N\), with \(n=N-d\). There is \(\gamma=\gamma(\varepsilon,c)>0\) such that for all sufficiently large \(k\), any \(k\)-avoider \(H\) on \(n\) vertices and any red–blue coloring \(G\) on \(N\) vertices satisfy
$$
\Pr\bigl(G[W]\cong H\bigr)\le \exp(-\gamma d)
$$
for a uniform \(n\)-set \(W\). Consequently **each** extremal coloring contains at least \(\exp(\gamma d)\) pairwise nonisomorphic induced \(n\)-vertex colorings. All these types extend to an actual extremizer. This bounds the mass of an individual type *under a restriction law*. The previous sections bound the mass of *all types from a catalogue* under the uniform avoiding law.

Use the [anchor and row-group estimates](RAMSEY_AUTOMORPHISMS.md) on the target \(H\). Since \(n\ge cN\), the classical exponential lower bound gives \(n\ge\exp(ak)\) for any fixed \(a<(\ln2)/2\) at all sufficiently large \(k\). Choose a fixed \(l\) large enough that \(Q=R(\lceil k/l\rceil,k)\le n^{\varepsilon/4}\), using the binomial Ramsey estimate, and put \(S=R(l,l)\). With row-distance radius \(T=\lceil n^{1-\varepsilon/2}\rceil\), there is an ordered anchor set of size \(b=O(n^{\varepsilon/2}\ln n)\) distinguishing all row pairs at distance greater than \(T\). Outside the anchors, partition the vertices by their ordered binary signatures. The row-group estimate bounds the total number in cells of size at least \(S\) by \(4S(Q-1)(1+2ST)=O(n^{1-\varepsilon/4})\). Thus at least \(J=(n-b-O(n^{1-\varepsilon/4}))/(S-1)\) nonempty cells occur, in the sense that the integer number of such cells is at least this bound.

Retain vertices of \(G\) independently with probability \(p=n/N\). Fix an ordered injection of the anchors into \(G\). If it is the restriction of an isomorphism \(H\to G[W]\), all its anchor images must be retained and every nonempty target signature cell must have exactly its specified positive count in \(W\). Condition on retaining the anchors. The host cells, formed on the vertices outside their images, are disjoint. If a required cell is absent, success is impossible. Otherwise its retention count is binomial with at least one trial, and any one value has probability at most \(\max(p,1-p)\): independent convolution with the remaining Bernoulli trials cannot increase the maximum atom of the first. The counts across cells are independent. Since \(p\ge c\) and \(1-p=d/N\), we have \(\min(p,1-p)\ge c\,d/N\). The probability for this injection is therefore at most \(\exp(-cJd/N)\), including the requirement that the anchors themselves be retained.

Union over at most \(N^b\) injections. Then condition on retaining exactly \(n\) vertices, an event of probability at least \(1/(N+1)\): \(n\) is a mode of \(\operatorname{Bin}(N,n/N)\). The resulting set is uniform. Because \(J/N\) is bounded below by a positive constant and \(b\ln N+\ln(N+1)=o(d)\) uniformly for \(d\ge N^\varepsilon\), the asserted bound follows. When \(G\) itself avoids monochromatic \(K_k\), all of its restriction types do too, so their probabilities sum to one and the lower bound on their number follows.

Shelah's theorem gives exponentially many induced isomorphism types in a Ramsey graph when all subset sizes are allowed. Its proof uses row signatures and counts how many choices of marked anchors can survive after forgetting the marks. The estimate here uses independent retention counts to control each target type separately at a prescribed order, including orders \(N-N^\varepsilon\). [Shelah, *Erdős and Rényi conjecture*](https://shelah.logic.at/files/95835/627.pdf)

## Sampling a specified extremizer from a graphon

Let $H$ be a $k$-avoider on $n\ge e^{ak}$ vertices with fixed $a>0$. Write $i(H)$ for the supremum, over graphons, of the probability that $n$ sampled vertices induce an unlabelled copy of $H$. This is the usual inducibility. Then $i(H)\le\exp(-\Omega_a(n))$. If $R(\lceil k/2\rceil,k)\le n^{1-\eta}$ for fixed $\eta>0$, then
$$
                        \ln i(H)=-n+o(n).
$$
This applies separately to each largest coloring along any sequence satisfying the displayed off-diagonal hypothesis. Inducibility was introduced by Pippenger and Golumbic. Yuster studied sharper estimates for typical random target graphs. [Pippenger and Golumbic](https://doi.org/10.1016/0095-8956(75)90084-2) · [Yuster](https://arxiv.org/abs/1801.01047)

Choose $b$ anchors in $H$ as in the [automorphism proof](RAMSEY_AUTOMORPHISMS.md), so $b\ln n=o(n)$. Let their nonempty exterior signature cells have sizes $t_1,\ldots,t_J$ with sum $u=n-b$. Condition on the latent values at any ordered choice of sample positions for the anchors. In a graphon sample, the other vertices' signatures on those positions are independent with one common distribution, even when edges are randomized conditional on the latent values. A copy respecting the marked positions requires the prescribed cell occupancies. Their multinomial probability is maximized when the signature probabilities equal $t_j/u$, with zero probability left for other signatures. This follows from weighted AM–GM or the multinomial likelihood. The maximum is
$$
  \frac{u!e^u}{u^u}\prod_{j=1}^J\frac{e^{-t_j}t_j^{t_j}}{t_j!}
       \le O(\sqrt u)\,e^{-J}.
$$
Indeed the factor indexed by an integer $t\ge1$ decreases with $t$, since its ratio at successive integers is $(1+1/t)^t/e<1$, and its value at one is $e^{-1}$. The prefactor bound follows by Stirling. There are at most $n^b$ assignments of anchor positions, so $i(H)\le\exp[-J+o(n)]$. At every exponential order $J=\Omega_a(n)$. Under the stronger hypothesis the singleton cells alone give $J=n-o(n)$. For the matching lower exponent, sample from the balanced blow-up of $H$ with $n$ equal parts and the prescribed colors between parts. Hitting every part once has probability $n!/n^n=\exp[-n+O(\ln n)]$.
