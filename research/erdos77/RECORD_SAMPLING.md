# Random samples from colorings near the CD3 bound

Assume the pinned CD3 bank theorem and the appended profile certificates. Let $G$ be any red–blue coloring of order $n\ge e^{1.2472k}$ with no monochromatic $K_k$. For each row below, take any integer $m=m(k)\to\infty$ with $m\le\kappa k$, and let $J$ be the red graph of an ordered uniform sample of $m$ vertices without replacement. There is a coupling in which, with probability $1-o(1)$,
$$
 G(m,p_-)\ \subseteq\ J\ \subseteq\ G(m,p_+).
$$
The error is uniform over the host and the sample size in that range. The two comparison graphs use the same independent uniforms and have the indicated Erdős–Rényi marginals.

| Profile index | Profile density $p$ | $L(1)=z$ | $\kappa$ | $p_-$ | $p_+$ |
|---:|---:|---:|---:|---:|---:|
| 196 | 0.506249001 | 1.243067056982 | 0.005 | 0.48 | 0.52 |
| 481 | 0.500099001 | 1.247176644896 | 0.00003 | 0.4997 | 0.5003 |

Profile indices are zero-based in the extension's profiles array. These direct profiles apply with the stated density hypotheses. Renaming the colors gives the second density inequality. The host exponent $a=1.2472$ lies strictly below the certified global exponent $1.247217191407$ of the same extension. The conclusion applies to every host of the stated order whenever one exists. [Certificate data](cd3/nested.json) · [Stock replay and setup](cd3/NESTED.md) · [Pinned bank theorem](https://github.com/arhancanli/quantavane-diagonal-ramsey/blob/1ea3344a24d995520927784329e0706eb1514bf9/papers/diagonal-ramsey-2026/unconditional/P3_BANKS.md#p33-theorem-57-bank-validity)

## From large-set densities to signature splits

For either profile let $\delta=p-1/2$ and $T=\lceil C e^{zk}\rceil$, where $C$ is the constant from the bank theorem. Every induced vertex set of size at least $T$ has red density between $1/2-\delta$ and $1/2+\delta$. For disjoint sets $X,Y$ of the same size $s\ge T$, subtract the two internal red edge counts from the red edge count in $X\cup Y$. This bounds the red cross density between $1/2-3\delta$ and $1/2+3\delta$. For example, the upper bound before dropping the finite-size term is $1/2+3\delta-2\delta/s$.

Fix a number $\varepsilon>0$. For a cell $S$ of size $|S|\gg T$, fewer than $T$ vertices have red degree into $S$ above $(1/2+3\delta+\varepsilon)|S|$, and fewer than $T$ have red degree below $(1/2-3\delta-\varepsilon)|S|$. Indeed, take a set $X$ of $T$ violating vertices of one kind and remove it from $S$. This changes their normalized degrees by at most $T/(|S|-T)$. A uniform $T$-subset $Y$ of $S\setminus X$ has expected cross density outside the preceding equal-size bounds when $T/(|S|-T)<\varepsilon$, a contradiction. Use a fixed arbitrary color on each diagonal pair when counting degrees into $S$. Removing $X$ removes any such pairs from the cross count.

For the sampling argument take $p_+=1-p_-$ and choose $\varepsilon>0$ with $1/2-3\delta-\varepsilon>p_-$. With roots $v_1,\ldots,v_j$ selected, partition the whole host into cells by their color signatures to those roots. Call a new root good if it splits every cell into two parts of relative size between $1/2-3\delta-\varepsilon$ and $1/2+3\delta+\varepsilon$. If all roots already selected are good, all $2^j$ cells have size at least $p_-^j n$. The degree bound shows that, conditional on this history, the probability of selecting a bad root is at most $2^{j+1}T/(n-j)$.

The numerical rows satisfy
$$
 p_-<1/2-3\delta,\qquad \kappa\log(1/p_-)<a-z.
$$
Thus $p_-^m n/T$ grows exponentially, as required for all the preceding degree bounds. Since $p_-<1/2$, the same exponential margin gives $m2^mT/n=o(1)$, an upper bound up to an absolute constant for the probability of any bad root. In the first row use $\log(25/12)<0.694+1/24$, and in the second use $\log(10000/4997)<0.694+3/4997$, from $\log 2<0.694$ and $\log(1+x)\le x$.

## Coupling the ordered sample

Conditional on the identities of the first $j$ roots, sample the signature of the next root one bit at a time, then pick uniformly among unused vertices of that signature. This procedure selects a uniform unused vertex. At the bit corresponding to $v_i$, conditional on earlier bits, the candidate cell is the corresponding cell defined by the first $i-1$ roots, minus the vertices already selected. If the history is good, $v_i$ originally split this cell within the good range. Removing at most $m$ previously selected vertices changes the split proportion by at most $m/(p_-^m n-m)=o(1)$. Hence the actual bit probability belongs to $[p_-,p_+]$ for all sufficiently large $k$.

Generate each bit with a fresh uniform random variable. For the same edge put red in the lower comparison graph when that variable is below $p_-$, and put red in the upper comparison graph when it is below $p_+$. This couples all edges of the ordered induced sample at once. Even after a bad root has been selected, the sample uses its true conditional probabilities. The probability of a bad history is $O(m2^mT/n)$.

## Consequences for homogeneous cliques

Let $H(J)$ be the larger of the red and blue clique numbers of the sample. For every fixed $\gamma>0$, with probability $1-o(1)$,
$$
 \frac{2}{\log(1/p_-)}-\gamma
 \ \le\ \frac{H(J)}{\log m}
 \ \le\ \frac{2}{\log(1/p_+)}+\gamma.
$$
The lower comparison supplies red cliques with the usual fixed-density random-graph clique number. The red upper comparison dominates every red clique in $J$, and the complement of the lower comparison dominates every blue clique in $J$. Both upper comparison densities are $p_+$. [Bollobás and Erdős, *Cliques in random graphs*](https://combinatorica.hu/~p_erdos/1976-05.pdf)

More explicitly, fix $1<A<p_+^{-1/2}$ and $t_0(k)\to\infty$. With probability $1-o(1)$, a uniform ordering of the host has no monochromatic $K_t$ in its first $\lfloor A^t\rfloor$ vertices simultaneously for every integer $t\ge t_0(k)$ with $\lfloor A^t\rfloor\le\kappa k$. Apply the coupling at sample size $\lfloor\kappa k\rfloor$ and use the same comparison graphs for all prefixes. At threshold $t$ the first-moment bound in the two comparison graphs is
$$
 2\binom{\lfloor A^t\rfloor}{t}p_+^{\binom t2}
 \le 2\exp\bigl[t^2(\log A+\tfrac12\log p_+)+O(t)\bigr].
$$
Summing over $t\ge t_0(k)$ gives $o(1)$. In the tighter row one may take $A=1.413$. Conversely, for any sequence $t\to\infty$ and fixed $A>p_-^{-1/2}$ with $\lfloor A^t\rfloor\le\kappa k$, the lower comparison contains a red $K_t$ in that prefix with probability $1-o(1)$. In the tighter row $A=1.415$ suffices.


## A comparison with the actual preceding Ramsey numbers

Write $M_j=R(j,j)-1$. Under the same CD3 bank hypothesis, whenever $M_k\ge e^{1.2472k}$ for arbitrarily large $k$, along those indices with $t=\lfloor k/200\rfloor$ we have
$$
 M_{k-t}\ge (1-o(1))M_k(0.49)^{2t}.
$$
Thus the cost in the logarithm of the order is at most $2t\log(100/49)+o(1)<1.427t$ eventually across this linear change of clique thresholds.

To see this, take any such host on $n=M_k$ vertices. Use profile 481 and the degree estimate above with the whole vertex set as the cell. All but $o(n)$ vertices have both color degrees at least $0.4997n$, since $3\delta=0.000297003$ and the threshold $Ce^{1.247176644896k}$ is $o(n)$. Diagonal entries can be excluded by taking the degree slack strictly smaller than $0.0003-3\delta$. Use these vertices as the target of the [two successive clique extractions](RECORD_NEIGHBORHOODS.md#finding-cliques-with-a-large-common-neighborhood), first in red, then blue, from the full source set. In both applications take $p=0.4997$ and $d=0.49$. The constant $c=\log(p/d)/\log(1/d)$ exceeds $0.027$. On the other hand $\log R(t,k)\le (k/200)\log(201e)<0.03152k<0.027\log n$. Both size hypotheses of the extraction lemma hold eventually. The resulting common neighborhood avoids both colors of $K_{k-t}$ and has at least $(1-o(1))n d^{2t}$ vertices. Whether the premise on $M_k$ holds infinitely often is open.
