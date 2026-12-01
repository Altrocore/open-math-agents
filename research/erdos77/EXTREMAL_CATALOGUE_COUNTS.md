# Exact extension probabilities at the two smallest nontrivial diagonal thresholds

Let $q_k(n)$ be the probability that a fair labeled red–blue coloring on $n$ vertices has no monochromatic $K_k$. The two-vertex extension probability $q_k(M_k)/q_k(M_k-2)$ averages over a uniformly chosen labeled avoider on the old vertices. Every fresh edge is then colored independently and fairly. The exact results for $k=3,4$ are as follows. [General extension comparison](EXTREMAL_COUNT_TRANSFER.md)

| Threshold $k$ | Extremal order $M_k$ | Unconditional extension probability | Fraction of labeled old hosts admitting an extension | Success conditional on an extendable host |
|---|---:|---:|---:|---:|
| 3 | 5 | $1/64$ | $1$ | $1/64$ |
| 4 | 17 | $3/1823482052608$ | $12/6793$ | $1/1073741824$ |

For threshold 3, exact enumeration yields six labeled avoiders on three vertices and twelve on five vertices. All six old colorings extend to a five-cycle or its color complement. Equivalently, deleting two adjacent or two nonadjacent vertices from a five-cycle gives the two three-vertex avoider types. Hence $q_3(5)/q_3(3)=(12/6)2^{-(10-3)}=1/64$.

For threshold 4 the following labeled counts follow from the complete catalogues. The weights are $n!/|\operatorname{Aut}(H)|$ on the listed isomorphism types $H$. [McKay's Ramsey graph catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html)

| Order | Isomorphism types | Labeled avoiders |
|---:|---:|---:|
| 15 | 640 | 740252665152000 |
| 16 | 2 | 5230697472000 |
| 17 | 1 | 2615348736000 |

Exactly two order-15 types appear as induced subgraphs of the unique order-17 avoider. Deleting an adjacent pair in the red graph yields one type and deleting a nonadjacent pair yields the other. The type identifiers are lines 380 and 474, respectively, in the order-15 catalogue. Both types have $653837184000$ labeled realizations, so their combined probability mass under the uniform labeled order-15 law is $12/6793$, about $0.1767\%$. This differs from sampling each isomorphism type with equal probability, which gives $2/640$.

The order-17 graph has 68 deletion pairs of each type. Fix the labels of the 15 old vertices and name the two new ones. A uniformly labeled order-17 avoider restricts to either type with probability $68/\binom{17}{2}=1/2$. Within that type all labeled restrictions have equal probability by label symmetry. Therefore the number of completions of each fixed extendable old coloring is exactly
$$
\frac{2615348736000/2}{653837184000}=2.
$$
There are 31 fresh edge bits. For an extendable old coloring the success probability is $2/2^{31}=2^{-30}$. For an arbitrary uniformly labeled old avoider it is $(12/6793)2^{-30}$, about $1.6452\cdot10^{-12}$. Thus the low probability reflects both the rarity of extendable old colorings and the few successful assignments even on those colorings.

## Replay

Run `python3 research/erdos77/verify_extremal_catalogue_counts.py` from the repository root. The script authenticates the bundled original graph6 bytes with SHA-256 and verifies avoidance and pairwise nonisomorphism within each order. It counts automorphisms by enumerating adjacency-preserving bijections, pruning only with degrees, the multiset of neighbor degrees, and adjacency to already matched vertices. It checks all 136 two-vertex deletions of the order-17 graph and matches the two resulting types against the order-15 catalogue. Completeness of the catalogues is taken from McKay's index. [Order 15](https://users.cecs.anu.edu.au/~bdm/data/r44_15.g6) · [Order 16](https://users.cecs.anu.edu.au/~bdm/data/r44_16.g6) · [Order 17](https://users.cecs.anu.edu.au/~bdm/data/r44_17.g6)
