# One nested signing with ordinary and switched Ramsey prefixes

For an integer $t$, put
$$
L_t=\left\lfloor \frac{\sqrt{2}}{e}t2^{t/2}
 e^{-5\ln(t)/t}\right\rfloor,\qquad
B_t=\lfloor L_t/2\rfloor,\qquad D_t=L_t-L_{t-1}.
$$
There is one signing of the pairs of positive integers satisfying all of the following for every sufficiently large $t$.

1. The ordinary positive-representative prefix $[L_t]$ has no monochromatic $K_t$.
2. No switching of the signing on $[B_t]$ contains a monochromatic $K_t$. Its full antipodal lift, of order $2B_t$, also has no monochromatic $K_t$.
3. The partial antipodal lift consisting of the positive representatives of $[L_{t-1}]$ and the negative representatives of $[D_t]$ has order $L_t$ and no monochromatic $K_t$.

The third construction preserves the entire preceding ordinary prefix and adds a deterministic set of $D_t$ copies. Both full and partial lifts are nested within their own families. The orders are lower witnesses at the Spencer leading constant. There is no comparison here between these prefixes and the true diagonal extremal orders. [Spencer's ordinary Ramsey bound](https://doi.org/10.1016/0097-3165(75)90071-0)

## Antipodal lifts

Write $g(u,v)\in{-1,+1}$ for an original edge sign. Two representatives $(u,\epsilon),(v,\eta)$ of distinct labels have edge sign $\epsilon\eta g(u,v)$. Fix any sign on each antipodal pair. Both representatives of a label have opposite signs to every representative of another label, so a monochromatic clique of size at least three projects injectively to labels.

On a set of $t\ge3$ labels, switching can make every sign equal to $c$ exactly when every triangle product equals $c$. For sufficiency, choose a root $u$, fix its sign at $+1$, and assign sign $cg(u,v)$ to each other representative $v$. The triangle equality gives every remaining edge sign. This determines the representative assignment up to a simultaneous flip. In a fair signing the probability of a switchable support is therefore $2^{t-\binom{t}{2}}$. The established signed Ramsey parameter asks for such a support, with two potentially different target orders. The antipodal double cover of a switching class is also standard. [Signed Ramsey Numbers](https://doi.org/10.1007/s00373-023-02736-7) · [EPPA for two-graphs and antipodal metric spaces](https://arxiv.org/abs/1812.11157)

## The 42-vertex catalogue

The five-cycle and the Paley graph on 17 vertices admit all their negative copies, giving orders 10 and 34 avoiding monochromatic $K_4$ and $K_5$, respectively. For **every one of the 656 colorings in McKay and Radziszowski's 42-vertex collection**, exactly three negative copies can be added while retaining all originals and avoiding monochromatic $K_6$. The data consist of 328 stored colorings and their 328 complements. Swapping the base colors swaps all lift colors between different labels, so it preserves every feasible set. The statement concerns the published collection. Whether it exhausts the 42-vertex colorings is a separate question. [McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/ramsey.html) · [Smaller examples](verify_switch_lifts.py)

For an independent upper certificate, take a pair $u,v$ of color $c$. Its two negative copies form a forbidden pair if four positive vertices form a $c$-clique and all eight original cross edges to $u,v$ have the opposite color. These six vertices form a monochromatic $K_6$ in the lift. In every one of the 328 records, every four labels contain a pair obstructed in this way. For the lower certificate, the verifier builds a 45-vertex lift for each record and searches it directly for six-cliques in both colors. On catalogue line 88 (starting at 1), the zero-based labels $\{0,1,5\}$ work. That record has 728 forbidden pairs. The replay checks the SHA-256 of the original data and can run without network access. [Pinned catalogue](certificates/mckay_r55_42some.g6) · [Exact verifier](verify_critical_switch.py)

## Joint local lemma

Use three deterministic host families at each level $t$, corresponding to the three parts of the theorem. View the ordinary family as a host with positive representatives only. Every host has at most $L_t$ representatives, and all its labels belong to $[L_t]$. For large $t$, the hosts in each family increase with $t$. Indeed $L_{t+1}/L_t\to\sqrt{2}$ and $D_t/L_t\to1-1/\sqrt{2}$, which also gives $D_{t+1}/D_t\to\sqrt{2}$. Enlarge the starting index $t_0$ so that $D_t\le L_{t-1}$ and
$$
L_{i+3}\ge L_i,\qquad B_{i+4}\ge L_i,\qquad D_{i+4}\ge L_i
\quad(i\ge t_0).
$$
The last inequality follows since $4(1-1/\sqrt{2})>1$. Therefore, by level $i+4$, every host family contains all representatives of labels in $[L_i]$ that its family ever uses.

Fix a largest level $K$. Choose the signs of the base edges in $[L_K]$ independently and fairly. In each host at level $t\in[t_0,K]$ consider the event that a specified set of $t$ representatives with distinct labels is monochromatic. Its probability is $p_t=2^{1-\binom{t}{2}}$, since its signs are distinct fair base variables multiplied by deterministic factors. Retain an event only if its representative set meets each earlier host of its own family in fewer than the earlier level's number of representatives. Within each family, a violation at its smallest violating level survives pruning. Thus joint avoidance of the retained events gives all three conclusions, regardless of any coincidences among events in different families.

Join two retained events in the dependency graph if they use a common base edge. Assign weight $2p_i$ to each event of level $i$. For a fixed base edge and one family at level $i$, at most $4\binom{L_i-2}{i-2}$ candidate sets use that edge. The factor $4$ chooses its two signed representatives. Consequently the total weight through that base edge summed over the three families is at most $24p_i\binom{L_i-2}{i-2}$. Stirling's formula gives
$$
\binom{L_i}{i}p_i=O(2^i i^{-11/2}),\qquad
p_i\binom{L_i-2}{i-2}
=\binom{L_i}{i}p_i\,\frac{i(i-1)}{L_i(L_i-1)}
=O(i^{-11/2}).
$$
Any retained event at level $t$ has at most $i+4$ projected labels in $[L_i]$. If $t\le i+4$, its size gives the bound. If $t>i+4$, each of its representatives with label in $[L_i]$ lies in its own family's host at level $i+4$, so pruning gives the bound. This step controls the dependencies between families even though their prefixes grow at different offsets.

Each event thus has neighboring total weight at most
$$
O\!\left(\sum_{i\ge t_0}\binom{i+4}{2}i^{-11/2}\right)
=O\!\left(\sum_{i\ge t_0}i^{-7/2}\right).
$$
Choose $t_0$ so that this is at most $1/2$. The product of $1-2p_i$ over the neighbors is at least $1/2$, so the asymmetric Lovász local lemma applies. The choice of $t_0$ is independent of $K$. The finite signings therefore have an infinite compatible subsequence on each fixed prefix, or equivalently an infinite branch by König's lemma. This gives a single infinite signing with the three stated families.

## A random seed whose original vertices are prescribed

A separate alteration statement gives a high-probability extension for a smaller, unconditioned fair seed. Let $n=\lfloor k2^{k/2}/(e\sqrt{2})\rfloor$, and choose the signing on $[n]$ independently and fairly. The expected number of original monochromatic $K_k$'s is $O(k^{-1/2})$ by Stirling's formula, so all positive representatives avoid $K_k$ with probability $1-o(1)$. For $t=k+1$, let $X$ count switchable $t$-supports. The signed probability above gives
$$
\mathbb{E} X
=\binom{n}{k+1}2^{k+1-\binom{k+1}{2}}
=O(nk^{-3/2}).
$$
Thus $X=o(n)$ with high probability. On the event that the positives avoid $K_k$, each of the two antipodal assignments over a bad support uses at least one negative representative. Delete one such representative for every bad assignment. This costs at most $2X$ vertices and leaves a $K_{k+1}$-avoider on $(2-o(1))n$ vertices with all positives retained. Two deletions can be necessary for one support, since the two sets of negative representatives may be disjoint. The joint local-lemma result instead asserts existence of a signing for which the larger prescribed hosts already work before deletion. [Finite checks](verify_switch_lifts.py)
