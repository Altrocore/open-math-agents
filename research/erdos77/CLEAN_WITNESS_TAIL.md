# A lower-tail bound for cliques with local dependence

Let a graph on finitely many random edge variables have the following property. Each variable is independent of the **vector** of all its nonneighbors, excluding itself. This is the local dependence convention of Brody and Sanchez. Neighboring collections can have further joint correlations. [Brody and Sanchez, Definition 13](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2015.606)

Consider distinct nonempty sets of variables $U$ on which specified coordinate events are required. Within each $U$ the variables must form an independent set in the dependency graph. Write $E_U$ for success, $P_U$ for its probability, and assume every required coordinate event has probability at least $w>0$. Give the sets nonnegative weights $b_U$ of total mass $b>0$. Let $F_U$ be the union of the **closed** dependency neighborhoods of the variables of $U$. Assume
$$
 \sum_{V:\,V\cap F_U\ne\varnothing} b_V w^{-|V\cap F_U|}\le\rho
 \qquad\text{for each retained }U.                                      \tag{1}
$$
Then
$$
               \Pr(\text{no successful set})\le \exp[-b/(32\rho)].       \tag{2}
$$
In particular a bound on the overlap sum that holds for each first witness transfers to an exponential tail under singleton-versus-family independence. This statement can be used for cliques in a single pool and for rectangular sets of joining edges. The ordinary Suen inequality gives a second proof in the stronger setwise dependency model. [Janson, Theorem 2](https://www2.math.uu.se/~svantejs/papers/sj121.pdf)

## Independence and thinning

If $T$ is an independent set of variables and $D$ consists of variables disjoint from and nonadjacent to $T$, then the variables of $T$ have their product law jointly independent of the vector on $D$. Indeed, each successive member of $T$ is independent of the vector formed by $D$ and all later members. Applying this observation successively to coordinate events proves the assertion. In particular $P_U$ is a product.

Let $z=1/(16\rho)$. Activate each witness with an independent private coin of probability $z b_U/P_U$. This is at most $1/16$, because (1) includes $V=U$ and $P_U\ge w^{|U|}$. Drop zero-weight sets. The event $A_U$ of an activated success now has marginal $p_U=z b_U$. Call distinct witnesses neighbors if $V$ meets $F_U$. By the preceding factorization, $A_U$ is independent of the vector of *all* its nonneighbor events. Also $p_U\le1/16$ and $\delta=\max_U\sum_{V\sim U}p_V\le1/16$.

For distinct neighbors $U,V$, the event $A_U\cap A_V$ implies success of both activation coins and all coordinate requirements in $U$ and in $V\setminus F_U$. These two variable sets form one independent set. The resulting larger event is independent of all witness events outside the closed neighborhoods of both $U$ and $V$. Its probability is at most
$$
                         t_{UV}=p_U p_V w^{-|V\cap F_U|}.                 \tag{3}
$$
This follows from the product formulas for $P_U$ and $P_V$ after omitting the requirements in $V\cap F_U$. It also holds if requirements of the two witnesses conflict on shared coordinates.

## Sequential avoidance

The elementary local-lemma induction with weights $x_U=2p_U$ shows that conditioning on avoidance of any subcollection excluding $U$ gives $\Pr(A_U\mid\text{avoidance})\le2p_U$, and that all these avoidances have positive probability. Indeed, first condition on nonneighbors, which leaves the marginal unchanged. Dividing by the conditional probability that the other events were avoided incurs at most $\prod_{V\sim U}(1-2p_V)^{-1}\le(1-2\delta)^{-1}\le2$, by induction over list length. [Conditional local lemma](https://arxiv.org/abs/1001.1231)

Order the witnesses and fix $U$. Among its predecessors let $D$ be its nonneighbors and $C$ its neighbors. Write $Q(D)$ for avoidance of $D$. Removing the cases where a neighbor succeeds gives
$$
 \Pr(A_U\mid Q(C\cup D))
 \ge p_U-\sum_{V\in C}\Pr(A_U\cap A_V\mid Q(D)).
$$
Here the conditional denominator $\Pr(Q(C)\mid Q(D))$ is at most one and the exact numerator is nonnegative. For $V\in C$, drop from $D$ all neighbors of $V$ to give $D'$. The event used in (3) is independent of $Q(D')$. Also
$$
 \Pr(Q(D'))/\Pr(Q(D))
 \le \prod_{W\in D\setminus D'}(1-2p_W)^{-1}\le e^{4\delta},
$$
by the conditional bound and $-\ln(1-2p_W)\le4p_W$. Thus each summand is at most $t_{UV}e^{4\delta}$. By (1), the sum of $t_{UV}$ over neighbors of $U$ is at most $p_Uz\rho$. Each conditional success probability is consequently at least $p_U(1-e^{4\delta}/16)\ge p_U/2$. Multiplying successive avoidance probabilities gives $\Pr(\bigcap_U A_U^c)\le\exp(-\sum_U p_U/2)$. Absence of any original success implies absence of activated successes, proving (2).
