# How high can Ramsey roots rise between two low values?

Write $r_k=R(k,k)^{1/k}$ and $\ell=\log(2)/2$. Take pairs $m\le n$ with $m\to\infty$, both endpoint roots tending to $\sqrt2$, and $\limsup n/m\le\Lambda$. The following strict upper bounds apply to $\limsup\max_{m\le h\le n}r_h$. They also apply to the global $\limsup_k r_k$ if the pairs are successive terms of one such low sequence covering all sufficiently large indices.

| Upper limit on the ratio $n/m$ | Upper bound between the two indices |
|---:|---:|
| 1.25 | 1.525 |
| 1.5 | 1.636 |
| 2 | 1.847 |
| 2.4 | 1.998 |
| 2.5 | 2.033 |
| 3 | 2.191 |
| 4 | 2.443 |
| 5 | 2.634 |

In particular, a rise to roots tending to at least 2 and a return to $\sqrt2$ requires $\liminf n/m>2.4$. The argument uses the actual diagonal and off-diagonal Ramsey numbers. Whether low sequences of this kind exist is open.

There is an obstruction to pushing the bound for $\Lambda=2$ all the way to $\sqrt2$. A numerical profile passes the mixed-clique and dependent-random-choice rate comparisons, has root $\sqrt2$ at every power of two, and reaches $2^{4/5}\approx1.7411$ in each intervening interval. Thus these comparisons allow persistent oscillation even with low dyadic values prescribed. [Construction and proof](PLATEAU_COMPARISON.md#a-sharper-dyadic-obstruction-for-the-mixed-upper-recurrences)

## Using both endpoints

Put $M_h=R(h,h)-1$. The difference between $\log M_h$ and $\log R(h,h)$ tends to zero. Use the [asymmetric Ramsey grid](CHECKPOINT_ENVELOPE.md) with $D=160$, $N=300$, $u=\lceil m/D\rceil$. Its entry $F_{ii}$ bounds $\limsup m^{-1}\log R(iu,iu)$. Also $M_{k+1}/M_k<24$ for all sufficiently large $k$ by the [consecutive-ratio estimate](WEIGHTED_SPINE_TRANSFER.md).

Pass to any subsequence with $h/m\to x$. Monotonicity gives $m^{-1}\log M_h\le\Lambda\ell+o(1)$ from the later low value, uniformly for $m\le h\le n$. Consider one subinterval $[s,t]$ of $[i/D,(i+1)/D]$ with $x\in[s,t]$ and $D\le i<N$. The entire grid cell supplies the cap $F_{i+1,i+1}$. Beginning at $iu$ and multiplying the consecutive ratios supplies $F_{ii}+(t-i/D)\log24$. If $h<iu$, monotonicity supplies $F_{ii}$ directly. Passing to a further subsequence in a fixed subinterval accounts for rounding, with an $o(1)$ error on the logarithmic scale. Combining these three bounds gives
$$
\limsup\log r_h\le
\frac{\min\{F_{i+1,i+1},\ F_{ii}+(t-i/D)\log24,\ \Lambda\ell\}}{s}.
$$
For $x\ge N/D$ the later endpoint alone gives $\Lambda\ell D/N$. At $x=\Lambda$ it gives $\ell$. Divide each grid cell into 64 equal parts, take the maximum of the bounds, and compare to the logarithm of the stated rational base. The checker rounds every upper bound upwards and each comparison threshold downwards. [Integer calculations](checkpoint_gaps.hpp) · [Replay command](CHECKPOINT_ENVELOPE.md#replay)

## Longer gaps and the frequency of low values

More generally, suppose a preceding low value gives $\limsup\max_{m\le h\le dm}\log r_h\le a$. If a second low value occurs at $n$, monotonicity for $dm<h\le n$ gives
$$
\limsup\max_{m\le h\le n}\log r_h\le\max\{a,\Lambda\ell/d\}.
$$
Thus the [fivefold bound](CHECKPOINT_ENVELOPE.md) $a=1.24344918$ still gives an upper base of 3.467554 when $\Lambda\le17.9$. Under the cited CD3 bank theorem, the [thousandfold bound](cd3/NESTED.md) $a=1.24721613$ remains valid for $\Lambda\le3598$. Each follows by substituting the indicated rational number in $\Lambda\ell<da$. Lean proves the interval extension, including its asymptotic form with arbitrary positive slack, and the two numerical comparisons. [Formal statements](CheckpointGap.lean)

There is also a consequence without a spacing assumption. For the thousandfold result, take $b'=1.41421358$, strictly between $\sqrt2$ and the certified extraction base $1.4142136$. Write $A=\limsup_h\log r_h$ and suppose $A>1.24721613$. Along a sequence of peaks with $\log r_h\to A$, the same extraction theorem applied to a coloring on $M_h$ vertices excludes $r_j\le b'$ for every integer $h/1000\le j\le h$ once $h$ is sufficiently large. For $j\ge h$, monotonicity also excludes $r_j\le b'$ whenever $j<h\log r_h/\log b'$. Take $T=\lceil h\log r_h/\log b'\rceil-1$. At most $h/1000+1$ integers up to $T$ can be near-low. Consequently their lower natural density satisfies
$$
\liminf_{T\to\infty}\frac{\#\{1\le j\le T:r_j\le1.41421358\}}{T}
\le \frac{\log(1.41421358)}{1000A}<0.000278 .
$$
These last two applications of the thousandfold estimate inherit its analytic bank premise. The eight short-gap bounds and the fivefold estimate are independent of CD3. None of these estimates identifies the value of the Ramsey limit.
