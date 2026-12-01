# A 365-fold Ramsey extraction window

Under the same finite CD3 bank theorem as the existing nested certificate, set
$$
 a=1.24721611,qquad b=1.4142136>\sqrt{2}.
$$
For all sufficiently large $h$, every red–blue coloring on $n\ge e^{ah}$ vertices avoiding a monochromatic $K_h$ has an ordering whose first $\lfloor b^t\rfloor$ vertices avoid a monochromatic $K_t$ for every integer $h/365\le t\le h$. The host exponent is below the combined diagonal exponent $1.247216134592$. [Underlying bank, refined bound, and nested extraction proof](NESTED.md)

In particular, for any sequence $k_i\to\infty$ with $\limsup_i R(k_i,k_i)^{1/k_i}<b$,
$$
 \limsup_i\ \max_{k_i\le h\le365 k_i} R(h,h)^{1/h}\le e^a.
$$
Indeed, an extremizer at any eligible $h$ with order at least $e^{ah}$ would induce a coloring of order $\lfloor b^{k_i}\rfloor$ avoiding a monochromatic $K_{k_i}$. Such extremizers cannot occur at infinitely many eligible indices.

## The three replacement cells

In the 300-fold schedule, replace the first cell, which ends at $x=0.000055$, by the cells below. The profile indices refer to the zero-based list in [nested.json](nested.json). Keep every later cell and use the starting height $a$ above.

| Right endpoint (x) | Density (q) | Profile |
| --- | --- | --- |
| 0.000003350 | 0.500009001 | 475 |
| 0.00004479 | 0.500049001 | 478 |
| 0.000055 | 0.499999001 | 381 |

Write $Y(x)=a+\int_0^x\ln q(u)\,du$ for the height and
$$
 I(\lambda)=\int_0^\lambda(\lambda-u)(-\ln q(u))\,du.
$$
The rational replay checks the profile heights at the ends and transformed knots of the three cells. The new height at $0.000055$ exceeds the old height there, so all subsequent cells retain their certified margins. The new prefix densities are at most the original first-cell density. Therefore $I$ is at least the old integral on $[1/300,1]$, where the old schedule already certifies the larger extracted base $1.414217$.

The only additional integral check is on $[1/365,1/300]$. The replay lower-bounds $-\ln(2q)$ and upper-bounds $\ln(b^2/2)/2$, so the difference $I(\lambda)-\lambda^2\ln b$ has an explicit quadratic minorant on each cell. Checking endpoints and any interior minimum gives a positive gap greater than $6.72\times10^{-14}$ on the new interval. The general extraction proof then gives the displayed ordering.

Run `python3 -I recover_window365.py` from this directory for the current row. The earlier row used endpoints $0.0000034$ and $0.000045$ and host exponent $1.24721615$. Both replays use the same exact height and integral checks. The native bank validation and the original schedule checks run separately in [verify_nested.py](verify_nested.py). [Adjusted replay](recover_window365.py) · [Original replay](verify_window365.py)
