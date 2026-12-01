# A diagonal Ramsey upper bound from the CD3 bank

For some constant $C\ge 1$ and every positive integer $k$, the appended certificate gives

$$
R(k,k)\le\left\lceil C e^{Zk}\right\rceil,\qquad Z=1.247258281612.
$$

Consequently $\limsup_{k\to\infty}R(k,k)^{1/k}\le e^Z<3.480786527$. The original CD3 exponent was $1.247786466924$, with exponential base approximately $3.482625512440$. A prior refinement in this project gave an upper base of $3.482292833$. This calculation lowers that last upper bound by 0.001506306. Existence and identification of the limit in Erdős #77 remain open. [Original theorem and analytic proof](https://github.com/arhancanli/quantavane-diagonal-ramsey/blob/1ea3344a24d995520927784329e0706eb1514bf9/papers/diagonal-ramsey-2026/SELF_CONTAINED.md) · [Certificate](certificate.json)

A subsequent extension gives an upper base of $3.480643504$ and a bound on all clique sizes from $k$ to $300k$ along subsequences whose roots approach $\sqrt2$. [Extension, exact statements and replay](NESTED.md)

The combined certificate lowers the diagonal exponent to $1.247216134592$, giving $\limsup_k R(k,k)^{1/k}<3.480639825$ under the same bank theorem. It reuses 241 previously unused profiles with the certified controls and sources. Their combination gives a 447-cell diagonal route. The previous exponent was $1.247216202842$. The gain in the exponent is $0.000000068250$. Both the finite certificate and its reproducible conversion to the native checker format are public. [Certificate](improved_diagonal.json) · [Replay](improved_diagonal.py)

The remote rational and Arb checkers agreed on the native delta with SHA-256 `0e831f9f19073d7a1bca63ffbf8451008737707c3b864e90fcf33dd5fbd43260`. Both checked 447 root cells and 58,072 auxiliary cells. [Checker logs](https://github.com/Altrocore/open-math-agents/actions/runs/46743227468)

The tightened route has exponent $1.247216133709926$ and upper base $3.480639821745$ under the same bank theorem. It changes 44 switch locations along the existing 447 cells. The improvement in the stated upper base is $0.000000003255$. The root uses the same sequence of child profiles. The 1000-fold extraction schedule remains applicable because its host exponent $1.24721613$ is strictly smaller. Pass `--tightened-root --window1000` to the combined replay to check both statements. [Tightened route](tightened_root.json) · [Replay](improved_diagonal.py)

The stock rational and Arb checkers both accepted the tightened root and 63,678 auxiliary cells. Their common native input had SHA-256 `d20ac70708f8f21343782dde5662839eaa785ad33f8e9bceb9b739cf92e1f48e`. Lean separately checked the upper base and the limiting consequence from the stated analytic bound. [Two checker logs](https://github.com/Altrocore/open-math-agents/actions/runs/46762424794/job/143054211122) · [Lean audit](https://github.com/Altrocore/open-math-agents/actions/runs/46763882689)

## Where the improvement comes from

A source pair $(A,B)$ gives a global bound $R(k,b)\le\lceil C e^{Ak+Bb}\rceil$. It is used as a stopping condition in a diagonal argument. To improve a source at fixed intercept $A$, one must decrease $B$ while retaining an upper bound at every ratio $b/k$. The most useful source here keeps $A=1.08749630155$ and lowers $B$ to $0.31644857$. The corresponding stock pair has $A=1.087496301539$ and $B=0.317154045506$. The gain comes from new profiles near the reflected ratio $k/b=0.42$, where the old supporting line was nearly tight. A pair of density thresholds summing to at most one ensures that one of the two profiles applies. Each interval is checked at every point where either profile changes slope, including reciprocal knots. The source certificate also covers both infinite tails.

The added local control keeps the original diagonal control's density, weight, shape parameter $\beta$ and $x$, and increases $\mu$ by $0.000020$. Its enclosed integral inequality is certified by the appended Lemma D witness. The search rebuilt the supporting profiles and the diagonal route after adding the new source bounds and control.

The file contains 9 added sources, one added control, 320 auxiliary direct profiles with 15,545 route cells, and one diagonal direct profile with 303 cells. The root uses density $1/2$. Renaming the denser color red supplies its density hypothesis for every coloring. Its complementary profile has value $Z$ at ratio one. The original bank, all its cover data, and its proofs remain premises. Every added source satisfies $\min(\epsilon,\eta)\ge 10^{-12}$, above the self-contained theorem's required $2h(10^{-16})$. Theorem 5.7 and Corollary 5.10 therefore give the displayed finite Ramsey bound. The author describes the underlying analytic theorem as awaiting external peer review. [Bank theorem and source-margin proviso](https://github.com/arhancanli/quantavane-diagonal-ramsey/blob/1ea3344a24d995520927784329e0706eb1514bf9/papers/diagonal-ramsey-2026/unconditional/P3_BANKS.md#p33-theorem-57-bank-validity) · [Upstream status](https://quantavane.com/major-results/diagonal-ramsey-upper-bound/)

## Replaying the checks

The certificate file has SHA-256 `8eded975bb319fadc38041d1abb341568907c2aae0530b05ca565b6d93d4c8e4`. The appended bank objects in the upstream format have SHA-256 `11e309cb69d9b44a1610ba8d3f681bfd6793f257181e8d64145cc23d32073419`. Both stock programs accepted all 321 appended direct profiles and the complementary root. With the inputs installed, the local single-process Arb replay took 17.4 seconds and used 138 MiB peak resident memory. The exact-rational replay took 83.7 seconds.

The verifier converts the rational data to upstream format and calls the original exact-rational checker A or the Arb interval checker B. It checks each added source and control, every appended profile, the complementary root, and the exponential comparison. It checks the pinned Git revision, the bank and table hashes, and the source-margin proviso. Its default mode streams the original bank, retaining the data needed by the appended objects. Passing the same delta filename to both runs checks that their native inputs agree byte for byte. [Replay program](verify.py) · [GitHub Actions workflow](../../../.github/workflows/ramsey-bank.yml)

The following commands run in this directory with Python 3.13 and Git.

~~~sh
git init quant
git -C quant fetch --depth=1 https://github.com/arhancanli/quantavane-diagonal-ramsey.git 1ea3344a24d995520927784329e0706eb1514bf9
git -C quant checkout --detach FETCH_HEAD
mkdir -p zbs-tables
zbs_url=https://raw.githubusercontent.com/w2ll2am/diagonal-ramsey/c2875f33a9d5c89f71c68f51b5767550570b5603/Solutions/P06/P0r12
for name in T TD0 TD1 TD2 TD3; do
  curl -fsSL "$zbs_url/$name.lean" -o "zbs-tables/$name.lean"
done
python3 -I quant/research/tier2/ramsey-zbs/search/parse_zbs.py zbs-tables/T.lean zbs.json
python3 -I verify.py A quant zbs.json certificate.json --write-delta delta.json
python3 -m venv .replay
.replay/bin/python -m pip install --only-binary=:all: python-flint==0.9.0
.replay/bin/python -I verify.py B quant zbs.json certificate.json --write-delta delta.json
~~~

The Lean endpoint uses the diagonal Ramsey number definition in the prize project. It proves the decimal comparison and derives the limsup and eventual exponential bound from the explicit finite bank bound. The combinatorial bank theorem enters the Lean implication as a hypothesis. The two declarations were checked with Lean 4.33.1 at formal-conjectures revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53. In a built copy of that project, run the command below after replacing the path with the location of this directory. The module prints the axioms of both declarations. [Lean endpoint](Endpoint.lean)

~~~sh
lake env lean -j1 /absolute/path/to/cd3/Endpoint.lean
~~~
