# Uniform distortion for polarized Gram tensors with simultaneous errors

For width $w\ge3$, any nonempty finite token set and either polarization, a minimum exists on every fixed dyadic grid. For **$a>0$**, the minimum satisfies two finite lower bounds. The exponent $a$ sets the required divisibility of the correction. The independent exponent $b$ controls the precision of the realized array.

This project formalizes [Appendix C, Theorem C.2](https://arxiv.org/pdf/2612.25854v1#page=79) and extends it with a fixed-grid lower bound for $a>0$, attainment and a zero-loss criterion.

## Error model and finite check

Write $Y=D+2^aH+E$ for the ordered product target, realized array, divisible correction and residual. Require $H$ and $2^bD$ integral in the original coordinates. Only $E$ is charged. Sum its squared Frobenius mass over **all** ordered token blocks and divide by $|T|w^{2N}$. The flags can require integer site maps or forbid the correction by setting $H=0$. Both allow zero labels.

Let $r=w(w+1)/2$ minus one for centering, $\delta=r/w^2$ and $\Delta=\max(0,1-m\delta^N)$. For **$a>0$**, $N,m,b\ge0$ and all four flag settings, [finite_bounds](Challenge.lean#L579) and [grid_lower](Challenge.lean#L600) give

$$
\max\{0,1-m\delta^N-2b/a,\Delta/4^b\}\le\min x\le\Delta+\delta^N .
$$

At centered width three and $N=m=2$, $\delta^N=25/81$ and the exact budget is four labels. The [exact arithmetic](examples/distortion.py) separates the two lower bounds.

| Exponents | Consequence |
| --- | --- |
| $a>0$, $b=0$ | The minimum lies in $[31/81,56/81]$. |
| $a=b=1$ | The determinant term clips to zero. The grid term still gives $31/324$. |
| $a=0$, any $b$ | With corrections allowed, $D=E=0$ and $H=Y$ give zero loss even with $m=0$. Forbidding corrections gives unit loss at $m=0$. |

For $a>0$, $I-2^aH$ on a diagonal block is invertible modulo two. Subtracting the realized block costs at most $mr^N$ in rank. The integral residual $2^bE$ has squared mass at least its rank. Summing the diagonal estimates and using nonnegativity on every other block proves the [fixed-grid bound](Proofs/Grid.lean). For $a>0$ and $N\ge1$, [zero_loss_iff](Proofs/ZeroLoss.lean) combines this bound with exact integer recovery. At or above the ceiling take $D=Y$ and $H=E=0$.

The grid term can shrink as $b$ increases. At fixed width the difference between the minimum and $\Delta$ tends to zero uniformly over budgets and token spaces for $a_N>0$ and $b_N/a_N\to0$. The [boundary checks](examples/zero_loss.py) include power zero and a two-token example.

## Why the infimum is attained

The definition `distortion` uses `sInf`. Fix the power, dimensions, flags and exponents. Put $Z=2^bD$ in the original coordinates. The manuscript calls the realized array $Z$ and its correction $G=2^aH$. Here the integer matrix $R=2^bY-Z-2^{a+b}H=2^bE$ gives, for every feasible loss $x$,

$$
4^b\lvert T\rvert w^{2N}x=\sum_{i,j}|R_{ij}|^2\in\mathbb N .
$$

All ordered token pairs contribute. Zero maps with $H=0$ give loss one. The scaled losses thus form a nonempty set of natural numbers, with a least member. Its preimage minimizes the loss because the scale is positive. [Attainment](Proofs/Attainment.lean) proves [`distortion_mem_lossSet`](Challenge.lean#L610) by this argument. The earlier lemma `attainable` supplies a feasible upper bound. The minimum proof needs neither bounded factors nor compactness.

For $a>0$, [`grid_lower`](Challenge.lean#L600) gives a quantitative gap. For $N\ge1$ as well, [`zero_loss_iff`](Challenge.lean#L605) identifies its zero threshold for both forms and all four flag settings. For $a>0$ at centered width and power four, $r=9$. Nine labels leave loss at least $6487/(65536\cdot4^b)$ and ten suffice for zero. Existence still holds at $a=0$ or $N=0$. Varying the grid changes the set being minimized.

## Proof guide

Physical width w equals d+2 in Lean. The parameter c selects centering, ints requires integer site maps and noG forces the divisible error to vanish. T may be any nonempty finite token space at each power. The density is the reciprocal of the exponential base w²/r. The cost per copy is −log₂ δ bits. The grid is imposed on the realized tensor in the original coordinates. The lemmas slice_mass and target_mass identify the two sums with squared Frobenius norms. The integer rectangular construction from Theorem C.1 gives a partial identity by retaining rows. Iterating its rounding bound gives an upper remainder of density to the Nth power, independent of m.

The converse follows the determinant method in [OpenAI, Arithmetic tensor geometry, Theorem 2.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf). For $a>0$, binary rank suffices at $b=0$. At $b>0$, divisibility of minors gives the determinant estimate $\max(0,1-m\delta^N-2b/a)$.

## When precision stops mattering

These two [additional Lean proofs](Proofs/GridRefinements.lean) are outside the 40 selected statements. Write $b_g=b$, $\delta=r/w^2$ and $\Delta=(1-m\delta^N)_+$. The token type is finite and nonempty.

* **No correction.** `no_correction_lower` gives $D\ge\Delta$ for $w\ge3$ even at $a=0$. A minimizing tuple with $H=0$ works at every positive exponent $k$. The finite lower estimate gives $D\ge\Delta-2b_g/k$. Choosing $k$ larger than $2b_g/(\Delta-D)$ rules out any positive gap.
* **Integral sites.** `effective_grid` proves equality of attainable loss sets at $b_g$ and $b_*=\min(b_g,Nv_2(q))$, where $q=2$ ordinarily and $q=2w$ after centering. The entries of $q^ND$ are integers before adding the correction. Bézout combines that numerator with $2^{b_g}D$ to give $2^{b_*}D$. Multiplication recovers a finer numerator. Thus for $a>0$ the two lower estimates can use $b_*$ in both $(1-m\delta^N-2b_*/a)_+$ and $\Delta/4^{b_*}$.

At centered width three with $N=m=2$, the grid estimate at $a=b_g=1$ is $31/324$, while forbidding corrections gives at least $31/81$. With integral sites, $q=6$ gives identical sets for $b_g=2,3$. At power zero $b_*=0$. The [examples](examples/distortion.py) also test zero labels and a two-token target.

## A one-label test with no correction

On a single matrix let $S(A)=(A+A^\top)/2$, $E=\mathbf1\mathbf1^\top/w$ and $C=I-E$. The ordinary source on matrix units is an orthogonal projector of rank $r=w(w+1)/2$. Taking identity sites at $N\ge1$ gives loss $1-(r/w^2)^N$ on the grid $b\ge N$. Indeed the tensor projector keeps exactly $r^N$ units of squared Frobenius mass per diagonal token block.

For the centered source $R=S(A)C$ the real output map $R\mapsto R+R^\top E$ gives $S(A)-ES(A)E$. This orthogonal projector has rank $r-1$. The coefficient between different diagonal units is $-1/w^2$, hence $(-1/w^2)^N$ in the corresponding tensor entry. An odd divisor of $w$ prevents this projector from lying on any dyadic grid.

The [exact examples](examples/distortion.py) check symmetry, idempotence, trace, squared residual and least common denominator. At widths 3, 4, 5, 6 and 8 the centered denominators are 18, 16, 50, 36 and 64. At $w=4$, $N=1$, $b=4$ real sites achieve $1-9/16=7/16$ this way. Integral sites force $8D$ integral, excluding the coefficient $-1/16$.

## The centered one-label minimum

[`one_label_centered`](Proofs/OneLabel.lean) answers the integral realization question. Put $r_c=w(w+1)/2-1$ for $w=d+2\ge3$. For any finite nonempty token type, one label, $H=0$, $a\ge0$ and $0\le N\le b$, the minimum is
$$
1-(r_c/w^2)^N.
$$
This holds for integral sites and for unrestricted real sites. At width four one bit already suffices for loss $7/16$ at one copy. Here both inputs change. The [fixed second input construction](integer.md#identity-at-the-second-input) concerns exact recovery at the ceiling.

**Change of coordinates.** On both inputs apply $(Ux)_0=x_0$ and $(Ux)_i=x_0+x_i$ for $i\ne0$. The coefficient matrix `input` has input rows, so it stores $U^\top$. Write $R=US(A)U^\top C$. Set the output corner to zero. For $i>0$ put $R_{0i}-R_{00}$ in both positions $(0,i),(i,0)$. For $i,j>0$ use $R_{ij}-R_{i0}-R_{0j}+R_{00}$. These integer contrasts cancel every row mean. They leave
$$
P(A)=S(A)-A_{00}e_0e_0^\top.
$$
The proof `realizes` checks this identity on matrix units. The result is the orthogonal projector onto symmetric matrices with zero corner.

**Grid and loss.** Tensor all three sites and regroup the word indices. Use $P^{\otimes N}$ on each matching token block and zero elsewhere. The resulting $D$ has integral numerator $2^ND$, so multiply that numerator by $2^{b-N}$ for the required grid. A repeated off-diagonal coefficient gives $2^{-N}$ exactly. Factoring sums over words gives $D^\top D=D$ and trace $|T|r_c^N$. Each matching block contributes residual squared mass $w^{2N}-r_c^N$. Dividing by $|T|w^{2N}$ gives the formula, with the reverse inequality from `no_correction_lower`. The [exact checks](examples/distortion.py) exercise widths 3–12 at one copy, 3–6 at two copies and width 3 at three copies. Two tokens at $(w,N)=(3,2)$ give $1792/(16\cdot2\cdot81)=56/81$.

### Why one bit is necessary for a single token and copy

**Analytic deduction, including token mixing.** Take $N=m=1$, centering, $H=0$ and any exponent $a$. Let $s>0$ be the number of tokens, $w\ge3$ the width and $r=w(w+1)/2-1$. Even with arbitrary real sites, the minimum at $b=0$ is at least
$$
1-r/w^2+1/(sw^2).
$$
Thus the rank bound $1-r/w^2$ is attained exactly when $b\ge1$, for either site flag. Sufficiency follows from [the one-label proof](Proofs/OneLabel.lean). At $s=2,w=4$ the lower bound is $15/32$ at zero bits and the minimum is $7/16$ at one bit. The first number is a lower bound only.

**Equality forces one coordinate projector.** The flattened output in `imageOf` has rank at most $r$. For any diagonal token block $D$, with $P$ the orthogonal projector onto its range,
$$
\|I-D\|_F^2=w^2-\operatorname{rank}D+\|P-D\|_F^2.
$$
The two residuals have orthogonal ranges. Equality in the summed bound forces rank-$r$ projectors and zero off-token blocks. All their row spaces lie in the same space of dimension at most $r$, so the projectors coincide. At $b=0$ the projector is integral. Its diagonal entries are in $[0,1]$ and equal the squared column norms, so all off-diagonal entries vanish. The common image $V$ is spanned by matrix units.

**Eliminating the token factors.** The centered slice space is the space of symmetric forms orthogonal to $\mathbf1\mathbf1^\top$. A basis with first vector $\mathbf1$ turns it into $U=\{S=S^\top:S_{00}=0\}$. Absorb this congruence into the two input sites. The output map preserves the full slice span since the final rank is $r$. There is therefore an isomorphism $\Phi:U\to V$ with
$$
A(I_s\otimes S)B^\top=I_s\otimes\Phi(S).
$$

For $0\ne z\perp e_0$, put $A_z=A(I_s\otimes z)$ and define $B_z$ similarly. At $S=zz^\top$ the rank is positive, divisible by $s$ and at most $s$, hence it is $s$. Write $\Phi(zz^\top)=a_z b_z^\top$. Comparing column and row spaces gives $A_z=R_z\otimes a_z$ and $B_z=R_z^{-\top}\otimes b_z$ with $R_z$ invertible. For a single token the factors are already scalars.

For independent $z,t$, suppose $R_z,R_t$ were linearly independent. Their inverse transposes would also be independent. Since the tensors for $z+t$ are decomposable, contracting their first factors by two dual functionals forces both $a_z\parallel a_t$ and $b_z\parallel b_t$. This would make the two square images proportional, contradicting injectivity. Thus the common token factor can be canceled by multiplying the sites on the left by $R^{-1}\otimes I$ and $R^\top\otimes I$.

Take the same diagonal token block of the resulting sites, denoted by $A_0,B_0$. On $e_0^\perp$ the sites now preserve the token. In $e_0z^\top+ze_0^\top$ one factor in each term already enforces the matching token. Thus $\Phi(S)=A_0SB_0^\top$ on these mixed terms and on all squares in $e_0^\perp$. They span $U$.

**Contradiction in feature space.** If both maps are singular, independent kernel vectors give two kernel squares whose span contains a nonzero zero-corner form. A common kernel vector $v$ instead kills $vz^\top+zv^\top$ for nonzero $z\perp e_0$. Exchange and transpose the sites if necessary so $B_0$ is invertible. Right multiplication by $B_0^{-\top}A_0^\top$ sends every coordinate generator of $V$ to a symmetric matrix supported on one row, hence diagonal. Thus $(A_0z)(A_0z)^\top$ is diagonal for every $z\perp e_0$. The square test makes $A_0$ injective there, but a linear space supported on the union of coordinate axes has dimension at most one. This contradicts $w-1\ge2$. The integral residual mass must exceed $s(w^2-r)$ by at least one. Necessity at higher powers remains open.

[Return to the project and proof index](README.md)
