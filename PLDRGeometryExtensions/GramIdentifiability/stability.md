# Gram recovery with quadratic dependence on the completion bound

For exact Gram observations with a positive normalization floor, positive radial margins and positive least gain on centered directions, the inverse bound grows quadratically in the common Schur witness radius. We sharpen the completion factor and prove it optimal for completion alone, even for rank-one Grams of width two. A separate width-two family exhibits inverse-square amplification with scaled limit four. The width-two normalized inverse is treated separately below.

This project formalizes Section 3.3, equation (3.5) and its sharpness family in Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1).


## Which constant is optimal

For each Gram use a centered $p$ with $D(\mathbf1-p)=0$ and $\|p\|\le\sqrt d\,u$, where $u=|\tau|$. With radial margin at least $m>0$, floor $\varepsilon>0$ and centered least gain $\kappa>0$, the inverse bound multiplies the observation gap by $\sqrt{L(u)\varepsilon}/(\kappa m^{3/2})$. Full centered row rank gives a certificate without a prescribed radius. For $d\ge2$ a lower bound $g>0$ on all but one absolute gain gives $\kappa\ge g/\sqrt d$.


The original `sharp` is the gain-sensitive estimate with squared completion factor $2+4u^2+u^4$. In [Optimal](Proofs/Optimal.lean), $L(0)=1$ and for $u>0$ the new factor is the top eigenvalue of
$$
\begin{pmatrix}2+4u^2&2u^3\\2u^3&1+u^4\end{pmatrix}.
$$
Split the difference along the constant axis and its orthogonal complement. With off-axis norm $x$ and centered block norm $y$, the kernel equations bound the missing scalar by $2ux+u^2y$. The squared centered energy is $x^2+y^2$. The full energy adds $x^2$ and the squared scalar. At zero both row sums vanish. At one the new factor is $4+2\sqrt2<7$.

For a positive top eigendirection $(x,y)$ take one-row Grams of $(a+t,a-t)$ with $(a,t)=(u,1)$ and $(u-h(x+uy/2),1+hy/2)$. Passing the scaled inequality to $h\downarrow0$ forces any completion factor to dominate the top eigenvalue. At zero a nonzero centered difference attains one.

The right limit is two. Read [`optimal_completion`](Challenge.lean#L247) with [`factor_le`](Challenge.lean#L252). The [endpoint example](examples/stability.py) approaches the unit-radius constant along rank-one secants. The estimate [`improved`](Challenge.lean#L258) also incorporates normalization. The [`inverse_square`](Challenge.lean#L230) curves $(1,t)$ and $(2,t/2)$ use radii $1/t$ and $4/t$.

For unit gains and $0<m<1$, the supremum over varying widths lies outside the formalization. The gain and fiber analysis builds on PLGA-Gram-Identifiability.


## Proof guide

All matrices use the original feature coordinates. Witness uses p equal to the Schur vector times the square root of the width, so the kernel equation is D(1−p)=0. The bound holds for every pair of such certificates. Choosing minimum-norm solutions gives the manuscript parameter. In GainFloor one distinguished index can be omitted, so g can equal the second smallest absolute gain. The definition of kappa uses the infimum of the squared norm on the centered unit sphere followed by a square root.

An algebraic two-point inequality replaces integration of the inverse derivative. The Schur comparison follows from the kernel equations and Cauchy–Schwarz. The inverse-square example uses a rationalized secant, without any asymptotic expansion. No projection of rounded observations onto the feasible set is assumed.

## Normalized inversion at width two

**Analytic deduction.** Fix a positive query length, shared shift and gains, $\kappa^2=(\gamma_1^2+\gamma_2^2)/2>0$, floor $\varepsilon>0$, margin at least $\mu$ with $0<\mu<1$, and witness radius $u\ge0$. The two centered unit directions give this value of $\kappa$. Use the orthonormal mean and contrast basis. In these coordinates `Witness` says the Gram kills $(1,-r)$ for some $|r|\le u$. A positive semidefinite Gram is therefore zero or
$$
D=\begin{pmatrix}x^2/y & x\\ x & y\end{pmatrix},\qquad y>0,\quad x=ry.
$$
One query row $(x,y)/\sqrt y$ realizes it, with extra zero rows if needed. Put $a=(y+x)/2$, $b=(y-x)/2$. In the original features the two centered rows have entries $(a,-a)$ and $(-b,b)$. With
$$
f(t)=t/\sqrt{\varepsilon+t^2},\quad
R=\sqrt{\varepsilon(\mu^{-1}-1)},\quad
d(t)=1/f'(t)=(\varepsilon+t^2)^{3/2}/\varepsilon,\quad h_r=(1-r)/(1+r),
$$
`Margin` is exactly $|a|,|b|\le R$. Gram and observation distances are Euclidean in $(x^2/y,\sqrt2x,y)$ and $\sqrt2\kappa(f(a),f(b))$, with zero interpreted continuously.

For $u>0$ the least Lipschitz constant is
$$
\frac{1}{\sqrt2\kappa}\max_{0\le r\le u}
\left\|B(r)\operatorname{diag}\big(d(R),d(h_r R)\big)\right\|_{\rm op},
\qquad B(r)=\begin{pmatrix}2r-r^2&-2r-r^2\\\sqrt2&-\sqrt2\\1&1\end{pmatrix}.
$$

**Local sharpness.** Reflect the two features so $r=x/y\ge0$. Then $b=h_r a$. Differentiating with respect to the two unscaled observations gives the columns of $B(r)$ multiplied by $d(a),d(b)$. Increasing $a$ to $R$ increases both scales weakly, hence increases the product with its transpose in positive semidefinite order. Approach any maximizing boundary point from inside the cone and square. Short secants along a maximizing right singular direction approach the derivative norm.

**Upper bound for every secant.** Pull the straight observation chord back through $f^{-1}$. Oddness and monotonicity preserve $y=a+b\ge0$, but the chord may leave $|x|\le uy$. Extend the first Gram coordinate by
$$
H(x,y)=\max_{|p|\le u}(2px-p^2y).
$$
This agrees with $x^2/y$ inside, is zero at the origin and clips the optimizer to $\pm u$ outside. When $x>uy$, we have $a\ge0$ and $b<h_u a$. For $u\le1$ the endpoint values of $b$ are nonnegative, so $0\le b\le h_u R$. For $u>1$ the endpoints satisfy $b\ge h_u R$ and outside this side $b<0$. Hence $|b|\le |h_u|R$ in both cases. The derivative bound at $r=u$ applies. Reflect for the other side. The maximum of these uniformly Lipschitz linear forms is Lipschitz, and the inverse radial map has bounded derivative on the chord. The resulting absolutely continuous path has the stated speed bound almost everywhere. Integrating bounds the secant.

At $u=0$ restrict to $a=b$, giving $d(R)/\kappa$. At $\mu=1$ only the zero Gram remains. For $\varepsilon=\kappa=u=1$ and $\mu=1/2$, a 10,001-point scan gives about 4.307 compared with 7.391 from the product estimate.

**An endpoint can miss the maximum.** Set $\varepsilon=\kappa=1$ and $u=\mu=1/2$. The objective is 4 at $r=0$. At $r=u$, set $W=B(u)\operatorname{diag}(d(1),d(1/3))$. The leading principal minors of $32I-W^\top W$ are $7/2$ and $35648/729$, both positive. Thus the endpoint gives strictly less than 4.

[Return to the project and proof index](README.md)
