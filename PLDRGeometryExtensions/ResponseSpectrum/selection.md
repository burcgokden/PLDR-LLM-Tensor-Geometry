# Numerical rank bounds for selection and weighting of calls

Start with [`coupled_mixture`](Proofs/Mixture.lean). A common distribution over directions can exclude a count even when every single direction passes. Equality excludes the proposed count. Passing this necessary test supplies no weights.

This project proves follow-up results on the observability problem in Section 4 of Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1).

## Mix before sorting

[Start with the exact three-row test](examples/selection.py). Let $A_\omega$ stack $p$ blocks $\sqrt{\omega_i}J_i$ on $n$ inputs, $\omega_i\ge0$. Count singular values strictly above $\tau\|A_\omega\|_{\rm op}$ with $\tau>0$. Write $\lambda_j$ for the decreasing eigenvalues of the **unweighted** pooled input Gram and $b_r\ge1$ for an upper bound on each call rank. With one common probability vector on unit directions form $g_i=\sum_j\alpha_j\|J_iv_j\|^2$, then sort these energies increasingly. A count at least $r>0$ requires
$$
r\le\min(n,pb_r),\qquad \lambda_r>0,\qquad
S_r=\tau^2\sum_{0\le\ell b_r<r}\frac{g_{(\ell+1)}}{\lambda_{r-\ell b_r}}<1.
$$

[The mixture theorem](Proofs/Mixture.lean#L14) uses one distribution $\alpha_j$ on finitely many unit directions $v_j$. Form $g_i=\sum_j\alpha_j\|J_iv_j\|^2$ within each call, then sort the calls. The same strict test holds because $\sum_i w_i g_i=\sum_j\alpha_j\|A_w v_j\|^2\le\|A_w\|_{\rm op}^2$. Choosing a different distribution for each call loses this justification.

Take the three rows of $J=I_3-\tfrac4{15}\mathbf1\mathbf1^\top$ as calls with $b=1$, $r=3$ and $\tau=1/3$. The unweighted squared singular values are $1,1,1/25$. For each real unit vector $v$ let $z=Jv$. Then
$$
S_3=(\|z\|^2+24\min_i z_i^2)/9\le\|z\|^2\le1.
$$
Equality throughout requires $v\perp\mathbf1$, hence $z=v$, with all three magnitudes equal. Three equal nonzero magnitudes with real signs cannot sum to zero. Every individual direction therefore passes. Mix $(1,-1,0)/\sqrt2$ and $(1,1,-2)/\sqrt6$ equally. The three energies are all $1/3$, giving $S_3=1$. This excludes rank three under every weighting. Equal weights attain rank two. The [exact check](examples/selection.py) also shows why averaging scores after sorting misses the exclusion. The example illustrates the theorem and lies outside the selection.

## A strict cutoff for the selected stack

Let $N_A(x)$ count eigenvalues of the full input Gram strictly above $x$ and $G_k$ sum the $k$ smallest directional energies for a common unit vector. For $|S|\ge k$ the numerical rank of $A_S$ is at most $N_A(\tau^2G_k)$. For arbitrary nonnegative weights, stack $\sqrt{w_i}J_i$. Its count is at most $\ell b+N_A(\tau^2G_{\ell+1})$ for every $\ell$ below the number of calls, where $b$ bounds individual ranks. Minimize over $\ell$. The bound also covers repetitions and zero weights. Compare [Fickus and Mixon on erasure robustness](https://arxiv.org/abs/1202.4525).

The bound can be trivial. At $\tau=1$ the identity has count zero and condition number one. For a nontrivial example take two copies of each row $(1,\pm1/2000)$ with direction $e_1$. The full Gram is $\mathrm{diag}(4,10^{-6})$ and $G_1=1$. At $\tau=10^{-3}$ the $\ell=0$ test counts only the first eigenvalue, excluding full numerical rank for **every** weighting. Positive weight on both signs gives algebraic rank two, so the general theorem gives a norm product of at least 1,000. The two column norms have ratio 2,000. Every left inverse therefore has norm product at least 2,000, attained by the pseudoinverse at balanced sign weights. One sign alone has no left inverse. No archived measurement is needed.

## Coupling the deletion counts

Write $\lambda_1\ge\cdots\ge\lambda_n$ for the full input Gram spectrum and $g_1\le\cdots\le g_p$ for the ordered squared responses to a common unit vector. For $b\ge1$, $\tau>0$ and positive rank $r$, `coupled` requires $r\le\min(n,pb)$ and $\lambda_r>0$ before testing
$$
S_r=\tau^2\sum_{\ell b<r} g_{\ell+1}/\lambda_{r-\ell b}<1 .
$$
The Lean arrays start at zero. On the kernel of the heaviest $\ell$ blocks the remaining weights are bounded by the next weight. Multiplying the resulting strict inequalities by ordered energies and applying rearrangement bounds the sum. A zero stack cannot reach a positive rank. Vanishing included energies give sum zero. The supporting lemmas `cost_mono` and `cost_implies_weighted` in [Coupled](Proofs/Coupled.lean) justify binary search on valid ranks and recover each earlier bound. Only `coupled` from that module is selected. Passing this necessary test supplies no weights. Signed combinations, rowwise changes and additional calls are outside this model.

For rows $(1,1/2),(2,-1/4)$, $v=e_1$, $b=1$, $\tau=1/2$, both individual ratios $4/5,1/4$ pass. The sum is exactly one and excludes rank two. See the [exact regression](examples/selection.py) and compare [Balan et al.](https://arxiv.org/abs/1609.02233).

## Two checks on a fixed panel

[Proofs.Panel](Proofs/Panel.lean) proves two further consequences outside the twelve selections.

* **Normalization.** With a common unit $v$ and all $g_i=\|J_iv\|^2>0$, set $K_i=J_i/\sqrt{g_i}$ and $u_i=\omega_i g_i$. This bijection on nonnegative weights preserves every stack. In `normalized_cut` take $b_r$ at least the output row count. Use the rank and positivity guards above, with the pooled spectrum of $K$ and every directional energy equal to one.
* **Paired directions.** For common unit $x,y$, if $\|J_i y\|^2\le\tau^2\|J_i x\|^2$ for each call then `two_directions` excludes full numerical rank. Sum with the nonnegative weights and bound $\|A_\omega x\|$ by the operator norm. Equality at the cutoff, zero weights and singular stacks are allowed. No division is required. When an exact left inverse exists, `inverse_bound` applies for positive $\tau$.

## Numerical interpretation

A certificate for a candidate rank $r$ uses the pooled singular values at one-based indices $r,r-b,r-2b,\ldots>0$. For a next-rank witness start at $r+1$ instead. Record those denominators, the direction energies and the orders used. For fixed orders the expression is linear in the mixture. A convex average of orders bounds the sorted minimum from above, so checking the vertices suffices for that upper bound. One mixture attaining a score at least one rules out the next rank.

For a common relative perturbation bound $0\le e<1$ on the energies and singular values used in a ratio, the upper multiplier is $(1+e)/(1-e)^2$ and the lower multiplier is $(1-e)/(1+e)^2$. This is a conditional test. Compare the small singular values separately on a fresh computation and repeat the inequalities on its inputs. Exact arithmetic on stored scalars gives no enclosure of the error in differentiation or in the singular value decomposition.

### Recomputed 128-token blocks

For each of 70 heads, use 64 compressed binary64 calls of size $64\times2079$. The [archived pilot](../../pilot/README.md) supplies fits and spectra. Applying a new direction to each call requires regenerating the blocks. An SVD of the normalized stack proposes a weak direction. The test below checks its rounded coordinates independently of the SVD.

Round two unit proposals after multiplying by $2^{49}$ to nonzero integer vectors $a,c$. For the `frexp` exponent $e_i$ of the largest absolute entry, round $2^{49-e_i}J_i$ to $M_i$. The row error on $z$ is at most $\|z\|_1/2$. In 64 rows put $D_i=\lfloor\|M_i a\|_2\rfloor-4\|a\|_1$ and $U_i=1+\lfloor\|M_i c\|_2\rfloor+4\|c\|_1$. Require $D_i>0$ and $10^{2k}U_i^2\|a\|_2^2<D_i^2\|c\|_2^2$ on every call. The directions in the theorem are the exact unit normalizations of $a,c$.

On the recomputed blocks this excludes full numerical rank under every nonnegative whole-call weighting at $10^{-8}$ on 70 heads and at $10^{-9}$ on 69. Model 1, head 12 is the exception at the smaller cutoff. Its archived unweighted count there is 2,079. A bound of $2.488\cdot10^{-9}$ on the largest ratio forces a norm product above $4.01\cdot10^8$ for any exact left inverse. This does not imply a loss of algebraic rank.

If each block perturbation has operator norm at most $\epsilon\|J_i x\|$, $0\le\epsilon<1$, a ratio bound $\rho$ becomes $(\rho+\epsilon)/(1-\epsilon)$. No such bound on decoder, differentiation or QR error is assumed or established by this experiment.

## Two further implications for all weightings

The [panel lemmas](Proofs/Panel.lean) use the same strict cutoff as the 12 selected theorems. The following two results are additional proofs. Neither assumes that the stack is nonzero.

**Mixed directions.** Let $G_i=J_i^\top J_i$. Write $X=\sum_j x_jx_j^\top$ and $Y=\sum_k y_ky_k^\top$, with both sums of squared vector norms equal to one. If $\operatorname{tr}(G_iY)\le\tau^2\operatorname{tr}(G_iX)$ for every call, `mixed_exclusion` rules out full numerical count for every nonnegative weighting. Indeed, full count would give a strict lower bound on the weighted action on every nonzero $y_k$, while the weighted action on the $x_j$ is at most the top squared singular value.

For an example, let the squared responses on $\mathbb R^3$ be $(u_i^\top z)^2+z_3^2/8$ with horizontal axes at angles $0,120,240$ degrees. At $\tau=1/2$, $X=\operatorname{diag}(1/2,1/2,0)$ and $Y=e_3e_3^\top$ attain equality. The sum Gram is $\operatorname{diag}(3/2,3/2,3/8)$. A single pair would require vertical $y$ and horizontal $x$ with three projections of squared size $1/2$. The projections sum to zero, impossible for three numbers of equal nonzero magnitude.

For finite nonempty call and input sets and $\tau>0$, the converse has a convex proof outside these declarations. If no trace-one positive semidefinite pair works, the compact convex image of $(X,Y)$ under the trace differences is disjoint from the closed negative orthant. Strict separation gives a nonnegative normal $\omega$ with positive minimum. Minimizing over the two trace-one matrices gives $\lambda_{\min}(G_\omega)-\tau^2\lambda_{\max}(G_\omega)>0$, where $G_\omega=\sum_i\omega_iG_i$. This alternative concerns full count only.

**A common subspace.** Suppose $Q$ has $q$ orthonormal columns, $x$ is unit, $T\ge0$ and $\tau>0$. If $\|J_iQ\|_F^2\le T\tau^2\|J_i x\|^2$ for every call, `trace_bound` gives $r_\tau(A_\omega)+q\le n+T$. The projection masses on an eigenbasis sum to $q$. Each is at most one and the total above the cutoff is at most $T$. Thus an integer cap is $n-q+\lfloor T\rfloor$. For a zero stack the count is zero.

The [reproduction instructions](../../pilot/README.md#checking-the-128-token-rank-bounds) give the integer witnesses. For model 1, head 12, call 6 has the largest pair bound. At $10^{-9}$ the pair test is inconclusive on this head, and a separate equal-weight certificate proves full count. At $10^{-8}$ the subspace tests give 2,065 and 2,013 on this head and 2,004 on head 10. A separate [reweighted search](../../pilot/rank_proposals.py) gives 1,999 and 1,995 for heads 12 and 10 respectively. The latter test uses 115 rows for head 12. With a new reference and [127 fixed rows](../../pilot/README.md#a-new-reference-and-127-directions), the worst call is 51 and $T<45.28$ gives **1,997**. The search changes the trial subspaces. The final trace inequalities use the original calls and hold for every nonnegative whole-call weighting. These are upper bounds on the identified compressed binary64 matrices. Attainment and transfer to exact decoder derivatives require further evidence.

## Proof guide

The eigenvalues are those of the real input Gram. They are squared singular values, including zeros. The operator norm is the square root of the maximum, padded with zero for the empty domain. The comparison uses a sum of three positive semidefinite matrices. Its kernel is zero by the strict high-subspace inequality and the weak low-subspace inequality. Rank subadditivity gives the count.

The call bounds extend the observability discussion in Section 4 of the preprint. No numerical claims about archived Jacobians are assumed or certified. We use a common finite output space for the calls. Shorter blocks can be padded by zeros. Selection keeps zero rows at omitted calls, which leaves the input Gram unchanged.

[Return to the project and proof index](README.md)
