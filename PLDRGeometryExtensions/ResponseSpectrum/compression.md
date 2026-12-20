# Output spectrum and optimal compression of the centered response

For a nonzero centered response differential J in orthonormal Frobenius coordinates and ν > 0 probe rows, the coefficient matrix H satisfies HᵀH = νJJᵀ. At each power the optimal relative squared loss through a limited output dimension equals the discarded mass of the product distribution of normalized squared singular values. Its Shannon entropy is achievable in bits per copy. Strictly smaller rates force optimal loss to tend to one.

This project formalizes Theorem 4.4 and the one-direction identity in Section 4.4 in Burc Gokden, [Tensor Restriction and Next-Token Response in Power Law Graph Attention](https://arxiv.org/abs/2612.25854v1).

Check the orthonormal quotient basis first. The reduction in [`covariance`](Challenge.lean#L100) and the one-direction identity [`direction`](Challenge.lean#L106) lead to [`spectrum_and_rate`](Challenge.lean#L113) for [Theorem 4.4](https://arxiv.org/pdf/2612.25854v1#page=16). This is an output approximation problem. The [call selection](selection.md) results instead test a relative cutoff on an input Gram.

## From a response to a coding problem

The basis $P$ satisfies $P^\top P=I$ and $PP^\top=\Pi$. There are $\nu$ matching-token blocks $PJ^\top$ and all other blocks vanish. Thus $H^\top H=\nu JJ^\top$ and the common scale cancels. For $p_i=\sigma_i(J)^2/\|J\|_F^2$ the relative optimum at power $N$ equals one minus the sum of the largest $b$ masses in $p^{\otimes N}$, padded by zeros. An attaining projection competes with every allowed factorization. Below entropy, arbitrary approximants have lower limit at least one for relative squared error. The zero approximation caps the optimum at one.

For a prescribed unit input direction $W$, the retained fraction $\|JW\|^2/\|J\|_F^2$ may vanish. This coefficient energy calculation gives no bound on downstream predictive loss or the price of the prescribed direction. For $\nu=2$ and singular values $3,1,0$, the covariance eigenvalues are $18,2,0$. The positive two-copy masses are $.81,.09,.09,.01$. Either tied choice yields loss $.10$ at budget two.

The response reduction supplies the specialized content. Compare [Eckart–Young approximation](https://mathworld.wolfram.com/Eckart-YoungTheorem.html) and [fixed-length source coding](https://ocw.mit.edu/courses/6-450-principles-of-digital-communications-i-fall-2006/5fd6b5c839a76dd0c52d8480c3dad224_book_2.pdf#page=27).

A general invertible coordinate change may alter these fractions. Right-centered coordinates require a metric conversion. Thin QR preserves the right Gram. A fixed unit direction $z$ retains $\|Jz\|^2/\|J\|_F^2$, which can fall below the optimal one-coordinate output budget. Equal masses may be ordered arbitrarily. Oversized budgets retain all mass. The optimal error tends to one below entropy even if some individual approximants have larger errors.

## Proof guide

Columns of P are Frobenius orthonormal coordinates of the centered symmetric quotient. J is the response differential in those coordinates with a common scale across logits. Outputs index columns in the stored coefficient matrix. Spectrum uses squared singular values. Leading chooses the largest weights with arbitrary ties and saturates at full dimension. Factors permits any factorization through at most the specified number of coordinates. Codes gives both an attaining sequence and an eventual lower bound of one minus any positive tolerance on the error of every strictly lower-rate sequence.

The argument uses a weighted diagonal estimate for the converse and a restricted orthogonal basis for attainment. The proof in Typical adapts PLDRGeometry/Typical.lean to exclude zero-probability words from the typical set while keeping the original index types. Rate uses a tolerance of n to the power −1/4. The theorem concerns local response coefficients and makes no inference about next-token log loss.

[Return to the project and proof index](README.md)
