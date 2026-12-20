# Final-layer response and operator substitution

[70-head summary](heads_summary.csv) · [Prefix predictions](prefix_heads.csv) · [Length comparisons](length_summary.csv) · [Model pooling](prefix_models.csv) · [Article panels](article_panels.csv) · [Offsets](offset_summary.csv) · [Competitors](witness_summary.csv) · [Single replacements](replacements.csv) · [Panel bounds](panel_bounds.csv) · [75 substitutions](interventions.csv) · [Joint binary32 checks](precision32.csv) · [Pinned input manifest](sources.json) · [Checksums](SHA256SUMS)

Section 9 of the separately distributed manuscript describes the pilot. The released measurements cover all 14 final-layer heads of the five PLDR-LLM-v51-SOC-110M checkpoints. The primary calls use 128 tokens immediately before each target on both validation and test. The ranks below describe numerical sensitivity. Exact rank, effects of training and performance on other runs require separate arguments or experiments.

## Which gains transfer across calls?

The [128-token results](prefix_heads.csv) use 64 calls from 59 validation articles and 64 calls from 58 test articles. With the validation direction fixed, recomputing its output retained **87.21%** of squared derivative energy at the median head. Freezing that output gave **−0.44%** median gain against zero. Freezing the full map gave **−0.64%**. Retention uses the native response. Prediction gain subtracts the squared prediction residual divided by total derivative energy. Compare predictions in common centered vocabulary coordinates.

The mean rule still computes fresh attention and a fresh suffix derivative. The one-entry rule updates one powered-readout derivative contribution, which itself uses several generator rows. The rule was devised after observing the pooled loss. Its coordinate was chosen on validation. [Readout results](readout_summary.csv) give four summaries for the same 70 heads.

| Aggregation | Mean rule | One entry | Change in percentage points |
| --- | ---: | ---: | ---: |
| Head median | 86.3700% | 86.3738% | +0.0038 |
| Head mean | 82.3089% | 83.7508% | +1.4419 |
| Mean of five model pools | 77.5671% | 86.4647% | +8.8976 |
| Total energy pool | 39.4194% | 83.9075% | +44.4882 |

The median **paired** change was effectively zero. There were 35 increases and 35 decreases. Of 70 absolute changes, 61 were at most 0.01 points and only two exceeded one point. Model 1 supplied 0.999999999419 of total energy. On the full denominator its heads 4 and 1 contributed +41.13930 and +3.34926 points, leaving −0.00039 for the other 68 heads. Excluding both and recomputing the denominator leaves 13.85% of the energy and a change of −0.00280 points.

**Checkpoint and article deletions.** Let $D_m$ sum the mean-rule loss minus the one-entry loss over checkpoint $m$ and $E_m$ sum its squared derivative energy. Pooling computes $100\sum_m D_m/\sum_m E_m$. Giving each checkpoint equal weight averages $100D_m/E_m$. On the first 64 aligned keys, sum the saved binary64 terms as exact rationals using `loss` indices 0 and 4. Hold fits fixed and recompute every denominator after deletion. All ratios were defined.

| Removed | Change in points, equal checkpoints | Change in points, energy pool |
| --- | ---: | ---: |
| Nothing | +8.89763 | +44.48817 |
| Checkpoint 1 | −0.000000245 | −0.000000615 |
| Any one of checkpoints 2 through 5 | +11.12204 | +44.48817 |
| One complete article, across all 58 deletions | +7.48227 to +9.36185 | +37.41136 to +46.80924 |
| Highest two energy heads in every checkpoint | −0.00056 | — |

The pooled improvement is concentrated in checkpoint 1. No single article deletion reverses the equal-checkpoint gain. These are sensitivity ranges for a retrospective rule. Tiny signs depend on stored precision.

### Length and failure counts

[Retrospective scaling](length_scales.csv) by $\sqrt{128/L}$ reused the targets and restarted rotary positions at zero. Both history and endpoint position changed. Each row covers 70 head totals and 4,480 head–call pairs. Medians measure head gains over zero.

| Tokens | Rule | Original median | Negative heads | Scaled median | Negative heads | Negative pairs |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 128 | Mean | 86.37% | 0 | 86.37% | 0 | 15 |
| 128 | One entry | 86.37% | 0 | 86.37% | 0 | 0 |
| 512 | Mean | −72.05% | 69 | 84.65% | 0 | 49 |
| 512 | One entry | −71.81% | 70 | 85.47% | 0 | 40 |
| 1,024 | Mean | −580.38% | 70 | 77.05% | 3 | 235 |
| 1,024 | One entry | −587.97% | 70 | 77.05% | 3 | 233 |

At 1,024 tokens both rescaled rules lost on the same three heads. Model 2 heads 5 and 9 lost on 39 and 35 calls. Model 4 head 10 lost on all 64 calls with −126.08% aggregate gain. At 512 tokens that head lost on 25 of 64 calls. Scaling by $\sqrt{128/L}$ was chosen retrospectively.

**Offset sensitivity.** On the [eighth offset](witness_summary.csv) of model 3, head 5, the transferred direction retained 46.9242%. A cheaper test-fitted competitor reached 47.5138%. Refitting on 59 validation calls gave 48.6697%. The test fit demonstrates feasibility. The [frozen-row certificate](certify_rows.py) concerns a different head and one whole tensor priced strictly below two bits.

**Prospective test.** Freeze fitting, entry choice, length scale, positions, offsets and metrics before inference. Use disjoint articles and a fresh checkpoint family. Include a fixed-endpoint control and report paired gains, energy pools, per-call failures and runtime including the suffix. Evaluate generation quality separately.

The [whole-call rank tests](../PLDRGeometryExtensions/ResponseSpectrum/selection.md#recomputed-128-token-blocks) distinguish fresh matrices from the archived spectra. The supplied summaries alone cannot reconstruct each block on a new direction.

### Retrospective scale and prefix controls

[`scale_diagnostic.py`](scale_diagnostic.py) treats the stored binary64 values as exact rationals. For each head sum the 64 calls' energy $E$, inner product $C$ and prediction energy $P$ for the mean tangent calibrated at 128. Gain is $as-bs^2$ with $a=2C/E$ and $b=P/E$. All head totals improve precisely on $0<s<\min_h a_h/b_h$. To maximize the worst head, test the positive pairwise intersections and stationary points. The active slopes bracket zero, so the tangent lines certify a global maximum.

| Tokens | Upper endpoint | Best scale | Worst gain | Median gain | Active model.head |
| ---: | ---: | ---: | ---: | ---: | --- |
| 67 | 2.618501 | 1.799425 | 47.96% | 78.50% | 1.4 |
| 128 | 1.645074 | 0.942414 | 32.47% | 86.09% | 1.1, 1.4 |
| 256 | 1.052232 | 0.749533 | 45.38% | 85.01% | 1.4, 3.5 |
| 512 | 0.516513 | 0.395492 | 46.73% | 86.78% | 3.5, 4.10 |
| 1,024 | 0.232846 | 0.125331 | 39.81% | 62.67% | 3.5, 4.10 |

At unit scale 69 heads lose at 512 and all 70 lose at 1,024. At 1,024 even a quarter exceeds the endpoint. These optima use test responses. The [proposed study](prospective.md) separates future comparisons from this diagnostic.

Run `python3 prefix_control.py /path/to/pinned-inputs --device cuda:0` to change just the last input to the next distinct terminal token in cyclic panel order. Each batch has two identical inputs and one replacement. The script reports absolute and relative changes by row across all heads in the final layer's rotated queries. Across 64 calls the median Frobenius change on rows 1–127 divided by the original norm was $9.07\cdot10^{-7}$ and $2.13\cdot10^{-8}$ for models 1 and 3. The corresponding medians for models 2, 4 and 5 were below $10^{-13}$. Avoid interpreting differences near arithmetic precision. The duplicates and first rows matched exactly. Each layer constructs its metric from the full query Gram before score masking. Recompute prefixes in full. A last-token change and an intervention holding the last query fixed measure different effects.

## Checking the 128-token rank bounds

Use [the matrix statements](../PLDRGeometryExtensions/ResponseSpectrum/selection.md) to interpret these measurements. A call weight multiplies the entire block by its square root. At cutoff $\tau$, count singular values **strictly** above $\tau$ times the largest. All counts here refer to a particular set of compressed binary64 matrices.

| Cutoff | Heads excluded for every nonnegative weighting | Heads certified to reach 2,079 |
| --- | ---: | --- |
| $10^{-8}$ | 70 | None |
| $10^{-9}$ | 69 | Model 1, head 12 at equal weights |

The pair test alone leaves one case open. Its largest upper bound is about $2.48777248\cdot10^{-9}$ at model 1, head 12, call 6. A separate factor certificate below establishes the positive result.

### Offline checks

Run in `pilot` with Python 3.12 or later and NumPy. The fixture also uses GNU C++ with OpenMP. It exercises signed integer products, malformed inputs, zero weights and the equality boundary for two copies of $\operatorname{diag}(1,2^{-10})$. At exactly $2^{-10}$ any nonzero weighting gives count one. Just below it the count is two. The zero stack always gives zero.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sha256sum -c SHA256SUMS
python3 -m unittest test_panel test_ranks
python3 check_ranks.py
python3 audit_panel.py
python3 audit_ranks.py
python3 trace_example.py
```

[The compressed records](panel_witnesses.json.gz) contain the run environment, all 17 source identities, fit digests, ordered validation and test keys, and the two integer proposals per head. Each head and each call has a SHA-256 over the row-major little-endian binary64 payload without the NumPy header. Indices start at one. The [offline audit](audit_panel.py) checks vector lengths, squared norms, cross-products, strict cutoff flags and maximizing calls. Checking matrix actions also requires the blocks.

The default audit also runs the [rank checks](audit_ranks.py). They bind the complete 139-file manifest, match both stack identities by model and head, check the nested factor identity and reconstruct the error budget, singular bounds, strict ratio and five trace caps with exact rationals. The separate command prints these implications. File hashes matter even when a change leaves an integer square root unchanged. Verification of the Gram radii, residual entries and trace actions from matrices requires the next step.

Read `checks` in each JSON report. `panel_arithmetic` verifies the stated inequalities. `reference_bytes` checks the compressed SHA-256, including for a copy under another name. `manifest`, `factor_arithmetic` and `trace_arithmetic` record checks against the distributed archive. `recomputed` and `action_products` refer only to the two actions per call. `factor_products` and `trace_products` require `--blocks` and `--integers` together for the original five traces and the factorization. The 127-row example reports its own status.

An alternate `--file` can contain internally consistent bounds for which no matrix action has been checked. Multiplying one head's lower bounds by four, its denominators by sixteen and updating its flags can change the conclusion. Use `--require-reference` to reject any byte change. With `--blocks`, a false bound fails when the products are recomputed.

### Recompute from the 17 pinned inputs

Follow the checkpoint setup below and put the files from [sources.json](sources.json) under `inputs` with the listed relative names. The generator also needs PyTorch, SciPy and the pilot data readers. The recorded run used batches of two and binary64. The ordered first 64 interleaved test keys must match `prefix*.npz`. Each call takes the preceding 128 tokens. Both the original analysis and [the generator](generate_panel.py) use [call_blocks](call_energy.py). The retained matrices require about 4.77 GB, plus working memory. Supply an empty output location and use the same device and library versions for byte comparisons.

```sh
inputs=/path/to/pinned-inputs
work=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 generate_panel.py "$inputs" "$work/panel" --batch-size 2 --jobs 2 \
  --device cuda:0 --certificates "$work/records" --retain "$work/blocks"
python3 audit_panel.py --blocks "$work/blocks"
python3 panel_ranks.py "$work/blocks" "$work/records" > "$work/ranks.json"
cmp panel_ranks.json "$work/ranks.json"
python3 rank_proposals.py "$work/blocks" "$work/integers" --generate > "$work/weighted.json"
cmp panel_reweighted.json "$work/weighted.json"
python3 rank_proposals.py "$work/blocks" "$work/integers"
python3 audit_panel.py --require-reference --blocks "$work/blocks" --integers "$work/integers"
python3 replay_files.py "$work/blocks" "$work/integers"
python3 trace_example.py --blocks "$work/blocks"
```

A changed digest defines a different input. To examine a new run independently use `python3 audit_panel.py --pack "$work/records" --blocks "$work/blocks" --file "$work/new.json.gz"`. Keep new results separate. A mismatch of rounded SVD proposals can also change the factor transcript even for identical input bytes.

### From blocks to integer inequalities

Each head has 64 calls of shape $64\times2079$. The projected validation fit proposes a strong direction. A weak right singular vector of the stack normalized along this direction supplies a second proposal. After rounding both at $2^{49}$, [the generator](panel_certificate.py) uses 25-bit limbs. The independent [checker](exact_panel.py) evaluates signed products with [a C++ kernel](panel_products.cpp) and recombines the words as Python integers. Before entry, it bounds both factors by $2^{56}$ in magnitude and the row width by 4,096. Each partial sum therefore has magnitude at most $2^{124}$. All subsequent norms, products and comparisons use arbitrary-precision integers and rationals.

For the largest absolute entry of call $i$ take the `frexp` exponent $e_i$. Round $2^{49-e_i}J_i$ to $M_i$. For a vector $z$ the error in 64 rows is at most $4\|z\|_1$. Use the lower bound $D_i=\lfloor\|M_i a\|\rfloor-4\|a\|_1$ and upper bound $U_i=1+\lfloor\|M_i c\|\rfloor+4\|c\|_1$. Require $D_i>0$ and compare $10^{2k}U_i^2\|a\|^2<D_i^2\|c\|^2$ for each call. These are checks on the proposed coordinates independent of the quality of the SVD.

### A positive result and five subspace bounds

[The rank checker](panel_ranks.py) rebuilds [the factor transcript](panel_ranks.json). For model 1, head 12 the stack $A$ hashes to `8abf0e89825cad4f7cdd0b146073bfe9beb59f20bb7824949a483f1d610c4e2d`. Round $2^{72}A$ to $M$. For a thin SVD $U\Sigma V_0$ propose $L$ and $V$ by rounding $2^{72}U\Sigma$ and $2^{56}V_0$. The verification uses their integer entries.

For each Gram $G=L^\top L,VV^\top$ put $b_i=\lfloor\sqrt{G_{ii}}\rfloor$. Bound the normalized off-diagonal absolute row sums by $\delta$ by rounding each $|G_{ij}|/(b_ib_j)$ upward on a $10^{-15}$ grid and taking the largest sum. Gershgorin applied after normalization by the true row lengths gives conservative singular bounds $(1-\delta)\min b_i$ and $(1+\delta)(1+\max b_i)$. The sum of squares of entrywise ceilings of $|LV-2^{56}M|/2^{56}$ is 11,102,089. In units of $2^{-72}$ the residual is bounded by $\sqrt{11102089}+\sqrt{4096\cdot2079}/2<4792$. Applying this error to the product bounds yields $\sigma_{\min}/\sigma_{\max}>1.01197\cdot10^{-9}$.

For the trace bound, take the last $q$ right singular vectors of the stack normalized along the rounded reference and round their rows at $2^{49}$ to form $Z$. A positive lower bound $\eta$ for $ZZ^\top$ is the minimum diagonal minus the off-diagonal absolute sum in each row. An orthonormal basis for the subspace is $Z^\top(ZZ^\top)^{-1/2}$. Use the same integer action bounds with block shift $52-e_i$ and upper bounds $U_{ij}$ for the rows of $Z$. At $\tau=10^{-8}$ take $T=\max_i\|a\|^2\sum_j U_{ij}^2/(\eta D_i^2\tau^2)$. The cap is $2079-q+\lfloor T\rfloor$.

| Model | Head | $q$ | Cap for all weights |
| ---: | ---: | ---: | ---: |
| 1 | 12 | 14 | 2,065 |
| 1 | 12 | 96 | 2,013 |
| 1 | 10 | 138 | 2,004 |

The [separate search](rank_proposals.py) keeps the three original rows above. For $K_i=J_i/\|J_ix\|$, with $x$ the unit reference, start with equal search weights. Take the bottom $q$ right singular vectors of the stack of $\sqrt{w_i}K_i$ as rows of $V$. Put $c_i=\|K_i V^\top\|_F^2$, multiply each weight by $\sqrt{c_i/\bar c}$ and normalize to mean one. Round the ninth basis at $2^{49}$. Evaluation on the original calls gives the following [additional bounds](panel_reweighted.json) at $10^{-8}$.

| Model | Head | $q$ | Maximizing call | Upper bound on $T$ | Cap for all weights |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 12 | 115 | 43 | 35.681793 | 1,999 |
| 1 | 10 | 138 | 23 | 54.523880 | 1,995 |

Search weights only select proposals. The final inequalities cover arbitrary nonnegative whole-call weights and do not establish attainment. Regeneration used NumPy 2.5.2 and SciPy 1.18.1 with one BLAS thread. Keep the seven signed little-endian int64 arrays for replay. The command without `--generate` checks them against the original calls and both transcripts without an SVD. The factors have shapes $4096\times2079$ and $2079\times2079$, and the five row arrays each have 2,079 columns. The two 138-row arrays have distinct names.

### A new reference and 127 directions

**Finite computation.** For model 1 head 12 at $10^{-8}$, a separate [integer example](trace127/bound.json) gives **1,997** for every nonnegative whole-call weighting. The original 115-row result uses a different reference. This example leaves the five earlier cases and the equal-weight certificate unchanged.

Normalize each call once along the original reference as above. For 22 thin SVDs of the weighted normalized stack, choose the leading right vector $z$ and collect the right vectors below the relative cutoff in $B$. Use $c_i=\|K_i B^\top\|_F^2/\|K_i z\|^2$ in the weight update. Round the last reference and basis at $2^{49}$. Check those integers against the **original** calls with block shifts $52-e_i$. The lower Gram margin is 316912650057028881345088755808. Call 51 maximizes $T=45.279688790134\ldots<1132/25$, giving $2079-127+45=1997$. This upper bound does not establish attainability.

The [checker](trace_example.py) uses the stored [reference](trace127/axis.npy) and [rows](trace127/rows.npy). Without blocks it checks file identities and the rational implication. With `--blocks` it reconstructs the Gram and all action bounds without SciPy or an SVD. For a new search, use `python3 trace_example.py --blocks "$work/blocks" --generate "$work/new127"`. Recheck those arrays with `--proposal "$work/new127"` and the same blocks. Different bytes define a separate proposal.

The [optional replay inventory](replay_files.json) lists the 70 stacks and seven earlier integer arrays by relative path. Obtain them by regeneration. It records shapes, dtypes, environment, file digests and C-order payload digests excluding headers. `binary_scale` is the exponent of the power of two used before rounding, zero for unscaled binary64. `replay_files.py` checks both digests. The separate 127-row example is included directly.

These integer checks start after differentiation and QR compression. If $\|\Delta J_i\|_{\rm op}\le\epsilon\|J_i x\|$ with $\epsilon<1$, a bound $\rho$ becomes $(\rho+\epsilon)/(1-\epsilon)$. A uniform $\epsilon\le7.51\cdot10^{-9}$ would preserve the $10^{-8}$ exclusion. No error bound of this strength has been established for the preceding computation.

For the positive result, a relative stack perturbation $h=\|\Delta A\|_{\rm op}/\|A\|_{\rm op}$ changes the certified lower ratio $\ell$ to at least $(\ell-h)/(1+h)$. The strict threshold remains certified for $h<(\ell-10^{-9})/(1+10^{-9})\simeq1.19724\cdot10^{-11}$. This uses a different norm from the pair bound. Cholesky compression requires a centered readout of full column rank. For a rank-deficient readout, check thin QR of the scaled centered readout against the input Gram before recomputing the blocks.

The floating-point mixture calculation is separate. Normalization improved 202 of 210 caps and tied eight. Across the recomputed spectra, 2,264 of 145,530 values changed relatively by more than $2.5\cdot10^{-7}$. The largest relative change among 5,804 denominators used was below $1.64\cdot10^{-10}$. The 630 vertex checks, 203 exclusions of the next rank and seven dimension stops describe those scalar inputs. They do not enclose SVD errors.

## Reconstruct the tables offline

Start at the repository root with Python assertions enabled. Verify the distributed archive first. Work on a disposable export of the same revision. The offline checks need Python and NumPy only. Start with the archived arrays, input manifests and the supplied `longdouble5.csv` file. Regenerate the other 21 CSV files in the export. The summary command regenerates `heads_summary.csv`, `interventions.csv` and `precision32.csv`. The panel check rebuilds `article_panels.csv`. The offset check rebuilds `offset_summary.csv`, `witness_summary.csv`, `panel_bounds.csv`, `replacements.csv` and `mixed_summary.csv`. The readout check rebuilds [per-head choices and gains](readout_heads.csv) and [model summaries](readout_summary.csv). The prefix check rebuilds the three prefix summaries, [scale bounds](prefix_scales.csv), [row choices](row_choices.csv) and [row comparisons](row_summary.csv). The length check rebuilds [paired medians](length_summary.csv), [model pools](length_models.csv) and [individual head results](length_heads.csv) for 64 and 58 test calls. The exact gain check writes the [scale diagnostic](length_scales.csv). The manifest covers 139 research files. Verify the distributed files before rebuilding, since last digits can depend on the numerical library.

```sh
set -e
(cd pilot && sha256sum --check SHA256SUMS)
run=$(mktemp -d)
git archive --format=tar -o "$run/pilot.tar" HEAD pilot
tar -xf "$run/pilot.tar" -C "$run"
cd "$run/pilot"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 summarize.py
python3 check_directions.py
python3 check_outputs.py
python3 check_panels.py
python3 check_offsets.py
python3 check_prefix.py
python3 check_readout.py
python3 check_transfer.py
python3 check_lengths.py
python3 check_gains.py
python3 check_ranks.py
python3 -m unittest test_precision
sha256sum --check SHA256SUMS
```

With Python 3.14.6 and NumPy 2.5.2, all 21 tables matched. With Python 3.12.3 and NumPy 2.3.5, only `heads_summary.csv` differed. Its SVD columns `rank_two_sigma1` and `rank_two_sigma2` differed in 47 and 49 cells across 61 rows, by at most four units in the last place ($4.45\cdot10^{-16}$ absolute). This describes two runs. Keep the strict digest check and record the versions and differences separately. Leave the distributed files and manifest unchanged.

| Validation choice | Median squared test fraction | Heads above 50% |
| --- | ---: | ---: |
| Leading singular direction | 87.20% | 70 |
| Plane projection | 87.21% | 70 |
| Rank-one alignment | 31.48% | 0 |
| One direction shared by the 14 heads | 75.07% | 52 |
| Best single centered row by alignment | 49.82% | 35 |
| Centered trace | 0.020% | 0 |

The best direction selected on test itself captures a median 88.41%. The plane projection comparison is exploratory. Only the input direction transfers from validation. The decoder supplies the output vector on test. The price of the projected tensor does not estimate decoder size or runtime.

[The transfer check](check_transfer.py) reproduces the three console statistics for each model before rounding. The leading-direction median averages the seventh and eighth of 14 sorted fractions before plane projection. In model 1 it is 0.81775563. The joint centered-logit RMS is the square root of the mean of the 64 squared RMS changes using the matched layouts in `results[2,0,:,-1]`. The mixed layouts in `change[:,-1]` have a separate label. For model 5 these values are 7.85103 and 7.85011 times $10^{-14}$. Both round to the same article entry.

### Exact ranks and nearby directions

The exact construction projects a symmetric validation matrix on both sides onto the span of two eigenvectors and removes the component along the projected all-ones matrix. The rank is two if the result is nonsingular on that plane. [The numerical implementation](directions.py) assembles a dense binary64 approximation and checks that the second singular value exceeds $10^{-4}$ and the third is below $10^{-10}$. Ranks and prices refer to the exact constructions. Retention and prediction gains use numerical approximations.

[The verifier](check_ranks.py) uses [the recorded directions](directions64.npy) in model and head order. It checks the SHA-256 digest of the little-endian, row-major binary64 payload separately from the file digest in [the manifest](SHA256SUMS). For an optional byte comparison with directions regenerated from the validation inputs, run the following command with the single-thread settings above. Reserve `--compare` for the original fitting environment (NumPy 2.5.2 with one BLAS thread). A different eigensolver can change the least significant bits. The portable test uses the stored dyadics. At two probes, unit input separation and nonzero output, the normalized exact rank-64 projection costs seven bits. A nearby exact rank-two representative costs two bits within signed distance $2\cdot10^{-15}$.

```sh
python3 check_ranks.py --compare
```

All 70 matrices and their exact projections onto the symmetric quotient have full rank 64. The verifier reduces dyadic rationals by rows modulo 1,000,003 and by columns modulo 65,521. The denominators are invertible modulo each prime. For each array, and for `w59` and `w64` in [the stored fits](certificate/fits.npz), the program constructs two centered integer matrices of rank two. One uses a corrected symmetric core on two columns of the symmetrized matrix. The other uses the rational projector onto two columns of the raw matrix. After normalization, each passes the [strict signed distance test](exact_fit.py) at $2\cdot10^{-15}$. For a fixed nonzero response map, (D.6) bounds the change in the quadratic energy fraction by $4.1\cdot10^{-15}$ when comparing the projected stored direction before renormalization with the nearby unit witness. The bound excludes upstream numerical error.

[Compression](response.py) symmetrizes the tangent, weights off-diagonal entries by $\sqrt{2}$ and uses a Householder reflection to isolate the all-ones matrix. Dropping coordinate zero gives the 2,079 coordinates of $\Pi W_{\rm fp}$. In [the length measurement](length_response.py), `N` is the squared norm of that compressed response. Forward differentiation of the preactivation and of the complete generator passes the dense $W_{\rm fp}$ as a tangent. These calculations can see a skew component outside the symmetric subspace. Agreement between the paths is a numerical check. Equation (D.6) bounds only the projected path.

With two probe rows, a nonzero output and unit input separation, an exact rank-two representative costs two bits. The normalized exact quotient projection of the stored matrix costs seven bits under the same conditions. These nearby representatives are separate from the integer candidates in the [frozen row certificate](#frozen-row-certificate), which also bounds gains against an entire cheaper class. The two [offset competitors](witnesses3.npz) each have two full-rank stored blocks. Joint normalization of nearby exact blocks of ranks two and one gives rank three and passes the same distance test. The exact coefficient then costs $\log_2 3$ bits for nonzero output at unit input separation.

### Overlap and one call per article

Each fresh call ends immediately before its own target. The derivative fit uses no next-token labels. For a zero-based target position $t$, the input spans $t-128$ through $t-1$. A second prefix in the same article includes the earlier target position exactly when the target gap is 1 through 128 tokens. At 128 the two prefixes themselves are disjoint.

| Split | Articles | Gaps in tokens for the repeated articles | Earlier target included |
| --- | ---: | --- | ---: |
| Validation | 59 | 7, 91, 28, 18, 1344 | 4 of 5 |
| Test | 58 | 49, 1006, 235, 1822, 212, 597 | 1 of 6 |

[Panel measurement](article_panels.py) checks that the sampled title sets are disjoint. Pretraining overlap is unknown. Keeping the earliest sampled call per article on validation repeats all 150 power steps and the plane projection. Reducing the test panel changes only the sums in the energy ratio. Each row uses 70 heads with fresh outputs.

| Fit calls | Test calls | Median | Minimum | Above half |
| ---: | ---: | ---: | ---: | ---: |
| 64 | 64 | 87.2093% | 55.0616% | 70 |
| 64 | 58 | 87.3751% | 51.1733% | 70 |
| 59 | 64 | 87.1958% | 54.9951% | 70 |
| 59 | 58 | 87.3432% | 51.1147% | 70 |

Reducing both panels raises the median by 0.134 percentage points. Taking differences within heads first gives a median of −0.056 points and a range from −6.824 to +2.378 points. Model 3, head 1 gives both minima. The primary analysis uses all 64 calls per split. The smaller panels reuse articles and cannot establish independence.

### How much transfers when the output is fixed?

The [explicit chain rule and forward directional check](output_fit.py) use the same validation input direction $W$ for both splits. For each prefix, $q_i=J_i W$ is a centered vocabulary vector in common coordinates. Per-call QR compression preserves its squared norm but generally changes inner products between calls. Define $E$ as the test mean of the squared Frobenius norm of $J_i$ and use the same vocabulary scaling throughout. For $E>0$, the three quantities in Section 9.3 are

| Output rule | Statistic | Median over 70 heads |
| --- | --- | ---: |
| Recompute $q_i$ on each test prefix | Mean squared norm of $q_i$ divided by $E$ | 87.21% |
| Use the validation mean $y$ | $(2 y^\mathsf{T}\bar q_{\rm test}-\lVert y\rVert^2)/E$ | −0.44% |
| Use the test mean at the same $W$ | $\lVert\bar q_{\rm test}\rVert^2/E$ | 2.13% |

A negative value means the fixed map incurs more squared error than predicting zero. This occurred on 50 heads for the validation fit. Fitting the test mean is a diagnostic. The median within-test loss was 84.43 percentage points and the median loss from shifting the mean was 2.59 points, each computed head by head. With the native softmax covariance in place of the centered-logit metric, the fresh-output median was 87.44% and 69 heads exceeded half. These comparisons do not measure next-token accuracy.

[Offline output checks](check_outputs.py) compare all 4,480 test numerator and denominator pairs with the archived call energies, verify the loss decomposition and check the forward-mode fractions and the two binary32 summaries. The derivative calculations share the upstream states and directions. See Appendix D.5 for the common basis.

### A full map or one output axis

[The panel program](article_panels.py) averages all columns of the differential in a single centered-readout basis per checkpoint. For a common map $A$, the reduction in squared loss against zero is $(\lVert\bar J_{\rm test}\rVert_F^2-\lVert A-\bar J_{\rm test}\rVert_F^2)/E$. With $A=\bar J_{\rm val}$ the median is −0.64% and 52 heads lose to zero. With $A=\bar J_{\rm test}$ the in-sample median is 2.35% and the maximum is 12.57%. Restricting only the output axis while retaining $W$ gives median gains of 1.91% and 15.22% for the leading uncentered validation and test axes. Both axis comparisons fit a scalar separately on every test response.

### Predicting the directional output on each prefix

Select the unit-Frobenius plane projection $W_h$ on the primary 64 validation calls for head $h$. [The measurement program](prefix_response.py) averages the native final operators $G_h(D_{ih})$ and, separately, their directional derivatives at the same validation Grams along $W_h$. On every test prefix, use all 14 mean operators to evaluate attention. Perturb the active operator externally along its mean derivative and propagate this change through the current suffix. This gives $\widehat q_i$ without fitting a scale. The code also computes the native response $q_i=\mathcal J_iW_h$ for evaluation. The predictor uses the prefix states, keys, values, last query, attention and suffix derivative. Its computational cost is unmeasured.

For a head let $E=\sum_i\lVert\mathcal J_i\rVert_F^2$. Its gain over predicting zero is $g=R-\sum_i\lVert q_i-\widehat q_i\rVert^2/E$, with $R=\sum_i\lVert q_i\rVert^2/E$. The [primary results](prefix_heads.csv) on 64 test calls give a median $R$ of 87.21%, median $g$ of 86.37% and median paired loss of 0.754 percentage points. All 70 heads have positive gain and 68 exceed half. Of 4,480 individual gains, 15 are negative. In [model 1](prefix_models.csv) the head median is 79.85%. Pooling errors and energies across heads gives 39.42%, down from 84.50% with native outputs. Heads 1 and 4 carry 86.15% of the energy and contribute 44.98 percentage points of the pooled loss. [Eight offset panels](prefix_panels.csv) give median gains between 86.07% and 86.89%. The first 64 of the 464 calls form the primary panel.

[Offline verification](check_prefix.py) checks the stored binary64 data against the native directional energies on all 32,480 pairs at relative tolerance $10^{-9}$ and zero absolute tolerance. The largest relative difference was below $2.29\cdot10^{-13}$. On primary calls a direct softmax derivative using the same suffix gave gains within $10^{-15}$ absolute. Using the native attention and suffix base with the same validation derivative changed gains by at most 0.0069 percentage points. These diagnostics share inputs and upstream code.

### How much of the loss is a scale error?

[Scale diagnostics](prefix_scales.csv) use the test responses. They bound what scaling the supplied predictions could achieve on these same calls. Write $N_i=\lVert q_i\rVert^2$, $P_i=\lVert y_i\rVert^2$ and $C_i=\langle q_i,y_i\rangle$ with the same vocabulary scaling. The gain numerator for $s y_i$ is $2sC_i-s^2P_i$. A common scale per head uses $\sum C_i/\sum P_i$. An independent signed scale uses $C_i/P_i$ on each call. The nonnegative optimum clips this at zero. Zero predictions supply zero gain and are omitted from the scale fit. Gain needs positive total derivative energy.

The first 64 test calls of model 1 give 84.5001% native retention and 39.4194% unscaled gain after pooling across heads. A test-fitted constant for each head raises gain to 39.6777%. Allowing a different signed scale on every call raises it to 80.0959%, or 66.6535% with nonnegative scales. All eight negative primary inner products across the five models occur in model 1. The gap to native retention consists of 0.2583 percentage points for constant scaling, 40.4182 for variation in the optimal signed scale and 4.4042 for the residual orthogonal to the prediction. Each fit precedes pooling. The original prefix predictor uses none of these fitted scales.

### One fresh row of the Gram

[The row experiment](row_response.py) tests two post hoc changes to the external tangent. Both keep all 14 mean operators and the primary validation direction. Write $G_i=f(A_i)$ and $U_i=\mathrm d A(D_i)[W]$. Average $A,U,G,T$ separately on the 64 validation calls. For selected row $j$, replace the active tangent by

$$
\bar T+\mathrm d f(\bar A)[P_j(U_i-\bar U)],
$$

where $P_j$ keeps only row $j$. Only this row of the test Gram and $W$ enters the correction through the rowwise generator. Recompute attention and propagate its explicit softmax derivative through the current suffix. The native calculation supplies the scoring reference. Its projected energy and the original prediction loss agree with the prefix archive to within $3.65\cdot10^{-13}$ times the corresponding total derivative energy per call on this run. The offline test uses a bound of $10^{-9}$.

For alignment use the single-row choice from [directions.py](directions.py). For variation maximize the sum of squared correction norms over validation calls. Both rules use the first maximizer in row order. For $f(A)=a\phi(BA+b)+b_a$ and $Z=B\bar A+b$, define

$$
H_{jik}=\sum_l a_{il}\phi'_{lk}(Z_{lk})B_{lj}.
$$

Changing row $j$ by $v$ contributes $H_{jik}v_k$ to entry $(i,k)$. Thus the score for row $j$ is $\sum_k(\sum_i H_{jik}^2)\sum_{u\in\mathrm{val}}(U_{u,jk}-\bar U_{jk})^2$. The analytic derivative uses $\phi(z)=(z^2\sigma(z)+10^{-9})^p$ entrywise. We also check the contraction with a directional derivative from automatic differentiation at the validation mean.

| Calls | Rule | Median gain | Improved heads | Median paired change in points | Model 1 pooled gain |
| ---: | --- | ---: | ---: | ---: | ---: |
| 64 | Baseline | 86.3700% | | | 39.4194% |
| 64 | Alignment | 86.3698% | 38/70 | +0.00009 | 39.4441% |
| 64 | Variation | 86.4378% | 60/70 | +0.09872 | 39.3742% |
| 464 | Baseline | 86.5701% | | | 47.3187% |
| 464 | Alignment | 86.6445% | 38/70 | +0.00002 | 47.3332% |
| 464 | Variation | 86.7752% | 67/70 | +0.09107 | 47.3888% |

[Comparisons](row_summary.csv) take the median of within-head differences from the baseline at the same call count. The 464 calls include the first 64. The two rules were devised after seeing the baseline results, then [row indices](row_choices.csv) were selected on validation alone. They reuse articles, model states and suffix code. We made no measurement of the additional computational cost.

### One entry of the readout derivative

[The measurement](readout_response.py) decomposes the external tangent as $T_i=a(F_i\odot J_i)$ using the entrywise derivative of the powered readout and the preactivation tangent. All 14 base operators stay at their 64-call validation means. The slope and derivative factors are averaged separately. For each head choose the first row-major entry maximizing the validation sum of squared operator correction norms. Add that entry's contribution from $(F_i-\bar F)\odot\bar J$ to the mean tangent after left multiplication by $a$. Its preactivation still uses a combination of generator rows. The correction is a derivative diagnostic. No latency was measured.

In model 1, pooled gain goes from 39.4194% to 83.9075% over 64 test calls, or 47.3187% to 83.4743% over the overlapping 464. Heads 1 and 4 select entries (40,4) and (57,4) counting from one. Their primary gains rise from 31.63% and 32.83% to 80.49% and 84.70%. The median across 70 heads goes from 86.3700% to 86.3738%. The design followed observation of the pooled loss. No fresh checkpoints or articles entered the comparison.

The first axis of each archived loss array follows `RULES` in [the offline comparison](check_readout.py). Its six readout rules use the mean tangent, product of means, fresh preactivation tangent, fresh entrywise derivative, selected correction and native tangent. The native tangent at mean operators can differ from native retention. Three linear controls select a scalar from the Gram, learned rows or directional derivative of those rows. The slope for predicting the tangent is the matrix of centered cross products divided by the scalar sum of squares. Constant inputs use zero slope. The first maximizer of the validation loss reduction in row-major order wins. The other axes index 14 heads and 464 calls. Scores, predicted energies and losses use binary64. The code compares the factored tangent against a forward derivative at relative tolerance $10^{-9}$ and absolute tolerance $10^{-11}$. Dividing by each pair's positive total derivative energy, the largest projected-energy and baseline-loss discrepancies relative to the prefix archive are below $3.65\cdot10^{-13}$ and $4.90\cdot10^{-14}$ respectively. Both tests require a discrepancy below $10^{-9}$. The offline check also verifies the two model 1 coordinates and compares three pooled gains on both panels with the published values to within $10^{-6}$ absolute, in units of one.

### Reading transfer gains across lengths

For a validation direction $W$, write $y_i=J_iW$ on test prefixes and $E_h=\sum_i\|J_i\|_F^2$. Retention is $R_h=\sum_i\|y_i\|^2/E_h$. A prediction $q_i$ gains $G_h=R_h-\sum_i\|q_i-y_i\|^2/E_h$. Reusing the validation mean operator and tangent still recomputes the current attention and suffix derivative. At 128 tokens a fixed validation mean output gives median gain −0.44%. Freezing the full map at its validation mean gives −0.64%, with 52 negative heads.

| Fit at 128 tokens, 64 test calls | 128 tokens | 512 tokens | 1,024 tokens |
| --- | ---: | ---: | ---: |
| Median total energy $E_h$ | 2.28 × 10⁻¹⁹ | 4.71 × 10⁻²⁰ | 2.34 × 10⁻²⁰ |
| Median native retention | 87.21% | 88.69% | 89.73% |
| Median mean-tangent gain | 86.37% | −72.05% | −580.38% |
| Heads with negative gain | 0 | 69 | 70 |
| Median after retrospective scaling by $\sqrt{128/L}$ | 86.37% | 84.65% | 77.05% |
| Negative after scaling | 0 | 0 | 3 |

The [head data](length_heads.csv) and [scale summaries](length_scales.csv) reuse the targets and restart rotary positions at zero. The 64 calls per split come from 59 validation and 58 test articles. Calls and heads are dependent. At 128 tokens $E_h$ ranges from $1.30\times10^{-26}$ to $2.69\times10^{-7}$. Pooling all 70 heads across the five models by $\sum_h E_hG_h/\sum_h E_h$ gives 39.42% for the mean tangent and 83.91% for the post hoc one-entry update. Both head medians round to 86.37%. Model 1 supplies 0.999999999419 of the pooled energy, explaining why its figures agree to two decimals with the five-model pool.

### Where the pooled gain comes from

Use the first 64 test keys from [the prefix arrays](check_prefix.py), aligned to the same keys in [the readout arrays](check_readout.py). Rules 0 and 4 use the mean tangent and the one-entry update. Both recompute attention and differentiate the current suffix. The update was designed after examining the test loss. The fitted direction and correction index use validation data.

For a head $h$, its contribution in percentage points is $100 E_h(G_h^{\rm entry}-G_h^{\rm mean})/\sum_j E_j$. Keep the full denominator when adding contributions.

| Heads | Contribution in percentage points |
| --- | ---: |
| Model 1, head 4 | +41.13930 |
| Model 1, head 1 | +3.34926 |
| Other 68 heads together | −0.00039 |
| All heads | +44.48817 |

Removing those two heads leaves 13.85% of the energy. Renormalizing on that subset gives a change of −0.00280 points. The difference of the two head medians is +0.00379 points. The median of paired changes is effectively zero. On the stored numbers 35 changes are positive and 35 negative, many near rounding precision.

Grouping by test article, 53 of 58 contribute a positive change. Omitting one article at a time and recomputing the denominator leaves an improvement of 37.41 to 46.81 points. Among the 464 test keys, drop every window that overlaps any primary input in the same article (target indices differ by less than 128). The remaining 343 calls give pooled gains of 46.68% and 83.15%. They still reuse all 58 articles and can overlap each other. These sensitivity checks describe local derivatives.

At offset eight, model 3 head 5, the transferred direction retains 46.92%. A cheaper competitor fitted **on test** gives 47.51%. Refitting on the earliest validation call per article gives 48.67%. These are descriptive checks on the frozen splits. Transfer to disjoint articles, runtime and generation quality require further experiments.

### Individual calls after scaling

The [length arrays](length_response.py) hold the original targets fixed and restart rotary positions at zero. Both history and endpoint position change. For a native output $y$ and prediction $q$, set $C=\langle y,q\rangle$ and $P=\|q\|^2$. Scaling by $t>0$ gives numerator $2tC-t^2P$. For the retrospective $t=\sqrt{128/L}$ and $P>0$, a loss occurs exactly when $C<0$ or $4LC^2<128P^2$. For a head, sum $C$ and $P$ over calls before testing. A tie counts as neither a gain nor a loss.

| Test tokens | Rule fitted at 128 | Raw median | Scaled median | Negative heads / 70 after scaling | Negative pairs / 4,480 after scaling |
| ---: | --- | ---: | ---: | ---: | ---: |
| 128 | Mean | 86.37% | 86.37% | 0 | 15 |
| 128 | One entry | 86.37% | 86.37% | 0 | 0 |
| 512 | Mean | −72.05% | 84.65% | 0 | 49 |
| 512 | One entry | −71.81% | 85.47% | 0 | 40 |
| 1,024 | Mean | −580.38% | 77.05% | 3 | 235 |
| 1,024 | One entry | −587.97% | 77.05% | 3 | 233 |

Model 4 head 10 loses on 25 of 64 calls at 512 tokens under each scaled rule. At 1,024 it loses on all 64, with gain −126.08%.

With calibration matched to each of the five test lengths, the one-entry rule loses on one of 22,400 pairs. At 256 tokens model 1 head 1 gains 77.67% overall but loses 15.84% on call 60 (one-based). That call has $C<0$ at every calibration length. By linearity every nontrivial nonnegative combination of these five predictions also loses on that call. A new transfer experiment would need a rule fixed on validation and disjoint test articles. These measurements establish neither generation quality nor inference speed.

### Calibration length and test length

[The binary64 measurement](length_response.py) keeps all 64 validation and 64 test target positions and the directions chosen at 128 tokens. It restarts rotary positions at zero on each call using the last 67, 128, 256, 512 or 1,024 tokens before each target and recomputes all layers. It reestimates the four validation means and the maximizing entry at each calibration length. The mean and post hoc one-entry rules use fresh attention and suffix derivatives with the mean operators of the chosen calibration. Neither rule uses target labels.

[The offline check](check_lengths.py) reconstructs every pairing. Sum energies within each head, then take a median over 70 heads. The native retention is $\sum N/\sum E$. The reduction in squared error against zero is $\sum (2C-P)/\sum E$. A second calculation uses $\sum(N-D)/\sum E$ and the separately recorded projected energy. Negative gains indicate larger errors than zero prediction. The table uses 128-token calibration without rescaling the tangent.

| Test tokens | Median retention | Mean tangent gain | One-entry gain (post hoc) | Negative heads, mean / entry |
| ---: | ---: | ---: | ---: | ---: |
| 67 | 85.33% | 75.76% | 75.76% | 0 / 0 |
| 128 | 87.21% | 86.37% | 86.37% | 0 / 0 |
| 256 | 87.81% | 62.91% | 62.91% | 0 / 0 |
| 512 | 88.69% | −72.05% | −71.81% | 69 / 70 |
| 1,024 | 89.73% | −580.38% | −587.97% | 70 / 70 |

Extending a prefix from 128 to 512 tokens changes both the history and the last input position, from 127 to 511. Without rescaling the 128-token tangent, the mean rule lost to zero on 69 of 70 heads and the post hoc one-entry update on all 70. Model 1, head 4 had gains of +6.68% and −66.38%, respectively. Recalibrating at 512 on validation raised median gains to 88.07% and 88.25% with all original input directions fixed.

[The exact gain check](check_gains.py) sums the stored binary64 statistics as dyadic rationals. Both expressions for gain have the same sign in all 3,500 combinations of calibration length, test length, rule and head. Their absolute difference is below $7\cdot10^{-15}$ in units of one. With $c=\sum C$ and $p=\sum P>0$ an unscaled prediction loses to zero exactly when $s_* = c/p < 1/2$. Zero predicted energy gives zero gain. The fitted multiplier uses test responses and serves only as a diagnostic.

For the one-entry update calibrated at 128 and evaluated at 512 the [scale summary](length_scales.csv) gives a range of 0.25826 to 0.49064 for $s_*$ and a median of 0.42516. Stacking the outputs $q$ and predictions $y$ within head gives median cosine 0.99760. The median fraction of squared directional error removed by the fitted multiplier was 99.725%, using $(p-c)^2/(p\|q-y\|^2)$ per head. For positive $s$ the scaled gain is positive exactly when $s/2<c/p$.

A fixed factor $\sqrt{128/512}=1/2$ uses only the two lengths. By linearity this halves the prediction without changing its direction. This post hoc control on the same calls gave positive gains on **70 of 70 heads for both rules**. The medians were **84.65%** for the mean tangent and **85.47%** for the one-entry update. At 512 tokens the verifier evaluates the numerator $c-p/4$ exactly and compares it with half the recorded loss improvement plus $p/4$. The columns `mean_sqrt_gain` and `mean_sqrt_negative` report the mean rule's median and negative count. The columns `sqrt_gain` and `sqrt_negative` report the one-entry rule. Each uses 128-token calibration and multiplier $\sqrt{128/L}$ at test length $L$.

The [gain check](check_gains.py) tests all five multipliers using rational arithmetic on the stored sums. When $c,p>0$ the sign is that of $4Lc^2-128p^2$. When $p=0$ the prediction is zero. For positive $p$ and nonpositive $c$ the gain is negative. The test compares $2c$ with the alternative input $\sum(N-D)+p$ by computing each sign separately. All 700 signs agree with no ties. The check exercises the two exact break-even thresholds and both sides at a separation too small for binary64. The reported gain magnitudes use numerical square roots except for the exact half-scale calculation.

| Test tokens | Mean tangent median gain | Negative heads | Post hoc one-entry median gain | Negative heads |
| ---: | ---: | ---: | ---: | ---: |
| 67 | 83.58% | 0/70 | 83.58% | 0/70 |
| 128 | 86.37% | 0/70 | 86.37% | 0/70 |
| 256 | 86.05% | 0/70 | 86.05% | 0/70 |
| 512 | 84.65% | 0/70 | 85.47% | 0/70 |
| 1,024 | 77.05% | 3/70 | 77.05% | 3/70 |

Negative counts exclude ties. At 1,024 tokens the three losses in both columns occur on model 2 heads 5 and 9 and model 4 head 10, using one-based indices. The last has the lowest gain, −126.08% for each rule. The 70 heads share checkpoints and test articles. These counts describe the observed panel.

Among the five unscaled one-entry calibrations, matching the calibration length to the test length gave the highest gain for all 350 pairs of head and test length, with a minimum margin of 3.05 percentage points. The mean rule had one exception in model 1, head 4 at 256 tokens. The 58-call summaries keep one test call per article without refitting. The 64-call and 58-call panels overlap.

At 512 tokens multiplying the 128-token entry prediction by 128/512 gave 72.48% median gain. Recalibration at 512 gave 88.25%. In `scaled_entry` the multiplier is the calibration length divided by the test length. The remaining scale diagnostics use test responses. Per head, `test_scale` is $\sum C/\sum P$ and `test_optimum` is $(\sum C)^2/(\sum E\sum P)$. The summary reports medians including `test_gap`, the median paired gap from native retention.

The checker compares positions, entry choices and shared 128-token arrays. In per-call energy units it checks the loss identity to $10^{-9}$. The measurement also checks the native directional norm and compares both losses at frozen 128-token and matching calibration to $10^{-8}$ using a direct generator derivative and explicit attention differential. The arrays can be checked offline without checkpoint inputs. To regenerate them, run the measurement after the direction, prefix and readout programs in the optional workflow below.

### One Gaussian perturbation

For one perturbation with $\nu$ independent standard Gaussian rows, the projected Gram increment has mean $\nu C$, with $C=I-\mathbf 1\mathbf 1^\mathsf{T}/64$. Section 4.4 gives the exact second moment. We use the recorded directional energies, inner products with $\mathcal J_i C$, and $\operatorname{tr}W_h$ to evaluate the gain over zero without sampling random probes. The native mixed output $q_i$ gives medians of 86.91%, 86.46%, 84.23% and 83.12% for 2, 8, 32 and 63 rows. The output optimizing the diagonal gain at fixed $W_h$ is a test-dependent comparison. For two rows the mixed coefficient $I_2\otimes W_h$ has rank four. Centering the projected increment by its mean recovers the mixed fraction.

### One price for the whole tensor

For two perturbation rows, a rank-two input direction with nonzero output costs two bits on the unit equilateral triangle. Lemma 6.3 bounds each input support of a cheaper tensor by three. Section 4.4 bounds its possible gain using the right Gram in symmetric Frobenius coordinates. On the primary panel the first bound separates 69 heads. For model 3, head 1 the eighth-power bound is 53.2337% against 55.0616% retained. The minimum paired margin across all heads is 1.3832 percentage points in model 1, head 12. The median margin is 12.32 points.

After reducing both panels the first two bounds leave model 3, head 1 undecided. The eigenmatrix calculation in Appendix D.5 gives 51.0650% against 51.1147% retained. The 0.0497-point margin is a post hoc binary64 estimate with no interval guarantee. These bounds cover one entire tensor with price strictly below two bits. They leave equal prices, separately priced sums and runtime open.

### Frozen row certificate

For model 3, head 1, [the verifier](certify_rows.py) compares a nearby exact direction from each fit with all tensors strictly below two bits. The unit equilateral price is charged once for the whole tensor. Input data are the unpacked symmetric binary64 rows from orthogonal compression. The target is their exact rowwise projection and global normalization. Earlier decoder states, differentiation, compression and the exact rank of the floating fits lie outside this certificate.

| Validation/test calls | Two-bit gain above | Cheaper gain below | Gap above in points |
| --- | ---: | ---: | ---: |
| 59/58 | 51.08139% | 50.55224% | 0.529 |
| 64/64 | 55.02828% | 51.19755% | 3.830 |

For offline verification run the following in this directory with assertions enabled. It needs NumPy, a C compiler and enough memory for several 4,096-square integer matrices. The OpenMP flags enable parallelism and may be omitted for a serial build.

```sh
cc -O3 -march=native -fopenmp -shared -fPIC row_gram.c -o row_gram.so
OMP_NUM_THREADS=8 python3 check_row_kernel.py
OMP_NUM_THREADS=8 python3 certify_rows.py
```

The [small controls](check_row_kernel.py) compare the Gram kernel with arbitrary-precision products, exercise 135 exact inertia examples and two analytic support bounds, and check ten invalid inputs. They test a threshold tie, sign reversal and a doubled fit.

The [data directory](certificate/) stores two halves of the upper triangles in call order, 64 rows per call. The first 58 calls give the reduced panel. The verifier checks SHA-256 digests on little-endian row-major bytes without headers, first for the full binary64 array and then for each signed 32-bit array rounded after multiplication by $2^{60}$. The files with prefix "witness" contain the integer columns, signed eigenvalue proposals, symmetric form witness and singular caps. Each "factor" file stores one lower triangle proposed by rounding a Cholesky factor. The verifier rechecks residual row sums, inertia by integer elimination, all 32 interleavings by rational subdivision, the rank and centering identities and both gain inequalities. The subtraction and addition of $1/3000$ cover the normalization error for the two gains separately. The verifier uses the exact binary64 ratios of the stored fits. For $W=X/b$ with integer $X$ and positive dyadic denominator $b$, and the nonzero integer candidate $L$, test distance to $L/\|L\|_F$ up to sign. The strict threshold $u/v=31/10^{10}$ reduces to $(2b\langle X,L\rangle v^2)^2>\|L\|_F^2 [v^2\|X\|_F^2+(v^2-u^2)b^2]^2$. The bracket is positive. Both fits pass using arbitrary-precision integers. The controls enclose the distances times $10^9$ in $[3.0397792106,3.0397792107)$ for `w59` and $[2.9596806401,2.9596806402)$ for `w64`. The [C kernel](row_gram.c) uses at most 4,096 terms with factors of magnitude below $2^{25}$, so all signed 64-bit partial sums are safe. The verifier checks these limits before each call.

To regenerate the proposals, use a working copy with the [pinned inputs](#optional-rerun-from-checkpoints), `transfer3.npz` from [transfer.py](transfer.py), the pilot scripts and their dependencies, including PyTorch and SciPy. Compile `row_gram.so` as above in that directory. Keep assertions enabled. Write new witnesses to a fresh output directory.

```sh
out=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 extract_rows.py "$out" --device cuda:0
OMP_NUM_THREADS=8 python3 certify_rows.py --folder "$out" --propose
```

Apply the single-thread settings before starting Python for extraction, even if a preceding run used three BLAS threads. The final command overrides the OpenMP setting only for that invocation so the integer kernel can use eight threads. A change in reduction order can change the raw digest even when every rounded integer agrees. Check the full unpacked digest before using the two rounded digests.

[Extraction](extract_rows.py) uses the primary fit from the direction archive, refits on 59 validation calls and exports the test rows. The exact comparison targets the released input digest. Different hardware or libraries can still change the low bits. A different input array requires a separate certificate.

### Eight test offsets per article

[Offset measurements](offset_panels.py) use the same sorted draws as `response.contexts`. Panel $j$ takes the $j$th sampled target $t$ of each of the 58 test articles, with the 128 preceding tokens as the input. The first 64 calls in panel order reproduce the primary test panel. All 464 token sequences are distinct. The eighth targets occur at least 131 tokens after their articles' last primary targets. This avoids overlap with the primary windows while reusing the articles.

Each head keeps its original 64-call validation direction. Sum the projected and total centered-logit derivative energies separately across articles before dividing. The [eight head medians](offset_summary.csv) range from 86.92% to 87.71%. On panels 5 and 8 the minimum drops below half. Pooling the 464 calls separately within each head gives a median of 87.69% and a minimum of 59.98%. In model 3, head 5, the largest energy on panel 8 accounts for 34.12% of the total and retains 30.60% of its own. Removing that call gives 55.38% and weighting call fractions equally gives 66.19%.

For a test-fitted comparison, let $V$ reshape the leading unit right direction of the stacked test differential $J$. Order its eigenvalues by absolute size and put $B_i=\theta_i u_i u_i^{\mathsf T}$ and $s^2=2\theta_1^2+\theta_2^2$. The coefficient matrix $\operatorname{diag}(B_1+B_2,B_1)/s$ has rank three and unit Frobenius norm. With a single fitted output it costs $\log_2 3$ bits at unit input separation. Projecting $2B_1+B_2$ off the constant matrix and applying $J/s$ gives the output $y$. The gain is $\lVert y\rVert^2/(2\lVert J\rVert_F^2)$. The leading component alone gives a lower bound of $s^2\sigma_1(J)^2/(2\lVert J\rVert_F^2)$.

| Model 3 | Validation fit on 64 calls | Rank three fitted on test | Validation refit on 59 calls |
| --- | ---: | ---: | ---: |
| Panel 5, head 13 | 47.25366% | 42.68070% | 47.55783% |
| Panel 8, head 5 | 46.92418% | 47.51385% | 48.66966% |

The competitor on panel 8 reverses the ordering for the primary fit. The 59-call refit exceeds this particular competitor. The test-fitted tensor uses the test response for both its input and its output. It supplies an example within the cheaper class. Its optimality is unknown.

[The offline check](check_offsets.py) compares the shared 64 calls with `callsN.npz` at relative tolerance $10^{-9}$, reconstructs the blocks from $V$, checks their ranks and verifies the gain and its leading-component lower bound. It compares per-call half squared output norms with forward derivatives in vocabulary coordinates at relative tolerance $10^{-7}$. Both comparisons use zero absolute tolerance. The two aggregate gains agree to within $10^{-14}$ absolute for each competitor. The binary64 paths share upstream states and directions. Regenerating the eigenpairs, the forward derivatives and the unique token sequences requires the checkpoint rerun. These measurements have no interval certification.

### Sensitivity to one target and to the choice of panel

For model 3, keep the coefficient fitted on each original test panel, including both blocks and their normalization. Keep the validation directions from 64 and 59 calls fixed as well. Change a single article's target, evaluating a fresh output on the 128 tokens strictly preceding each target. The changes use test responses and were chosen after inspection. These two examples say nothing about how frequently reversals occur.

| Head, original order | Article, target change (new order) | Fit on 64 | Refit on 59 | Original test coefficient |
| --- | --- | ---: | ---: | ---: |
| 5, order 8 | 5, 3325 to 3080 (4) | 43.86449% | 45.79176% | 48.29374% |
| 13, order 5 | 12, 1258 to 1154 (2) | 40.98840% | 41.26704% | 41.70555% |

[Replacement calculations](replacements.csv) give the signed lead of the 59-call refit over the test coefficient in fractions of total energy. For head 5 the lead moves from +1.15581 percentage points to −2.50197. Subtract the old call's contribution, add the new contribution and divide by the ratio of total energies. Article 49 stays in the panel. Its removal is a separate calculation.

There are $8^{58}$ common panels if each article can use any of its sampled offsets. For one head let $n_{aj}$ and $e_{aj}>0$ be the projected and total energies for article $a$ and order $j$. A ratio $x$ is a lower bound on every panel precisely when

$$\sum_a\min_j(n_{aj}-xe_{aj})\ge0.$$

[The finite calculation](panel_sensitivity.py) converts each stored binary64 number to an integer in units of $2^{-1074}$. Start at a panel ratio. Minimize each summand by article, picking the first exact minimizer. A negative sum gives a panel with strictly smaller ratio. There are finitely many choices, and zero certifies the minimum. Negate the numerators for the maximum. The arithmetic is exact for the stored values. Derivative measurements have no interval guarantee.

With the 64-call directions fixed, [the headwise bounds](panel_bounds.csv) put 10, 14, 5, 14 and 14 heads respectively above half on every choice. The median on any common panel lies between 75.34% and 93.16%, rounded. These bounds are medians of separate extrema and need not be attained on a single panel.

### Choosing both inputs on validation

Apply the rank-three truncation to the leading **validation** matrix. With the two largest eigenvalues in absolute value denoted by $a,b$ and their corresponding terms by $B_1,B_2$, the blocks are $(B_1+B_2,B_1)/\sqrt{2a^2+b^2}$. Project their sum divided by $\sqrt2$ into the symmetric quotient to measure energy relative to one copy. The priced coefficient uses the full two blocks. Both inputs have new outputs at each prefix.

On the primary 64 calls the validation-selected rank-three competitor has median 68.53% against 87.21% for the two-bit input. Subtract the two stored numerators in integers before applying the same minimum test. For 69 heads the difference is positive on every common panel against this particular competitor. The least of these positive margins is 1.793 percentage points, rounded.

For model 1, head 3, select the test panel minimizing the gap with the original validation fit. Keep that panel and repeat all 150 power steps and both projections on the 59 earliest validation calls. The [matched comparison](mixed_summary.csv) gives 66.9987% versus 70.4579% for the primary fit and 64.2728% versus 68.2873% after refitting. The panel itself was chosen using test outcomes.

For the replacement and mixed panels we compare each compressed derivative with a vocabulary-space forward derivative at relative tolerance $10^{-7}$ and zero absolute tolerance on squared energies. Aggregate fractions agree within $10^{-14}$ absolute. Both routes share the weights, prefixes and fitted directions.

### Primary panel by model

The following medians give each of the 14 heads per model one vote. The last column counts individual head and call pairs out of 896. The concentration statistic $K$ is defined below.

| Model | Energy-weighted | Equal calls | Median $K$ | Pairs below half |
| --- | ---: | ---: | ---: | ---: |
| 1 | 81.87% | 77.91% | 18.78 | 65 |
| 2 | 88.88% | 89.35% | 20.50 | 0 |
| 3 | 77.26% | 72.69% | 18.04 | 107 |
| 4 | 88.15% | 88.60% | 17.09 | 0 |
| 5 | 88.48% | 88.42% | 19.40 | 0 |

## What the files contain

All archives load with `numpy.load(path, allow_pickle=False)`. Model suffixes 1 through 5 match the checkpoint names. CSV model and head identifiers start at one. The joint substitution is labeled `all`. The archived row and article indices start at zero.

| File family | Quantities |
| --- | --- |
| `readout*.npz` | Validation and test positions, native projected energies, nine per-call losses, validation scores, zero-based flattened choices, exponents and selected preactivations. |
| `readout_heads.csv`, `readout_summary.csv` | One-based readout coordinates, observed sign counts, energies and gains by head, with separate pooled and median summaries in units of one. |
| `certificate/*.npz` | Compressed binary64 row arrays, validation fits, exact integer candidates, caps and lower triangular factors for model 3, head 1. |
| `validation*.npz`, `test*.npz` | `s` holds 14 rows of 2,079 singular values in descending order. `relative` measures generator row spread and `null` measures the residual in the constant Gram direction. `mixed` compares the analytic path with nested differentiation for the first head and prefix. |
| `transfer*.npz` | `r` is the leading validation direction per head. `a/b` and `c/d` are validation and test fractions, with separate numerator and denominator arrays. `change` and `tv` are 64 by 15 centered vocabulary logit RMS changes and next-token total variations for the mixed layout. Columns 1 through 14 replace individual operators. Column 15 replaces all final-layer operators together. |
| `directions64.npy` | Dense binary64 validation fits, shape `(5, 14, 64, 64)`, ordered by model and final-layer head. |
| `length_scales.csv` | Paired gains, scale ranges, cosines and fractions of directional error removed for 64 test calls and 70 heads. Gains and shares are in units of one. |
| `ranktwo*.npz` | `energies` gives squared directional responses for the leading, rank-two, single-row and trace choices, in that order. Divide by `d` from the matching transfer archive. `indices` identifies the validation-selected row for the single-row control. |
| `calls*.npz` | `article` holds 64 test article group indices. `energy`, `projected`, `rank_one` and `shared` are 14 by 64 total energies and directional energies. `axis` holds a 14 by 2,079 matrix of unit test directions. `rayleigh` and `residual` use the test Gram divided by its trace. |
| `replay*.npz` | `mixed_native`, `matched` and `matched_native` each have shape (2, 64, 15). The first axis selects centered logit RMS then TV. The last two axes follow `transfer*.npz`. |
| `extended*.npz` | `change` and `tv` use the same call and intervention indices, with conversion to binary64 for storage after extended arithmetic. `spacing` gives the arithmetic spacing at one. |
| `output*.npz` | `energy`, `projected`, `fisher_energy`, `fisher_projected` and `forward_projected` are 14 by 64 test arrays. `val_sq`, `test_sq` and `cross` give squared norms and cross products of the two output means per head. `within` and `shift` are the two unnormalized loss terms. `forward` gives the three fractions above in table order by head. |
| `binary32_*.npz` | `final` and `full` each hold three rows of 64 test values for the joint substitution. The rows give centered logit mean square, total variation and the number of operator entries that differ after casting. |
| `panels*.npz` | `validation` and `test` are pairs of zero-based corpus article ID and target position in call order. `refitted` gives 14 by 64 squared test responses after the 59-call fit. `test_mean_sq` and `shift_sq` are squared norms of the test mean map and its difference from the validation mean. `axes` gives mean projected energy on test for the validation and test axes, in order. |
| `panels*.npz`, field `cuts` | Shape (2, 14, 8) for 64 then 58 test calls. Columns give the first bound, power bound, leading eigenvalue, largest remaining absolute eigenvalue, top three eigenvalues of the unit eigenmatrix and its smallest eigenvalue. The last seven entries are NaN where the first bound already separates both fits. |
| `offsetsN.npz` | Model number, fit count (64), `positions` (8 × 58 × 2, zero-based article and target), `energy` and `projected` (8 orders × 14 heads × 58 articles). All arrays use the primary validation fit. |
| `prefixN.npz` | Model and validation and test positions, `trace` of each fitted matrix, and 14 × 464 arrays. `energy` and `projected` are total and native directional energies. `loss` is squared prediction error, `inner` the native and predicted inner product and `predicted` the squared prediction norm. On the primary 14 × 64 pairs, `manual_loss` and `native_loss` test the explicit derivative and native base. `cross` and `centered` give the inner product with the centered trace response and its squared norm before unit normalization. All inner products use vocabulary means. |
| `prefix_heads.csv`, `prefix_models.csv`, `prefix_panels.csv` | Head gains including the diagonal comparisons, model medians and pooled gains, and panel counts and fractions. Gains use units of one. |
| `crossN_L.npz` | Model N, test length L. `validation` and `test` have shape (64, 2), with zero-based article and target. `lengths` orders the five calibration lengths. `selected` has shape (5, 14), with zero-based row-major entry indices. |
| `crossN_L.npz` responses | `E`, `N` and `control` are 14 × 64 total energy, projected energy and squared loss using native tangents at 128-token mean operators. `C`, `P` and `D` are native-prediction inner product, predicted energy and squared loss, ordered by calibration length, rule (mean then entry), head and call, shape (5, 2, 14, 64). Inner products use vocabulary means. |
| `length_summary.csv`, `length_models.csv`, `length_heads.csv` | 50 rows of medians and checks, 250 energy-weighted model pools and 3,500 head rows. Gains and retention are fractions, counts are heads, and identifiers and matrix coordinates in the CSV are one-based. `fit_tokens` is the calibration length. |
| `rowsN.npz` | Validation and test positions, `indices` (14 × 2, zero-based alignment and variation), `scores` (14 × 64 validation variation scores) and 14 × 464 arrays for the native squared norm, baseline, alignment and variation losses in vocabulary mean-square units. |
| `prefix_scales.csv` | Per head and pooled within model. Gain columns use units of one. `negative` counts negative inner products. The last three columns partition the loss to native retention. |
| `row_choices.csv`, `row_summary.csv` | One-based row indices with their validation variation scores. Median gain, count improved, median within-head gain difference and model 1 pooled gain use the two overlapping panels. The CSV gives fractions, with differences multiplied by 100 for percentage points in the table. |
| `witnesses3.npz` | Model 3, refit count (59), validation positions, one-based `order` and `head`, test `axis`, leading fraction, normalized Gram residual norm, two scaled diagonal `blocks`, compressed `output`, `forward` half squared norms and `refitted` projected energies. The two entries follow panels 5 and 8. |
| `offset_summary.csv`, `witness_summary.csv` | Fractions in units of one. The first file gives head medians, minima, one-based minimizers and counts above half. The second records the two comparisons, signed eigenvalues up to a common sign, lower bound, absolute gain discrepancy and influence of the highest-energy call. |
| `matchedN.npz` | Original ordered positions and forward projected energies for validation-selected rank-three coefficients, indexed by order, head and article. |
| `swaps3.npz` | Two replacements with their original blocks, 59 validation positions, one-based order vectors, total energies and compressed and forward numerators for the 64-call, 59-call and test-selected inputs. |
| `mixed1.npz` | Selected orders for head 3, refit positions, 59-call leading matrix and direction, total energies and both numerator calculations. Rows pair the two-bit and rank-three inputs on 64 calls, then on 59. |
| `panel_bounds.csv`, `replacements.csv`, `mixed_summary.csv` | Fractions and signed differences in units of one. The replacement contributions use the original panel energy. |
| `article_panels.csv` | [Offline checks](check_panels.py) compute `R_fit_test` by validation and test call counts, full-map and axis gains, the upper check from the fixed-vector gain plus $1-R$, and the three price bounds by test count. Blank cells indicate skipped bounds. Margins subtract the smallest evaluated bound from the primary or reduced fraction on that head. All gains, bounds and margins are fractions. |
| `precision32.csv` | One row per model and path, with the square root of aggregate mean square, mean TV, count of zero centered-logit changes and average number of differing entries. |
| `interventions.csv` | One row per substitution with mixed and matched estimates, both native controls, extended estimates, separate RMS and mean TV flags, and maximum matched TV. No replay is subtracted. |
| `longdouble5.csv` | An extended precision recomputation of the simultaneous model 5 substitution, starting from the same binary64 projected inputs to the last attention calculation. |
| `heads_summary.csv` | Test singular scale, threshold counts, stable rank, validation and test fractions, single-head changes, controls, leading singular values of the binary64 plane projection, test optimum, call and article diagnostics, competitor bounds, margins and precision fields. `rms_single_head` and `mean_tv_single_head` use the mixed layout. Fractions and margins use units of one. The output columns include the two gains against zero, the two loss fractions, the local KL fraction and cross-check errors. The selected row is one-based in the CSV. |

For each split, concatenate rows within articles and tokenize without added symbols. Use articles of at least 1,032 tokens. Sample eight distinct offsets per article and take the first target in each eligible article, then second targets in article order up to 64 calls. Only the 128 predecessor tokens enter each fresh unpadded call. This yields 59 validation and 58 test articles. The `article` field of `calls*.npz` numbers eligible articles consecutively. The corpus IDs in `panels*.npz` also count skipped articles. The offline check verifies the mapping.

The Jacobian acts on symmetric Gram directions orthogonal to the all-ones matrix. Off-diagonal coordinates have the square-root-of-two weight. A Householder reflection removes the constant mode. Center vocabulary logits and divide by the square root of vocabulary size. With $m$ tokens in the vocabulary and centered output weights $W_c$, the Cholesky factor satisfies $L^\mathsf{T}L=W_c^\mathsf{T}W_c/m$. Write the suffix and head differentials as $S_i,H_i$. Thin QR gives $LS_i=Q_iR_i$. The compressed Jacobian $R_iH_i$ preserves **column inner products** (the right Gram). Stacking adds the right Grams without averaging. The left Gram changes dimension. The threshold counts `r3`, `r6` and `r9` use strict cutoffs of $10^{-3}$, $10^{-6}$ and $10^{-9}$ times the largest singular value. Near-zero singular values cannot certify algebraic rank.

[Transfer](transfer.py) uses 150 power iterations per head on the validation Gram of the response. [Direction selection](directions.py) retains the two largest absolute eigenvalues of the reshaped direction and removes the projected constant mode within their span. [Direct directional probes](probe_directions.py) apply the selected directions through the decoder without using the compressed test Jacobian. The cache experiment instead averages actual operators over the 64 validation calls. It recomputes the suffix on each test call with earlier layers held native.

## Reading the controls

[The call energy calculation](call_energy.py) keeps the two-dimensional plane selected before removal of the constant mode. This maximizes alignment inside that fixed plane only. A rank-one control uses the leading absolute eigenvector after two-sided centering. A shared control maximizes the sum of squared alignments across the 14 validation directions. The test axis is obtained from 150 power steps initialized at the validation axis. It enters only the spectral comparison. [Offline checks](check_directions.py) compare its Rayleigh quotient with a separate singular spectrum and check the residual, all 70 paired margins and agreement with direct directional probes.

For one head let $n_i$ be projected and $e_i$ total squared energy. The main fraction $\sum n_i/\sum e_i$ weights calls by energy. The equal-call mean of $n_i/e_i$ has median 86.78% across heads. All total energies in the panel were positive. A nonzero response map may give zero directional output, which retains zero energy. A zero map gives no defined fraction. Count zero denominators separately and withhold a ratio if its precision is unresolved. Among 4,480 individual fractions, 172 were below half. The median $(\sum e_i)^2/\sum e_i^2$ was 18.59. This concentration measure cannot count independent observations. With validation choices fixed, each of the 4,060 single-article deletions retained over 53.24%. The single-output bounds compare the rank-two projection with a rank-one symmetric quotient direction or an unrestricted bilinear factor of rank at most two or three. Margins are the observed rank-two fraction minus the computed bound on that head. The separate [comparison across output dimensions](#one-price-for-the-whole-tensor) uses both input supports.

### Arithmetic and replay

The target is the smooth real formula evaluated at the pinned weights. Rotary projections, attention softmax, normalization and readout use a binary64 reimplementation. The [pinned model 1 source](https://huggingface.co/fromthesky/PLDR-LLM-v51-SOC-110M-1/blob/7a34e2ca9aa78038683677cfda17fe3a9fe6da8a/modeling_pldrllm.py) uses float32 in rotary and eager softmax operations. Deployment requires a separate check in the actual inference arithmetic.

- The mixed calculation compares native all-row attention and a two-example suffix with final-row attention and two batches of 15 variants. TV uses direct softmax differences. Native replay inserts each call's own operators through this replacement path.
- The matched calculation uses final-row attention on both sides, the same projected inputs, masks and suffix batches of shape (2, 15, 896). Replaying native against native gives zero everywhere. Rounding can still hide a change.
- The extended check starts at these same binary64 projections and recomputes validation means, operators, final attention, suffix and readout for all 75 comparisons. Matched and extended TV use $b_j=\operatorname{expm1}(\delta_j)$ for the logit increment, native probabilities $p$ and $\bar b=p^\mathsf{T}b$. Then $\mathrm{TV}=\sum_jp_j|b_j-\bar b|/[2(1+\bar b)]$. Changes in TV across paths can reflect both layout and arithmetic.

[The screen](diagnostics.py) uses the root mean square of the 64 per-call RMS values and the mean of the 64 TVs. RMS is in centered logit units and TV is a probability distance. For each metric separately, `near_replay` means either binary64 estimate is at most ten times the larger native replay aggregate. `layout` marks disagreement between the binary64 calculations exceeding 10% of the larger magnitude. `precision` uses the same threshold for either comparison with extended precision. Zero effects and nonfinite measurements have separate flags. `clear` is a diagnostic outcome without a certified error bound.

All five joint substitutions and all single-head substitutions in models 1 through 4 cleared both screens. In model 5 only heads 2, 5, 7 and 13 cleared the RMS screen and only heads 2 and 13 cleared mean TV. Treat flagged binary64 values as unresolved. In units of $10^{-15}$ the mean TV on head 10 was 0.598 mixed, 0.439 matched and 0.264 extended, with mixed native replay 0.427. For the joint substitution the corresponding estimates were 26.348, 26.311 and 26.343. The extended check cannot restore lost precision in earlier layers.

### Matched binary32 paths

[The precision test](precision32.py) replaces all 14 operators by their validation means. Path A (`final`) casts the binary64 projections, residual and operators before the last attention calculation. Path B (`full`) works in binary32 from embeddings, including the rotary tables and metric. Both average the validation operators in binary64 before casting. The suffix and readout are in binary32. Differences and vocabulary probabilities are evaluated in binary64 from the rounded logits. Each native replay must match exactly.

For model 3, 41 of 64 calls in A and eight in B had zero centered-logit change. Model 5 had 64 zeros in both paths, with no differing operator entries in B. A zero measured difference in this arithmetic does not imply equality in the smooth formula. Appendix D.6 gives all five comparisons.

## Optional rerun from checkpoints

Use a separate directory so new measurements cannot overwrite the distributed arrays. The following commands start in `pilot/`. [Acquisition](acquire.py) uses curl over HTTPS and verifies each SHA-256 digest in [sources.json](sources.json). It downloads about 2.2 GB of public checkpoint weights plus configurations, tokenizers and WikiText-2 validation and test files. The repository contains measurements and code only, with no weights, corpus text or prompts. Check the terms of the linked upstream sources before reuse. The decoder implementation reads safetensors and executes no downloaded model code.

```sh
run_dir=$(mktemp -d)
cp *.py row_gram.c sources.json "$run_dir/"
cd "$run_dir"
export OPENBLAS_NUM_THREADS=3 OMP_NUM_THREADS=1 MKL_NUM_THREADS=3
python3 acquire.py
python3 check_intervention.py --device cuda:0
python3 response.py --device cuda:0
python3 transfer.py --device cuda:0
python3 probe_directions.py --device cuda:0
python3 call_energy.py --device cuda:0
python3 extended.py --device cuda:0 --workers 12
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 output_fit.py --device cuda:0
python3 article_panels.py --device cuda:0
python3 offset_panels.py --device cuda:0
python3 offset_panels.py --sensitivity --device cuda:0
python3 prefix_response.py --device cuda:0
python3 row_response.py --device cuda:0
python3 readout_response.py --device cuda:0
python3 length_response.py --device cuda:0
python3 precision32.py --device cuda:0
python3 summarize.py
python3 check_directions.py
python3 check_outputs.py
python3 check_panels.py
python3 check_offsets.py
python3 check_prefix.py
python3 check_readout.py
python3 check_transfer.py
python3 check_lengths.py
python3 check_gains.py
```

The last command writes `length_scales.csv` and checks the signs of the gains for all 3,500 combinations of head, calibration length, test length and prediction rule.

Two additional checks use archived reference files. The commands above leave those files in the original `pilot/` directory.

- [Exact ranks and nearby directions](#exact-ranks-and-nearby-directions) explains how to check the archived fits. To compare the new validation fits byte for byte, copy `directions64.npy` and `certificate/fits.npz` from the original `pilot/` into the same relative paths under `$run_dir`. Run `python3 check_ranks.py --compare` there with the single-thread settings above. It uses the new `transfer1.npz` through `transfer5.npz` and checks the offset competitors in `witnesses3.npz`.
- [Frozen row certificate](#frozen-row-certificate) gives separate commands for checking the archived rows in `pilot/` and regenerating the rows for model 3, head 1 from checkpoint inputs. For regeneration in `$run_dir`, compile the Gram kernel there and apply the single-thread settings before row extraction.

The runs used Python 3.14.6, NumPy 2.5.2, SciPy 1.18.1, PyTorch 2.12.1+cu132, safetensors 0.8.0, tokenizers 0.22.2 and PyArrow 25.0.1. Two RTX 4090 GPUs ran disjoint model subsets. The commands above use one GPU sequentially. The response, transfer, direction, call-energy, extended, output, panel, prefix, row, readout, length and precision scripts accept `--models 1 2` for a subset. Complete both splits for all five models before running the offline summaries. CPU execution via `--device cpu` can be much slower. The extended check requires NumPy long double spacing below $2\times10^{-19}$ at one.

[The signed intervention check](check_intervention.py) shares the checkpoint loader, prefix inputs and gated blocks. It reevaluates the active head and suffix and compares four centered log-probability calls with a derivative in the symmetric Gram direction. It also checks the symmetric first difference and the frozen-operator control on the first validation prefix of model 1. [The extended check](extended.py) uses CPU workers after GPU projection. Reduce the worker count if memory is limited. Recomputed files can differ in final digits across hardware and libraries.
