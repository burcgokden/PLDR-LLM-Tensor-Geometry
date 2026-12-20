# Paired prefix study

**Proposed design, 20 December 2026.** The [configuration](prospective.json) describes a future experiment. The existing five checkpoints and test panels are development data for this design. No new held-out result is reported.

## Freeze before measurement

Reserve independently trained checkpoint families. Split by whole articles before sampling windows. Remove overlapping text across splits. Fix sample sizes and stopping rules using development data. Record all fields listed under `required_before_test`, including the target keys and offsets. Keep one common target across the five lengths and require identical tokens on the shared suffix. Exclude the prediction target from every input.

Use the specified [validation fits](README.md#predicting-the-directional-output-on-each-prefix) separately for each checkpoint. Lock the code for fitting directions, forming the rank-two approximation, scoring entries and breaking ties by lowest index. Freeze the fitted arrays and their hashes before computing test responses. Include native retention, zero, frozen output, frozen map, mean tangent and one-entry prediction. At 128 tokens use unit scale. At other lengths report unit scale and the fixed square-root rule. A further validation-trained rule needs a separate specification before testing.

## Paired outcomes

For a checkpoint let $E$ be the sum of squared Frobenius norms of the true centered responses over its calls and heads, and $R_j$ the corresponding sum of squared errors for rule $j$. Gain over zero is $1-R_j/E$. The primary endpoint is the equal-weight mean over checkpoints of $(R_{\rm mean}-R_{\rm entry})/E$ at 128 tokens with positions restarted at zero. Report zero denominators with raw losses and omit undefined ratios, giving their counts.

Report the energy-pooled result separately. Give paired head and call distributions, negative counts, absolute centered-logit RMS and denominators. Cluster uncertainty by checkpoint family and article, keeping repeated calls, arms and common targets together. Report article deletions, the effect of dropping the two largest energy heads and offset sensitivity separately.

## Position, prefix and cost controls

Cross positions restarted at zero with positions aligned to the final index of the 1,024-token window. Recompute every prefix in full. With positions fixed, replace only the last input token by the next different terminal token in cyclic panel order. Include identical-input duplicates in the same batch. Measure first and penultimate rows and the full earlier query array. Record precision, evaluation mode, batch size and device. Any reuse of earlier states needs a separate error comparison.

Measure synchronized end-to-end times on matched hardware at the same precision and batch size. Include fit time and its amortization, Gram construction, generator rows, attention, full suffix derivative and readout. Record memory and latency distributions. A tensor price alone gives neither execution time nor generation quality.
