# Paper guide

*Classical and quantum rapid mixing on graph balls of the two-dimensional Ising torus*

The reference numbering follows manuscript version 9. Each link points to a declaration in the `IsingGraphBalls` namespace. The [machine-readable table](paper.tsv) includes all corresponding roots for the 22 labels in the archived concordance. The links here select one or two starting points per row. Use [the theorem index](evidence/theorems.tsv) for the types printed by Lean and [the input index](evidence/inputs.tsv) to locate references to the three statistical mechanics inputs.

## Scope of the statements

* The [planar theorem](IsingGraphBalls_B31.lean#L56) takes two explicit hypotheses. The first is the implication from the fast region to the [square estimate (S)](IsingGraphBalls_B28.lean#L37) in equation (2). The second is the planar finite-set criterion FC₂ for the critical point. The two branches are isolated in [`Final.fast`](IsingGraphBalls_B31.lean#L25) and [`Final.slow`](IsingGraphBalls_B31.lean#L38).
* The general-dimensional lower bounds in [`Final.sections_four_five`](IsingGraphBalls_B31.lean#L110) take the dimension-dependent finite-set criterion FC_d. This establishes slow mixing in the stated regime. The paper supplies the physical identification of the critical point and the fast-regime implication separately.
* The diagonal comparison in [`Final.diagonal`](IsingGraphBalls_B31.lean#L99), the β = 0 bound in [`V6.beta_zero`](IsingGraphBalls_B28.lean#L364) and the sharp coefficient results require none of those external hypotheses. See also [`Final.coefficients`](IsingGraphBalls_B31.lean#L71) for parameter families and [`V6.fixed_positive`](IsingGraphBalls_B28.lean#L446) for fixed positive inverse temperature.
* In the tables, S, FC2 and FCD mark references to the corresponding symbols. SFC2 marks both S and FC2. A dash indicates that the scan found none of those symbols. A symbol may occur in a conclusion, as in the proof of (S) at β = 0. The precise hypotheses are in the Lean statements.

## Seven numbered results

| Result | Scope | Lean entry points |
| --- | --- | --- |
| Theorem 1 | Planar classical phase diagram. The fast branch uses fast region ⇒ (2). The slow branch uses FC₂. | [`Final.phase`](IsingGraphBalls_B31.lean#L56), [`V6.theorem_one`](IsingGraphBalls_B28.lean#L113) |
| Lemma 2 | Geometry of the lift. At most eight lines cover the exterior neighbours. | [`V6.lemma_two`](IsingGraphBalls_B28.lean#L59), [`Audit.geometry_v4`](IsingGraphBalls_B07.lean#L618) |
| Lemma 3 | Single-site and summed influence estimates given (2). | [`V6.lemma_three`](IsingGraphBalls_B28.lean#L69), [`Gibbs.lemma3`](IsingGraphBalls_B02.lean#L976) |
| Corollary 4 | Quantum classification for each fixed κ ≥ 0 using fast region ⇒ (2) and FC₂. | [`Final.phase`](IsingGraphBalls_B31.lean#L56), [`V6.corollary_four`](IsingGraphBalls_B28.lean#L334) |
| Proposition 5 | Optimal common coefficient 9/5 at κ = 0 and refinements for radii ≥ 2. | [`V6.proposition_five`](IsingGraphBalls_B28.lean#L245), [`Sharpness.admissible_univ`](IsingGraphBalls_B26.lean#L653) |
| Lemma 6 | Weighted pinching in finite dimension. Zero projections are allowed. | [`V6.lemma_six`](IsingGraphBalls_B28.lean#L397), [`ProjectionFamily.lemma_six`](IsingGraphBalls_B21.lean#L271) |
| Proposition 7 | Radius-one distances with κ = 0. Exact values at β = 0 and bounds at finite β. | [`V6.proposition_seven`](IsingGraphBalls_B28.lean#L418), [`OneExact.proposition_seven`](IsingGraphBalls_B25.lean#L602) |

## Fifteen numbered equations

| Equation | Role | Lean entry points |
| --- | --- | --- |
| Equation (1) | Classical total variation bound from (2), including the direct proof with C = 1. | [`V6.classical_fast`](IsingGraphBalls_B28.lean#L103), [`V6.censored_route`](IsingGraphBalls_B28.lean#L96) |
| Equation (2) | Square estimate (S). Supplied for the general fast regime, proved at β = 0. | [`V6.square_from_positive_radii`](IsingGraphBalls_B28.lean#L54), [`Gibbs.include_radius_zero`](IsingGraphBalls_B03.lean#L512) |
| Equation (3) | Set estimate derived from (2). | [`V6.equation_three`](IsingGraphBalls_B28.lean#L65), [`Gibbs.eq2_implies_eq3`](IsingGraphBalls_B03.lean#L475) |
| Equation (4) | Block contraction under the local Influence and Relaxed hypotheses. | [`V6.equation_four`](IsingGraphBalls_B28.lean#L80), [`Dynamics.average_eq`](IsingGraphBalls_B04.lean#L2090) |
| Equation (5) | Two-sided comparison for the full trace norm and twice the classical distance. | [`V6.equation_five`](IsingGraphBalls_B28.lean#L238), [`Review.coefficient_iff`](IsingGraphBalls_B08.lean#L1023) |
| Equation (6) | Layer bound for radii ≥ 2 with a uniform per-site estimate. | [`LayerBound.equation_six`](IsingGraphBalls_B18.lean#L289), [`LayerBound.layer_formula`](IsingGraphBalls_B18.lean#L191) |
| Equation (7) | Balanced transverse couplings and the gain and loss terms. | [`V6.equation_seven`](IsingGraphBalls_B28.lean#L136), [`V6.gain_and_loss`](IsingGraphBalls_B28.lean#L158) |
| Equation (8) | Matrix word bound as a hypothesis for (9), with sufficient tests for concrete weights. | [`WeightedHistory.matrix_word_iff`](IsingGraphBalls_B16.lean#L765), [`BallLayers.eq8_of_tests`](IsingGraphBalls_B17.lean#L814) |
| Equation (9) | Summation over histories subject to (8). | [`V6.word_comparison`](IsingGraphBalls_B28.lean#L379), [`WeightedHistory.matrix_eq8_to_eq9`](IsingGraphBalls_B16.lean#L843) |
| Equation (10) | Coefficient bound for proper balls of radius ≥ 3. The full torus is handled separately. | [`V6.equation_ten`](IsingGraphBalls_B28.lean#L389), [`LargeBalls.fraction_eq`](IsingGraphBalls_B19.lean#L611) |
| Equation (11) | Sufficient scalar condition on the weights. | [`WeightedPinching.scalar_certificate`](IsingGraphBalls_B10.lean#L30), [`WeightedPinching.sandwich_identity`](IsingGraphBalls_B10.lean#L70) |
| Equation (12) | Trace norm estimate under (11) for positive semidefinite inputs. | [`WeightedPinching.weighted_pinching`](IsingGraphBalls_B10.lean#L174), [`V6.lemma_six`](IsingGraphBalls_B28.lean#L397) |
| Equation (13) | Exact unrestricted and separable distances for β = 0. | [`OneExact.eq13`](IsingGraphBalls_B25.lean#L534), [`OneExact.sep_exact`](IsingGraphBalls_B25.lean#L374) |
| Equation (14) | Upper and lower bounds for finite inverse temperature. | [`OneBounds.eq14`](IsingGraphBalls_B24.lean#L688), [`OneBounds.eq14_zero`](IsingGraphBalls_B24.lean#L697) |
| Equation (15) | Sequence criterion for approaching 9/5 on nonempty active sets. | [`V6.equation_fifteen`](IsingGraphBalls_B28.lean#L431), [`Sharpness.eq15_explicit`](IsingGraphBalls_B26.lean#L438) |

The table records a mathematical correspondence. Some entries identify an input, an intermediate implication or a different proof of the same bound. The kernel checks the Lean statements. It cannot establish that every sentence, citation or notation in the paper has the intended meaning. The original project targeted revision 6. Version 9 retained the numbering of these results and equations. References to version 6 in Lean comments and namespace names are historical.
