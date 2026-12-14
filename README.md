# Delayed Information: the Lean 4 proofs

[![Build](https://github.com/BartlettCJ/delayed-information-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BartlettCJ/delayed-information-lean/actions/workflows/build.yml)

This repository is the formal proof that accompanies the paper

> Chris Bartlett, *Delayed Information and the Landauer Cost of Erasure: Reversible Clearing, Finite Storage and the Value of Joint Encoding*, working paper, version 1.029, 15 December 2026.
> DOI [10.5281/zenodo.25148563](https://doi.org/10.5281/zenodo.25148563).

Every numbered result of the paper, eleven in all, is proved here, together with the two bounds on the leading extra cost that follow Theorem 10. The files are the `lean/` folder of the archive on the paper's Zenodo record. This README is the
archive's own, with this preface and the section on building from this repository added. The archive fixes mathlib's commit in `lakefile.toml`; `lake-manifest.json`, which fixes the commits of mathlib's own dependencies, is added here so that the build can fetch mathlib's compiled files.

The Lean files cover the eleven numbered results of the manuscript. [OptimalChannels](OptimalChannels.lean) and [PricedThreshold](PricedThreshold.lean) are useful starting points for the two calendar theorems. The table below gives the other entry points. The formal proofs sometimes take a different route from the written ones, especially for the centred positive part and the local calendar codes.

## The finite comparison

[OptimalChannels.lean](OptimalChannels.lean) proves `theorem1_finite`. It supplies a minimising schedule, exact-rate maximisers of the information bottleneck curves and, for every positive integer scale, both attained machine minima with

$$m V \le C_m^* \le C_m^{\rm sep} \le m V + \sum_i E_i(m).$$

The same witnesses work at every scale. [Comparison.lean](Comparison.lean) defines `finiteError` from the three dispersions of those channels and proves the finite inequality for any such choice. [OrdinaryMinimum](OrdinaryMinimum.lean) gives a scale-independent coefficient for the square-root error and both limits. [PooledPrices](PooledPrices.lean) proves `theorem1_pool`, identifying the very same V with an attained minimum in the pooled formulation.

Observations can coincide. Jobs are ordered by observation date with ties broken consistently. Sample counts are positive in the rate formulation. The price and capacity functions are nonnegative. `ceil = false` charges the logarithm of the reachable support and `ceil = true` rounds that quantity up to whole bits.

[Market.lean](Market.lean) proves existence of both operational minima. [CalendarLower.lean](CalendarLower.lean) projects every legal joint machine to a feasible plan. [CalendarUpper.lean](CalendarUpper.lean) constructs a separate machine for any feasible schedule with its channels. The two directions can also compare arbitrary feasible candidates.

### Reading the model

* A job has a strictly positive law on its finite support. Two maps give the visible input and the observed output. They may both be many-to-one. A channel on this support must have identical rows at equal visible inputs. This represents the Markov constraint, including noisy observations.
* In [RealPlans.lean](RealPlans.lean), the programme is written in split form. Each point records the input information and relevance of an actual finite channel. Job i ends its live path at nᵢ times the first coordinate and admits nᵢ times the coordinate difference. Optimisation ranges over all such points. In [Auxiliary.lean](Auxiliary.lean) a disjoint output tag implements convex mixtures.
* [LiveBalance](LiveBalance.lean) gives the pooled formulation. The first coordinate of a live schedule is the rate per sample. The second consists of windows with zero residuals, so each job contributes only its pre-observation discard to the base price. [PoolJoin](PoolJoin.lean) combines the residuals and [PoolSplit](PoolSplit.lean) restores them. The hard capacity and total cost are preserved. [PoolMinimum](PoolMinimum.lean) uses the proved admission reduction to attain the same minimum with deposits equal to final live amount minus maximised relevance. The pooled definition eliminates the paper's redundant choice of larger admissions. `Ledger.normalize` proves that allowing any feasible excess cannot reduce this price.
* Cut t is immediately before zero-based event t. A job is idle through cut a, live on cuts a+1 through d, and residual thereafter. Both extreme states are fixed. The capacity at cut t is B t, with the capacity at the two fixed cuts any nonnegative value. Unused dates may be padded with zero prices and capacities. Logarithms are natural. Convert a budget in bits to nats by multiplying by ln 2. The code uses exactly the whole-bit floor in the state-count constraint. Divide the resulting costs by ln 2.

### Proof route for the calendar

1. [JobClock](JobClock.lean), [Panels](Panels.lean), [FreshInputs](FreshInputs.lean) and [Live](Live.lean) expose earlier jobs in order. The old state is a function of visible histories. The ordered information increments telescope and a live increment cannot increase between arrival and observation.
2. [Expired](Expired.lean), [Clearing](Clearing.lean) and [Storage](Storage.lean) use one pooled stock. They bound the projected discard by the actual conditional reset loss, prove nonnegative clearances and charge storage on the reachable support. This permits copying earlier ports into the state.
3. [Letter](Letter.lean), [Ambient](Ambient.lean) and [Extraction](Extraction.lean) resample one letter of a job while retaining all other random inputs in the ambient law. This supplies a channel at the exact final live rate. Giving the full earlier jobs to the auxiliary bounds the relevance with earlier observations alone.
4. [LowerCost](LowerCost.lean) shrinks deposits. [Portions](Portions.lean) and [Windows](Windows.lean) split the balance in proportion to the amounts available, including zero balances. [SplitCost](SplitCost.lean) proves equality of costs. [Projection](Projection.lean) rescales to the base calendar.
5. [InformationTail](InformationTail.lean) through [KernelDesign](KernelDesign.lean) prove both information-tail bounds, hash all prefix lengths with a single table and scale the three dispersions for iid data. [Nested](Nested.lean) proves causal truncation. [EventLoss](EventLoss.lean), [Deficits](Deficits.lean) and [FixedMachine](FixedMachine.lean) sum the price inequalities before fixing a deterministic design for the entire path. [Bank](Bank.lean) combines the independent registers under the common hard budget.
6. [FiniteCosts](FiniteCosts.lean) records state fibres and reachable cardinalities. Only finitely many resulting cost values are possible, even when the finite alphabets range over all types.

## Guide by statement

| Statement | Entry point in Lean | Coverage |
| --- | --- | --- |
| Theorem 1 | [OptimalChannels](OptimalChannels.lean), `theorem1_finite`, [PooledPrices](PooledPrices.lean), `theorem1_pool` | Exact finite comparison, minimisers of the continuous and machine programmes and both limits. |
| Lemma 2 | [IndexLemma](IndexLemma.lean), `lemma2` | Exact channel simulation, quotient entropy with both constants, lower bound on mean retained entropy and upper bound on mean conditional entropy. |
| Theorem 3 | [Translations](Translations.lean), `theorem3`, `theorem3_separate`, [Uniform](Uniform.lean), `uniform_translation` | Joint and separate terminal optima for independent uniform group inputs with supported additive errors, including coincident observations. The separate optimum is attained with coordinatewise updates and messages. |
| Lemma 4 | [HeavyAtoms](HeavyAtoms.lean), `lemma4` | Both finite inequalities, including ties, the precise collision term and the lower bound when the heavy atoms exhaust the alphabet. |
| Lemma 5 | [CentredSharp](CentredSharp.lean), `lemma5` | Exact leading coefficient with error bounded by a constant divided by √n, for every positive n and arbitrary finite information laws with positive variance. |
| Theorem 6 and Corollary 7 | [SharpCosts](SharpCosts.lean), `theorem6_corollary7`, `equal_laws` | Attained joint, separate and integer-register minima, their constant terms, and both gaps for arbitrary finite families of independent positive-variance error laws. |
| Corollary 7, finite selection bound | [Fractional](Fractional.lean), `fractional_selection_bound`, `arbitrary_allocation`, [SelectTail](SelectTail.lean), `select_tail` | The finite weighted lower bound with arbitrary fractional selection, threshold existence and its sum over possibly unequal source laws. |
| Theorem 8 | [Prediction](Prediction.lean), `theorem8`, `theorem8_entropy`, `theorem8_joint`, [NoisyChannel](NoisyChannel.lean), `theorem8_channel`, `seeded_curve`, `theorem8_noisy` | Joint and separate maxima for general finite channels under the bit budget. The converse also holds at the actual entropy rate of each code. |
| Theorem 9 | [DelayedInformation](DelayedInformation.lean), `theorem9`, [Attainment](Attainment.lean), `ordinary_joint` | Unrestricted finite alphabets, auxiliary reduction, exact comparison of the curves, endpoints and collapse criterion. |
| Two events | [Operational](Operational.lean), `saving_is_cost_gap` | Both cost minima exist under the hard product-cardinality constraint. Their difference equals the saving used below. |
| Theorem 9, block rates | [OperationalInterval](OperationalInterval.lean), `theorem9_coefficient`, [Linear](Linear.lean), `linear_iff_curves`, [Exterior](Exterior.lean), `theorem9_exterior` | Exact first-order coefficient with a square-root error at every fixed rate. Positive linear saving exactly on the open interval. At every fixed rate strictly outside the closed interval the saving is between zero and C times q to the n for some 0 < q < 1. |
| Theorem 10 | [SharedCosts](SharedCosts.lean), `theorem10_costs`, [PooledPrices](PooledPrices.lean), `theorem10_pool`, [PricedThreshold](PricedThreshold.lean), `theorem10_threshold` | Both local cost bounds, the joint saving with a uniform square-root error and the positive-price equality criterion. |
| Calendar gap bounds | [Calendar](Calendar.lean), `calendar_gap_bounds` | Both quantitative bounds, with nonnegative prices and different optimisers in the two sums. |
| Theorem 11 | [Endpoints](Endpoints.lean), `theorem11_finite`, [Orders](Orders.lean), `theorem11_orders` | Inequalities (9) and (10) at every block length and both endpoint dichotomies for L < U. |

The main namespace is `DelayedInformation`. Finite coding and asymptotic bounds use `Blocks` within it. Calendar declarations use `Ledger`. Logarithms are natural. To apply a rate in bits, multiply it by ln 2. The state count at rate r in nats is exactly two to the power floor(nr / ln 2). Divide costs in nats by ln 2. The expression q log q in Lemma 4 uses this same convention.

## Other proof routes

1. [Info](Info.lean) through [Attainment](Attainment.lean) use finite laws on the input supports. The outputs may have unused letters. The single-letter proof reduces arbitrary finite auxiliary alphabets by preserving two information coordinates and the marginal. It identifies the two boundaries by equality in data processing.
2. [AggregationBridge](AggregationBridge.lean) handles a randomised label channel. Given a deterministic message of the full input, choose for each label the message giving that label highest posterior probability. This yields a deterministic map of the label with the same alphabet and at least the original label relevance. [Budget](Budget.lean) permits any positive integer factor sizes whose product fits.
3. The finite upper endpoint uses a fractional entropy cover of rows. The lower endpoint uses a contraction proved from finite support paths and tensorised over independent samples. Neither comparison constant depends on block length. The maps, constants and quantifiers can be read together in [Endpoints](Endpoints.lean).
4. [Pack](Pack.lean) minimises the sum of squared bin masses. A single move bounds the extra mass sharing any observed atom's bin by the reciprocal of the alphabet size. [TailBounds](TailBounds.lean) compares optimal loss with the expected excess information. [Collision](Collision.lean) instead isolates the heavy atoms and averages the move inequalities over the residual bins. [ResidualBins](ResidualBins.lean) gives the sharper finite comparison for any light set.
5. [MomentsIID](MomentsIID.lean) through [Growth](Growth.lean) obtain the square-root lower bound from the second and fourth moments. Giving one job extra width forces a compensating loss elsewhere. [AllocationBounds](AllocationBounds.lean) makes this argument for all product allocations. Uniformity in [Spectrum](Spectrum.lean) concerns the supported label values. [Growth](Growth.lean) defines bounded saving and two-sided square-root order with an explicit eventual quantifier.
6. [Tilt](Tilt.lean) and [Coding](Coding.lean) prove exponential estimates for the same deterministic binning construction. Below the common-part rate [Splitting](Splitting.lean) spends every bit, including when some jobs have zero entropy. [Savings](Savings.lean) transposes the independent input array and proves that allowing a joint code can only help.
7. [Ledger](Ledger.lean) works directly with the pooled balance. An arbitrary live plan fixes the live charges and remaining capacity at every cut. When admissions drop, the removed stock at the next cut is the smaller of the old balance and the unspent reduction. The minimum future reset price is nondecreasing, which gives the lower bound after telescoping. Extra admissions can be disposed of immediately for the reverse bound. [Programs](Programs.lean) minimises admissions and compares any two supplied optima. [Calendar](Calendar.lean) constructs a curve certificate from actual deterministic observation data separately for each job. The live rate is the amount at observation divided by the job's sample count. The first calendar event is numbered zero.

## Terminal compression and unequal sources

The terminal proof uses coordinates (error, observation). With the observation uniform and independent of the error, subtracting the embedded error gives the original uniform input independent of the error, as shown by `uniform_translation`. The original grouping of the input alphabet supplies the earlier storage capacity. Event zero in this part of the development is the first possible observation after the input has been stored in full. Storing that input by the identity map has zero loss. The observation port masks every other position.

[TerminalBound](TerminalBound.lean) conditions the entire history on the observations and the last summary. The telescoping argument even allows arbitrary earlier joint state maps. Resampling the error at fixed observations reduces each conditional prediction problem to a deterministic aggregation on the original error law. [TerminalPath](TerminalPath.lean) proves the converse cost is attainable by invertible updates with the current port open. [TerminalOpt](TerminalOpt.lean) proves attainment over all feasible integer allocations. [Translations](Translations.lean) replaces one coordinate at a time, using only that coordinate's input and observation. At the last observation a local summary can use any function of its own history. The input and error supports may have different sizes.

The fractional estimate is valid for arbitrary weights between zero and one summing to probability q. It gives the final lower bound of `fractional_selection_bound` directly. The separate version subtracts q times the logarithm of the total available number of states. Choosing q equal to one half gives the finite estimate used in Corollary 7, including allocations far from the individual entropies.

## The sharp expansion

[SharpCosts](SharpCosts.lean) gives the conclusion in the notation of the terminal experiment in Theorem 3. All three costs are attained. Let $h$ be the sum of the per-job entropies, $\delta=nh-\lfloor nh/\log 2\rfloor\log 2$ and $J$ the number of jobs. The two main terms for the residual losses in nats are

$$
\begin{aligned}
D_{\rm joint} &= \sqrt{\sum_i \sigma_i^2}\sqrt{n/(2\pi)}
                 +\delta/2-(\log 2)/2,\\
D_{\rm sep} &= \left(\sum_i \sigma_i\right)\sqrt{n/(2\pi)}
                 +\delta/2-J(\log 2)/2 .
\end{aligned}
$$

For some fixed $K\ge 0$ and $N\ge 1$, every $n\ge N$ gives an error at most $(1-z)K/\sqrt n$ in each of the two formulas $znh+(1-z)D$, the separate formula with integer registers, and the two differences after cancelling the rounding term. The same $K,N$ work for every admissible embedding of the supported errors into finite groups, every permitted port order and $0\le z<1$. The declaration **equal_laws** specialises the main terms to the common law of Theorem 6. The residual constant in the difference becomes $-(J-1)/2$ in bits.

### A second proof of the analytic step

The Lean proof uses two applications of Stein's identity. The argument is finite except for the following Gaussian half-line integrals.

$$
 M_j(x)=\int_0^\infty t^j\exp(-t^2/2-xt)\,dt,\qquad
 \mu=M_0(0)=\sqrt{\pi/2}.
$$

[Mills](Mills.lean) proves $M_1+xM_0=1$ and $M_4+xM_3=3M_2$ for $x\ge0$ by integration by parts. Write $s(x)=1$ for $x\ge0$ and $s(x)=-1$ otherwise. [GaussianJet](GaussianJet.lean) uses

$$
 f(x)=s(x)(M_0(|x|)-\mu),\quad p(x)=-M_1(|x|),\quad q(x)=s(x)M_2(|x|),\\
 g(x)=M_3(|x|),\qquad r(x)=-s(x)M_4(|x|).
$$

The two identities read $xf-p=1-\mu|x|$ and $xg-r=3q$. Away from zero $p=f'$, $q=f''$ and $r=g'$. [ExpTaylor](ExpTaylor.lean) and [MillsTaylor](MillsTaylor.lean) bound the Taylor remainders. A step of size at most $h$ can cross the origin only from the strip $|x|\le h$, and the proof accounts for this strip separately.

For a sum $S$ of $n$ iid centred steps $D_i$ of variance $1/n$ and absolute size at most $h$, put $T_i=S-D_i$. [SteinSum](SteinSum.lean) tests the sum against a clipped linear function to bound the average probability of $|T_i-c|\le h$ by $2h$, uniformly in $c$. [SteinJet](SteinJet.lean) takes $b=n\,\mathbb E[D_i^3]/6$ and tests with $f+bg$. The quadratic Taylor term in $f$ contributes the third moment. The $3bq$ term from the second identity cancels it. The resulting bound has the form

$$
 \left|1-\mu\,\mathbb E|S|\right|\le 21 A h^2
$$

with a fixed Gaussian moment constant $A$. Since the sum is centred, its mean positive part is half its first absolute moment. Undoing the variance normalisation gives precisely the $O(n^{-1/2})$ error of Lemma 5, for lattice and nonlattice inputs alike.

[Shifted](Shifted.lean) tests with $M_0(|x-c|)$ and controls the signed tail including the boundary. [HalfChoice](HalfChoice.lean) obtains a median bound from the shifted estimate and proves that selecting exactly half the mass costs $O(h^2)$ in the normalised centred expectation. [ExponentialWindow](ExponentialWindow.lean) tests the unscaled sum $V$ with $x/(1+|x|)$ to control $\mathbb E\exp(-|V|)$, which bounds both the heavy count and the light collision sum. These arguments require no separate limit theorem.

[CriticalProfile](CriticalProfile.lean) and [CriticalBins](CriticalBins.lean) combine these estimates with Lemma 4 and the fractional selection inequality. [CriticalSingle](CriticalSingle.lean) gives the single-law expansion. Its lower estimate holds for every positive alphabet size. [ProductLaw](ProductLaw.lean) identifies the joint experiment with repetitions of a tuple and proves additivity of the information variance. [CriticalSplit](CriticalSplit.lean) sums the lower bounds over arbitrary allocations and constructs integer bit widths spending the full budget for the upper bound. [BitTerminal](BitTerminal.lean) establishes the restricted minimum for integer registers.

## The code and the channel

[ClockBoxes](ClockBoxes.lean) and [ClockLaw](ClockLaw.lean) construct the race on a unit cube. Disjoint boxes for successive time intervals give a geometric sum. Taking the mesh to zero bounds the probability of each strict winner from below. The lower bounds sum to one, so they are exact. [FiniteEvents](FiniteEvents.lean) retains finitely many comparisons and removes cells of measure zero. In [Simulation](Simulation.lean), increasing a rival's race weight bounds how often that rival can precede the chosen letter in the marginal ordering. Summation gives the conditional rank bound.

[LogIndex](LogIndex.lean) and [Quotient](Quotient.lean) give the minimum of the two entropy estimates in Lemma 2. [IndexLemma](IndexLemma.lean) ensures equal kernel rows always use the same encoding, even for a fixed design. [LocalCode](LocalCode.lean) fixes the designs jointly. [ChannelBlock](ChannelBlock.lean) proves exact scaling of the rate, relevance and information standard deviation under repetition. [TwoPoints](TwoPoints.lean) proves that two designs suffice for a single rate constraint. Rounding the length of the more expensive design down lets the other design use every remaining position while respecting the product budget.

For noise, a finite sample can include a hidden variable. The relation in [Position](Position.lean) identifies local outcomes with the same visible input. Both the encoding maps and the auxiliary kernels must agree on those outcomes. [PrivateNoise](PrivateNoise.lean) preserves this condition in the compactness argument. [HiddenCode](HiddenCode.lean) and [HiddenSharing](HiddenSharing.lean) preserve it when choosing and concatenating deterministic codes. [Converse](Converse.lean) puts each code in the convex hull at its entropy rate, with possible slack in the relevance coordinate.

[NoisyChannel](NoisyChannel.lean) constructs the two experiments from a single stochastic matrix. The extra coordinate indexed by `none` has independent law W. Its message is constant and its auxiliary law is independent of the seed. The real encoders have indices `some i`. The joint experiment has a single encoder reading the entire input tuple. The theorem supplies the exact identity P(g(x,seed) = y) = K(x,y) for every input row. `seed_mass` identifies the product probabilities under the two presentations. `Prediction` states the bounds on an attained maximum, and `theorem8_entropy` applies to individual messages without any prescribed alphabet budget.

## A uniform estimate

Write S(n,r) for the saving in nats. There are positive constants a, d and K depending only on the source and observation. For every n at least one and every nonnegative r, [depth_lower](Linear.lean) proves

$$
 S(n,r) \ge n\min\{a(r-L),d(U-r)\}-K\sqrt n.
$$

On the closed interval [L,U], [near_low and near_high](Depth.lean) give

$$
 S(n,r) \le \min\{n(r-L)+K_C\sqrt n,\ n(U-r)+K_T\sqrt n\}.
$$

The constants are uniform in r. This proves linear growth at every fixed interior rate directly from the finite endpoint comparisons. It also gives bounds for moving rates. Separately, [theorem9_coefficient](OperationalInterval.lean) gives a constant C at each fixed r with |S(n,r) − n(F(r) − G(r))| ≤ C√n for every positive n. When L equals U the common threshold has an upper bound of order square root of n. The two dichotomies require strict inequality.

## The componentwise calendar

[Factored](Factored.lean) and [Components](Components.lean) express the live amounts and observation relevance in terms of the local codes. [LocalBound](LocalBound.lean) proves the converse, together with existence of a local minimum. Each job has independent finite components. The common observation may depend on all of them. A component may carry hidden noise. For an arbitrary stochastic observation, include the independent finite seed of [NoisyChannel](NoisyChannel.lean) as a component with constant visible input.

The upper bound needs a family of codes, one for each live cut. It also needs control of the final index conditional on the observation. The proof uses the following construction.

1. [IndexScore](IndexScore.lean) selects a deterministic design controlling the entropy deficit and the mean absolute deviation of the conditional information together. [ScoreProduct](ScoreProduct.lean) applies the estimate to a product channel. The final index can be processed jointly after observation.
2. [Bundle](Bundle.lean) records a product index with a bound uniform in the sample count. [HalvesInfo](HalvesInfo.lean) and [HalvesMismatch](HalvesMismatch.lean) compare concatenations. [BundleAdd](BundleAdd.lean) and [BundleMix](BundleMix.lean) extend the bound to the whole convex hull by rounding towards the cheaper point. This argument works for zero-length pieces as well. It avoids fixing a particular three-block decomposition in the coding proof.
3. [FixedPrefix](FixedPrefix.lean), [Widths](Widths.lean), [PackFront](PackFront.lean) and [PackEntropy](PackEntropy.lean) allocate the spare live widths, nest the prefixes and bound their total entropy deficit. [Seal](Seal.lean) and [FrontCodes](FrontCodes.lean) put the product index at the last live cut. [JobCodes](JobCodes.lean) proves the single-job coding condition via the residual construction in [GatePost](GatePost.lean). [LocalAttained](LocalAttained.lean) now obtains both sides of the operational estimate without assuming the codes or an optimal plan.
4. [Transport](Transport.lean) and [CommonWorld](CommonWorld.lean) transfer joint machines along the bijection between arrays of component blocks and blocks of vectors. They preserve reachable supports and costs. [SharedCosts](SharedCosts.lean) proves `theorem10_costs` on the same sample space for both classes. A constant independent of m bounds both the local excess and the absolute error in the saving by that constant times √m.
5. [VisibleCompact](VisibleCompact.lean) bounds the ordinary auxiliary alphabet by the visible alphabet size plus two. [PathSpace](PathSpace.lean) and [RealMinimum](RealMinimum.lean) give compactness and minimisation for schedules. [Triangle](Triangle.lean) and [LocalMinimum](LocalMinimum.lean) cover the convex hull of product points. [ExactPoint](ExactPoint.lean), [VisibleGraph](VisibleGraph.lean) and [ComponentGraph](ComponentGraph.lean) maximise relevance at the exact rate in both regions. Full revelation of the visible input dominates any admissible channel, so time sharing with it fills any slack.
6. [PooledPrices](PooledPrices.lean) produces pooled optima for both curves with the values in `theorem10_costs`. [PricedThreshold](PricedThreshold.lean) specialises to deterministic observations and positive reset prices. It proves that the values agree exactly when one joint optimum avoids all open intervals simultaneously. Rates at the endpoints are allowed.

## Scope

The table covers the eleven numbered mathematical results. [Examples](Examples.lean) also checks the two-bit parity interval and direct observation. The general parity and erasure illustrations, the comparison with the literature and the correspondence between the paper's language and these definitions remain written.

## Checking the files

This edition uses Lean 4.19.0 and mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The archive contains the Lake configuration as `lakefile.toml`. With these dependencies installed, run `lake build`. After the build, `lake env lean Check.lean` prints the statement of every declaration in the table above, with the supporting declarations audited with them, and the axioms each depends on: only `propext`, `Classical.choice` and `Quot.sound`. For individual axiom reports use `lake env lean -j1 OptimalChannels.lean`, `lake env lean -j1 SharedCosts.lean` or `lake env lean -j1 PricedThreshold.lean`.

## Building from this repository

Install [elan](https://lean-lang.org), the Lean version manager. Then, in this folder:

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The first command fetches mathlib at the fixed commit, with its compiled files; this is a download of several
gigabytes. The second compiles the project. The last prints each statement and the axioms it depends on. GitHub runs
the same commands on every change to this repository.

## Licence

MIT; see `LICENSE`. Please cite the paper by its DOI; `CITATION.cff` gives the details.
