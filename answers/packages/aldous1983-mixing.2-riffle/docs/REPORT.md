# Formal scope

The [manuscript](paper.pdf) treats the stationary Markov model of [Aldous, Example 4.17](https://doi.org/10.1007/BFb0068322), with independent words. Its upper bound allows nonstationary initial bits and inhomogeneous independent switches, with each bit or switch probability and its complement uniformly positive.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `gate` | Conditional energy loss for a pair with either assignment possible. |
| Lemma 2 | `covariance` | A bound on absolute second moment row sums controls linear statistics. |
| Lemma 3 | `pairing` | Paired estimates on products imply bounds on all even moments. |
| Lemma 4 | `selected` | A stable binary sort thins an aligned cyclic interval. |
| Lemma 5 | `orientation` | The interval second and eighth moment hypotheses control the expected cost in one orientation. |
| Theorem 6 | `arcPair` | The costs of complementary orientations have main coefficient $91/100$ before the endpoint correction. |
| Lemma 7 | `density` | Radius comparison gives a normalized density deficit with contraction factor $7/8$. |
| Lemma 8 | `windows` | Local differences and interval sums bound a single site. |
| Lemma 9 | `drift` | The scalar loss and drift inequalities yield a common contracting potential. |
| Theorem 10 | `decay` | The finite recurrence gives geometric decay. |
| Lemma 11 | `tag` | The mean conditional total variation distance is bounded by the mean squared energy. |
| Lemma 12 | `support` | A high-probability seed set gives a small set in the image. |

## Interpretation

The [challenge](../lean/palomar/MarkovRiffle/Challenge.lean) uses finite probability laws over real vectors and finite sums. `before` and `arc` specify the cyclic order induced by stable sorting. Restricting the order comparison to free positions gives the order in the paper. `pairing` permits repetitions among indices and any permutation into pairs, using the type `J × Bool` for the slots. The application takes four pairs.

`Selection` holds a selected length, a signed sum and an event. `Bounds` lists the hypotheses of the one-orientation estimate, including moment bounds over the whole sample space. The length and pointwise sum constraints apply on the event. In `arcPair` the two events need only the stated separate upper bounds. The function `weight` is $1/(r^2\sqrt r)$, and `scale` is $\sqrt{r\sqrt r}$. The application uses positive lengths, with a zero radius allowed in the pullback comparison.

In `windows` a set of size $d$ need only have $L\le d\le 2L$ and the local energy bound. In `decay` time is measured in blocks of two shuffles. The variable `W` there corresponds to the expected sum of the rank and density potentials. These estimates have no dependence on a spectral comparison or shuffle preprint.

## Manuscript arguments

The passage from the Markov input to these finite hypotheses is in the text. This includes conditioning on exposed paths, simultaneous exchanges in a marked set of pairs, the Markov sign products, summing interval estimates, the random radius comparison, and choosing local windows. The conversion of mean energy to joint marginal estimates, the Fourier transfer to the full deck and the entropy and adjacency lower bounds are manuscript arguments. The [proof routes](paper_routes.tsv) concern the numbered statements.

The [checks](../checks/riffles.py) exhaust stable sorting on free subsets through deck size seven. They group heterogeneous shuffles by the full paths of the exposed labels and compare exact conditional energy loss with the local bound. Rational computations check reversal and the binomial law of the surviving adjacencies. Deterministic examples and a fixed random seed exercise sparse free positions and the alternating endpoint.

## Prior work and remaining question

[Jonasson and Morris, Theorem 2.1](https://doi.org/10.1214/ECP.v20-3682) give an upper bound of order $\log^4 n$ for this model. [Sellke, Shi and Wang, Section 1.2](https://arxiv.org/abs/2510.22783v1) distinguish Markov interleaving from their uniform conditional model. [Jiang, Definition 2.4 and Proposition 8.1](https://arxiv.org/abs/2611.02092v1) include an adjacency obstruction for the clumpy subfamily.

The conditional position approach and final representation argument use [Optimal-order mixing of the Thorp shuffle, Sections 3, 6 and 7](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Optimal-order-mixing-of-the-Thorp-shuffle-September-26-2026) and [From partial permutation information to Fourier bounds, Theorem 1.1](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/From-partial-permutation-information-to-Fourier-bounds-September-26-2026). The manuscript gives the representation argument using [Liebeck and Shalev, Theorem 2.6](https://doi.org/10.1016/S0021-8693%2803%2900515-5). The interval and density estimates address the stable Markov split.

The proposed logarithmic bound leaves the leading constant and cutoff open. The uniform result of [Bayer and Diaconis, Theorem 2](https://doi.org/10.1214/aoap/1177005705) shows that information and surviving adjacencies alone can miss the leading constant. One possible next step is to track signed comparisons of labels at small rank separations as the intervals thin. Priority for the logarithmic bound remains open to review.
