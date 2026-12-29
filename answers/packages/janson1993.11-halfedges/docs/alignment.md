# Half derivatives and the kernel recurrence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/EdgeLift/Challenge.lean) · [Solution](../lean/palomar/EdgeLift/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `EdgeLiftChallenge` for statements and `EdgeLift` for proofs. `block` is $B$, `basis` is $F(t/4)$ and `polyVal v d` is $P_d((v+d)/2)$. The formal power series use real coefficients. The argument `n` of `lift` is twice the power of $x$. The operator `half` applies the Caputo power rule to those coefficients. The index `m` of `opened` is the ordinary edge count.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `insertSlot` | Differentiate the degree-restricted series to expose a new slot. |
| Lemma 2 | `normalize` | Remove the leading cubic monomial and recover the excess polynomial. |
| Theorem 3 | `halfStep` | Express the half step at positive deficiency by the normalized recurrence. |
| Theorem 4 | `shifted` | Iterate the Caputo rule with the exact gamma factors. |
| Theorem 5 | `equation` | Prove the fractional equation on nonnegative half powers. |
| Theorem 6 | `uniqueLift` | The constant terms and equation determine the lifted series. |
| Theorem 7 | `square` | The missing negative half power vanishes and the square is differentiation. |
| Theorem 8 | `exposed` | Integer powers after edge rescaling give the compensated open weights. |
| Theorem 9 | `endpoint` | The next end permits a new triple containing two previously free ends. |
| Theorem 10 | `splice` | Pairing free ends distinguishes an oriented edge. |

In the declarations for positive $v$ or $d$, the corresponding natural index is written as a successor. The vanishing term in the endpoint recurrence at $m=0$ is explicit. Other negative indices occur only with a zero multiplier, so truncated subtraction gives the same identities.

The comparator covers the numbered coefficient statements. The analytic interpretation of the Caputo rule, the half-line integral, the recovery formula from even powers, the counting interpretation and the substitution of trees are manuscript arguments. Polynomial continuation outside nonnegative indices and the obstructions in the vertex variable are outside Lean. The exact examples are checked separately.
