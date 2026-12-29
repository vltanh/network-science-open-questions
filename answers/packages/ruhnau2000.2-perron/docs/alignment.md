# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Broom/Challenge.lean) · [Solution](../lean/palomar/Broom/Solution.lean) · [Dependencies](paper_routes.tsv)

In namespace `Broom`, `Forest x p k m a s` is the inductive description of a forest attached to a parent of weight $p$. It records $k$ children of total weight $a$ and $m$ deeper vertices of total weight $s$. The constructor requires the local inequality at each attached vertex. The graph application sets $p=1$, $k=d$, $m=n-1-d$, $a=\lambda$ and $s=S-1-\lambda$.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `tree` | Both weight bounds by forest induction for a nonnegative subadditive profile satisfying the path recursions. |
| Lemma 2 | `merge` | Subadditivity from antitone increments and a zero initial value. |
| Lemma 3 | `costs` | First layer and deeper mass for antitone gain increments and a subadditive minorant of the path tail. |
| Lemma 4 | `slope` | Positive derivative from the displayed scalar inequalities with $z=q^j$ and $\ell=j+1$. |
| Lemma 5 | `limitCost` | Exact identity in the variable $q$. |

The minorant in Lemma 3 is either $r_2 h_i$ or $r_{i+1}h_i$. The first layer uses $r_1=1/x$. The profile properties, the choices of minorant, strictness and equality cases, reduction from graphs, walk series, analytic estimates, optimization and the extremal theorem are manuscript arguments. The route audit covers the numbered lemmas. The finite comparisons run separately in [Python](../checks/compare.py).
