module

public import MatchingRatio.Volume

public section

open Finset

open MatchingRatio

namespace MatchingRatioChallenge

variable {V : Type*} [DecidableEq V] {G : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B H R S T : Finset V} {u v w x y z a c d e i j : V}

theorem amplify (g : Pairs G) (dis : Disjoint S T)
    (h : Half G S x a c u v) (k : Half G T y e d i j)
    (ed : ({c,d} : Finset V) ∈ G) (sep : Apart (G.erase {c,d}) S T) :
    count G (S ∪ T) = count G (core S x a c) * count G (core T y e d) ∧
    count G ((S ∪ T) \ {x,y}) =
      4 * count G (core S x a c \ {u,v}) * count G (core T y e d \ {i,j}) := by
  exact MatchingRatio.amplify g dis h k ed sep

theorem root_join (g : Pairs G) (dis : Disjoint S T) (odd : #S % 2 = 1)
    (us : u ∈ S) (vt : v ∈ T)
    (e : ({u,v} : Finset V) ∈ G) (sep : Apart (G.erase {u,v}) S T) :
    count G (S ∪ T) = count G (S.erase u) * count G (T.erase v) := by
  exact MatchingRatio.root_join g dis odd us vt e sep

theorem extend_roots (g : Pairs G) (dis : Disjoint S T) (xs : x ∉ S) (xt : x ∉ T)
    (sa : A ⊆ S) (tb : B ⊆ T) (adj : ∀ v ∈ A ∪ B, ({x,v} : Finset V) ∈ G) :
    2 * tips G S A * tips G T B ≤ tips G (insert x (S ∪ T)) (A ∪ B) := by
  exact MatchingRatio.extend_roots g dis xs xt sa tb adj

variable [Fintype V]

theorem join_lower (g : Pairs G) (dis : Disjoint S T) (all : S ∪ T = univ)
    (sa : A ⊆ S) (tb : B ⊆ T) :
    (tips G S A : ℝ) * tips G T B / count G univ ≤ near G (fun _ => 1) := by
  exact MatchingRatio.join_lower g dis all sa tb

theorem pair_ratio (G : Edges V) (x y : V) :
    C G (fun _ => 1) x y =
      (count G (univ \ {x,y}) : ℝ) / count G univ := by
  exact MatchingRatio.pair_ratio G x y

theorem pair_lower (G : Edges V) (ne : x ≠ y) :
    (count G (univ \ {x,y}) : ℝ) / count G univ ≤ near G (fun _ => 1) := by
  exact MatchingRatio.pair_lower G ne

theorem pair_bound (h : Model G b K) (v t : V) :
    C G b v t ≤ scale G K ^ Linear.degree #(levels G b) := by
  exact MatchingRatio.Model.pair_bound h v t

theorem ratio_bound (h : Model G b K) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #(levels G b) := by
  exact MatchingRatio.Model.ratio_bound h

theorem band_bound {I : Type*} [Fintype I] {idx : V → I} {w : I → ℝ} {L : ℝ}
    (h : Model G b K) (o : Bands G b idx w L) :
    near G b ≤ (Fintype.card V : ℝ)^2 * (scale G K * L^2) ^ Linear.degree (Fintype.card I) := by
  exact MatchingRatio.Model.band_bound h o

theorem orbit_bound (h : Model G b K) (o : Represents G b R univ) :
    near G b ≤ (Fintype.card V : ℝ)^2 * scale G K ^ Linear.degree #R := by
  exact MatchingRatio.Model.orbit_bound h o

theorem product_bound (h : Model G b K) (s : Split G H) (uh : u ∈ H) :
    height G b u ≤
      2 * ∏ t ∈ sideLevels G b H with t < height G b u, (1 + 4 * volume G b H t) := by
  exact MatchingRatio.Model.product_bound h s uh

theorem volume_sum (h : Model G b K) (s : Split G H) :
    ∑ t ∈ sideLevels G b H, volume G b H t = ∑ e ∈ G, b e := by
  exact MatchingRatio.Model.volume_sum h s

theorem bipartite (h : Model G b K) (s : Split G H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#(sideLevels G b H) - 1)) := by
  exact MatchingRatio.Model.bipartite h s

theorem side_orbits (h : Model G b K) (s : Split G H) (o : Represents G b R H) :
    near G b ≤ (#H : ℝ) * #Hᶜ * (2 * sideScale G K ^ (#R - 1)) := by
  exact MatchingRatio.Model.side_orbits h s o

end MatchingRatioChallenge
