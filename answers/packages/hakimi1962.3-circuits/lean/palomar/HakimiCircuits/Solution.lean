module

public import HakimiCircuits.Main

public section

open Finset HakimiCircuits
open scoped Classical

namespace HakimiCircuitsChallenge

variable {V U P : Finset ℕ} {A B : Adj} {d σ τ : ℕ → ℕ}
variable {s t v i j x y k m h D : ℕ}

theorem score_iff (hd : ListData d V h D s) :
    (∃ A σ, Realizes A σ d V h D ∧ circuits A (insert h V) = k) ↔
    (∃ A σ, Fits A σ d V s ∧ score A σ d V = k) := by
  exact HakimiCircuits.score_iff hd

theorem hub_identity (hf : Fits A σ d V s) :
    score A σ d V + adjustment A V d σ = baseCost A V d + benefit A V d σ := by
  exact HakimiCircuits.hub_identity hf

theorem score_affine (hf : Fits A σ d V s) (hf' : Fits A τ d V s)
    (hi : i ∈ actors A V)
    (hs : ∀ j ∈ (actors A V).erase i, τ j = σ j) :
    score A τ d V + row A V i*d (τ i) + factor A V d σ i*d (σ i) =
    score A σ d V + row A V i*d (σ i) + factor A V d σ i*d (τ i) := by
  exact HakimiCircuits.score_affine hf hf' hi hs

theorem improve_one (up : Bool) (hf : Fits A σ d V s) (hp : Offers P V d s)
    (hi : i ∈ actors A V) (out : σ i ∉ P) :
    ∃ j ∈ V, j ∉ actors A V ∧ σ j ∈ P ∧ Fits A (σ ∘ swapAt i j) d V s ∧
      Improves up (score A σ d V) (score A (σ ∘ swapAt i j) d V) := by
  exact HakimiCircuits.improve_one up hf hp hi out

theorem offers_small (d : ℕ → ℕ) (V : Finset ℕ) (s : ℕ) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) := by
  exact HakimiCircuits.offers_small d V s

theorem threshold_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    (∃ A σ, Realizes A σ d V h D ∧ Improves up k (circuits A (insert h V))) ↔
    (∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧ Improves up k (score A σ d V)) := by
  exact HakimiCircuits.threshold_iff up hd hp

theorem optimal_iff (up : Bool) (hd : ListData d V h D s) (hp : Offers P V d s) :
    Optimal up A σ d V h D ↔
    Realizes A σ d V h D ∧
      ∀ B τ, Fits B τ d V s → Limited P B V τ →
        Improves up (score B τ d V) (score A σ d V) := by
  exact HakimiCircuits.optimal_iff up hd hp

theorem pool_tie (up : Bool) (hd : ListData d V h D s)
    (hp : Offers P V d s) (ho : Optimal up A σ d V h D) :
    ∃ τ, Fits A τ d V s ∧ Limited P A V τ ∧
      score A τ d V = circuits A (insert h V) := by
  exact HakimiCircuits.pool_tie up hd hp ho

theorem restricted_extrema (hd : ListData d V h D s) :
    ∃ P, Offers P V d s ∧ P.card ≤ 2*s*(s+2) ∧
      ∀ up : Bool, ∃ A σ, Fits A σ d V s ∧ Limited P A V σ ∧
        Optimal up (attach A V h (spare A V d σ)) σ d V h D := by
  exact HakimiCircuits.restricted_extrema hd

theorem marked_bound (V : Finset ℕ) (a b c : ℕ → ℕ)
    (ha : ∀ i ∈ V, a i ≤ c i)
    (hb : ∀ i ∈ V, 2*b i+a i ≤ 2*c i) :
    marked V a b ≤ V.prod c ∧
    2 * V.prod b + marked V a b ≤ 2 * V.prod c := by
  exact HakimiCircuits.marked_bound V a b c ha hb

theorem rounded_paths (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) :
    paths A V s t ^ 2 ≤ pathBound A V s t := by
  exact HakimiCircuits.rounded_paths hg hs ht hst

theorem peak_list (L : List ℕ) : L.prod ≤ peak L.sum ∧
    (9*L.prod > 8*peak L.sum → L.prod = peak L.sum) := by
  exact HakimiCircuits.peak_list L

theorem peak_partition (m : ℕ) :
    ∃ L : List ℕ, L.sum = m ∧ L.prod = peak m ∧ ∀ x ∈ L, 1 ≤ x := by
  exact HakimiCircuits.peak_partition m

theorem paths_peak (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V) :
    paths A V s t ≤ peak (mass A V) := by
  exact HakimiCircuits.paths_peak hg hs ht

theorem paths_two (hg : Undirected A) (hs : s ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x ≠ y) (hm : mass A V ≠ 1) :
    2*(paths A V s x + paths A V s y) ≤ 3*peak (mass A V) := by
  exact HakimiCircuits.paths_two hg hs hx hy hxy hm

theorem path_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 2 ≤ mass A V) :
    8 * paths A V s t ≤ 7 * peak (mass A V) ∨
      (Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
        9 * paths A V s t = 8 * peak (mass A V))) := by
  exact HakimiCircuits.path_band hg hs ht hm

theorem circuit_peak (hg : Undirected A) (V : Finset ℕ) :
    circuits A V + 2 ≤ 2 * peak (mass A V) := by
  exact HakimiCircuits.circuit_peak hg V

theorem degree_cap (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V)) :
    row A V v ≤ 11 := by
  exact HakimiCircuits.degree_cap hg top high

theorem large_pair (hg : Undirected A) (top : ∀ i ∈ V, i < v)
    (high : 8*peak (mass A (insert v V)) ≤ 9*circuits A (insert v V))
    (size : 5 ≤ mass A V) (lower : 3 ≤ row A V v) :
    ∃ i ∈ V, ∃ j ∈ V, i<j ∧ 0<A v i ∧ 0<A v j ∧
       2 * peak (mass A V) < (if row A V v ≤ 5 then 9 else 5) * paths A V i j := by
  exact HakimiCircuits.large_pair hg top high size lower

theorem run_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 10 ≤ mass A V)
    (high : 8 * peak (mass A V + 15) ≤ 9 * (15 + circuits A V + 243 * paths A V s t)) :
    Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
      9 * paths A V s t = 8 * peak (mass A V)) := by
  exact HakimiCircuits.run_band hg hs ht hm high

end HakimiCircuitsChallenge
