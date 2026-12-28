module

public import BipartiteWalk.Words

public section
open Finset
open scoped Classical
open BipartiteWalk

namespace BipartiteWalkChallenge

theorem transport {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s) :
    Set.BijOn (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    Set.InvOn (back s x) (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    ∀ t ∈ inputs c s x, let o := advance c s x t
      t.1.1 o.1.2.2 = o.1.2.1 ∧ o.2.1.1 = close t.1.1 o.1.2.2 := by
  exact BipartiteWalk.transport hx

theorem multiplicity {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {e : Step V} (he : e ∈ moves c s x) {f : State V}
    (hf : f ∈ decorated c (insert e.2.2 s) e.2.2) :
    #((inputs c s x).filter fun t ↦
      let o := advance c s x t
      o.1 = e ∧ o.2.1 = f) = #(spare c s x e.1) := by
  exact BipartiteWalk.multiplicity hx he hf

theorem mass {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s) :
    let m := #(side c (c x))
    let n := degree c x
    let i := #(inside c s (c x))
    let j := #(inside c s (!c x))
    let D := m * n - i * j
    let w := fun k : Mode ↦ ∑ e ∈ moves c s x, if e.1 = k then #(spare c s x k) else 0
    #(draw c s x) = D ∧ w .direct = (n - j) * D ∧ w .via = i * j * (n - j) ∧
      w .same = j * n * (m - i) ∧ (∑ e ∈ moves c s x, #(spare c s x e.1)) = n * D := by
  exact BipartiteWalk.mass hx

theorem completion {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) :
    #(decorated c s x) = degree c x * ∏ y ∈ sᶜ, degree c y := by
  exact BipartiteWalk.completion hc hx

theorem exactKernel {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hc : ∀ b, (side c b).Nonempty)
    (hx : x ∈ s) {e : Step V} (he : e ∈ moves c s x) :
    let W := ∏ y ∈ sᶜ, degree c y
    0 < W ∧ 0 < #(draw c s x) ∧ #(inputs c s x) = W * degree c x * #(draw c s x) ∧
    #(decorated c (insert e.2.2 s) e.2.2) = W ∧
    #((inputs c s x).filter fun t ↦ (advance c s x t).1 = e) = W * #(spare c s x e.1) := by
  exact BipartiteWalk.exactKernel hc hx he

theorem endpoints {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool} (r : V) :
    decorated c {r} r = trees c r ×ˢ (side c (c r) ×ˢ side c (!c r)) ∧
    decorated c univ r = {id} ×ˢ ({r} ×ˢ side c (!c r)) := by
  exact BipartiteWalk.endpoints r

theorem enumeration {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    (hc : ∀ b, (side c b).Nonempty) (r : V) :
    Set.BijOn (encode c r) ↑(trees c r) ↑(words c r) ∧
      #(trees c r) = #(side c (c r)) ^ (degree c r - 1) * degree c r ^ (#(side c (c r)) - 1) := by
  exact BipartiteWalk.enumeration hc r

theorem firstStep (m n i j a b d : ℚ) (hn : 0 < n) (h : i*j < m*n) :
    let D := m*n - i*j
    (n*a = n-j ∧ m*n*b = i*j*(a+b) ∧ m*n*d = j*(m-i) + i*j*d) ↔
    (a = (n-j)*D/(n*D) ∧ b = i*j*(n-j)/(n*D) ∧ d = j*n*(m-i)/(n*D) ∧ a+b+d = 1) := by
  exact BipartiteWalk.firstStep m n i j a b d hn h

theorem transcript {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {l : List (Step V)} {f : State V} (h : Legal c s x l f) (w : (V → V) → ℕ) :
    flow c s x (fun g ↦ w g.1) l f = slots c s x l * w (rebuild l f.1) := by
  exact BipartiteWalk.transcript hx h w

end BipartiteWalkChallenge
