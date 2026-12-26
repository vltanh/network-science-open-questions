module

public import RamseyScan.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace RamseyScan

open Finset Filter Real

variable {α : Type}

/-- A weighted finite event and simultaneous avoidance of indexed events. -/
def mass (w : α → ℝ) (A : Finset α) : ℝ := ∑ x ∈ A, w x

def clear {ι : Type} [Fintype α] [DecidableEq α] (E : ι → Finset α)
    (S : Finset ι) : Finset α :=
  univ.filter fun x => ∀ i ∈ S, x ∉ E i

/-- Independence requirements at a node and a neighbouring pair of nodes. -/
def LocalLaw {ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (w : α → ℝ) (E : ι → Finset α) (N : ι → Finset ι) : Prop :=
  (∀ i, i ∉ N i) ∧
  (∀ i S, i ∉ S → Disjoint S (N i) →
    mass w (E i ∩ clear E S) = mass w (E i) * mass w (clear E S)) ∧
  (∀ i, ∀ j ∈ N i, ∀ S, i ∉ S → j ∉ S → Disjoint S (N i ∪ N j) →
    mass w (E i ∩ E j ∩ clear E S) = mass w (E i ∩ E j) * mass w (clear E S))

/-- Probability generating function for a Poisson variable of mean λ. -/
def pgf (μ z : ℝ) : ℝ :=
  ∑' r : ℕ, (exp (-μ) * μ^r / r.factorial) * z^r

/-- A list of vertex sets, tracking the vertices exposed so far. -/
def oldVertices [DecidableEq α] (A : Finset α) : List (Finset α) → ℕ
  | [] => 0
  | B :: tail => #(A ∩ B) + oldVertices (A ∪ B) tail

/-- A finite sample consists of colours, time intervals and a permutation. -/
abbrev Sample (α : Type) := (α → Bool) × (α → Fin 3) × Equiv.Perm α

def stride (α : Type) [Fintype α] : ℕ := Fintype.card α + 1

/-- A bucket for each of the early, late and unvisited intervals, with a random order. -/
def clock [Fintype α] (ω : Sample α) (v : α) : ℕ :=
  (ω.2.1 v).val * stride α + ((Fintype.equivFin α) (ω.2.2 v)).val

def markWeight [Fintype α] (p e l : ℝ) (ω : Sample α) : ℝ :=
  (∏ v : α, if ω.1 v then p else 1-p) *
  ∏ v : α, if ω.2.1 v = 0 then e else if ω.2.1 v = 1 then l else 1-e-l

/-- Pair variables are unordered two-element sets. -/
abbrev Pair (n : ℕ) := ↥((univ : Finset (Fin n)).powersetCard 2)

def pairs {n : ℕ} (U : Finset (Fin n)) : Finset (Pair n) :=
  univ.filter fun e => e.val ⊆ U

def order (k a : ℕ) (i : Bool) : ℕ := if i then k+a else k

def target (n k a : ℕ) : Family (Pair n) :=
  fun i => (univ.powersetCard (order k a i)).image pairs

def Avoids (n k a : ℕ) : Prop :=
  ∃ x : Pair n → Bool, ∀ i, ∀ F ∈ target n k a i, ¬ Mono x i F

def possible {n : ℕ} (k a : ℕ) (ω : Sample (Pair n)) (i : Bool)
    (U : Finset (Fin n)) : Prop :=
  #U = order k a i ∧ ∀ v ∈ pairs U, 2 * stride (Pair n) ≤ clock ω v → ω.1 v = i

/-- The geometric event in the counting argument. -/
def Regular {n : ℕ} (k a L₀ L r : ℕ) (ω : Sample (Pair n)) : Prop :=
  (∀ i, ∀ F ∈ target n k a i,
    #F < 2 * #(F.filter fun v => 2 * stride (Pair n) ≤ clock ω v)) ∧
  (∀ i U, possible k a ω i U → ∀ j V, possible k a ω j V →
    #(U ∩ V) ≤ L₀ ∨ (i = j ∧ #(U \ V) ≤ L₀ ∧ #(V \ U) ≤ L₀)) ∧
  (∀ i U, possible k a ω i U →
    ∃ S : Finset (Fin n), U ⊆ S ∧ #S ≤ order k a i + L ∧
      ∀ V, possible k a ω i V → #(U \ V) ≤ L₀ → V ⊆ S) ∧
  ∀ i U, possible k a ω i U →
    ∀ S : Finset (Fin n), U ⊆ S → #S ≤ order k a i + L →
      #((pairs S).filter fun v => clock ω v < stride (Pair n)) ≤ r

/-- The count is one outside the regularity event. Inside it, sum all candidate
fragments passing the tests, with no late decisions used in the tests. -/
def count {n : ℕ} (k a h L₀ L r : ℕ) (ω : Sample (Pair n)) : ℕ := by
  classical
  exact if Regular k a L₀ L r ω then
    #((univ : Finset (Bool × Fragment (Pair n))).filter fun b =>
      Tests (target n k a) ω.1 (clock ω) (stride (Pair n)) (2 * stride (Pair n)) h b.1
        (scan (target n k a) ω.1 (clock ω) (stride (Pair n))) b.2)
  else 1

def average (n k a h L₀ L r : ℕ) (p e l : ℝ) : ℝ :=
  (∑ ω : Sample (Pair n), markWeight p e l ω * count k a h L₀ L r ω) /
    ∑ ω : Sample (Pair n), markWeight p e l ω

/-- Node contributions with a factor of two per nonroot node. -/
def next (D σ ξ T Q : ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2*D * ∫ t in T..T+Q*k, (exp (-σ*t) + exp (-ξ*k)) * exp ((t-T)*p.2),
   2*D * (exp p.1 - 1 + exp (-ξ*k)))

def series (D σ ξ T Q : ℝ) (k j : ℕ) : ℝ × ℝ :=
  (next D σ ξ T Q k)^[j] (0,0)

/-- Final and truncated root contributions, evaluated with a depth cap of twice h. -/
def rootTerms (D σ ξ T Q : ℝ) (k h : ℕ) : ℝ :=
  let p := series D σ ξ T Q k (2*h)
  let P := T+Q*k
  exp (-σ*P) * exp (Q*k*p.2) +
    (2 / (2:ℝ)^h) * exp (2*P) * (exp (Q*k*p.2) + exp p.1)

def size (a k : ℕ) (C : ℝ) : ℕ :=
  ⌊Real.sqrt 2 / exp 1 * (2:ℝ)^(((k:ℝ)+a/2)/2) *
    ((k:ℝ) + Real.log k / 2 + C)⌋₊

def bias (a k : ℕ) : ℝ :=
  let K := (k : ℝ) + a/2
  (1 + (a/2 * Real.log 2 + a/K)/(K+1))/2

def pairCount (k : ℕ) : ℝ := (k:ℝ) * (k-1)/2

/-- The finite enumeration estimate. The left side counts candidate fragments on
the explicit product space. The right side contains the tree sum and an error. -/
def Enumeration (a : ℕ) (C D σ : ℝ) : Prop :=
  ∀ (Q : ℝ) (H : ℕ), 0 < Q → 2 < σ*Q/2 → 2+3*Q < H * Real.log 2 →
    ∃ ξ > (0:ℝ), ∀ T > (0:ℝ), ∃ (L₀ L : ℕ) (A B : ℝ) (δ : ℕ → ℝ),
      0 < A ∧ 0 < B ∧ Tendsto δ atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop,
        average (size a k C) k a (H*k) L₀ L ⌈A*k/Real.log k⌉₊
          (bias a k) (T/pairCount k) (Q*k/pairCount k) ≤
          δ k + B * exp (2*k) * rootTerms D σ ξ T Q k (H*k)

end RamseyScan
end
