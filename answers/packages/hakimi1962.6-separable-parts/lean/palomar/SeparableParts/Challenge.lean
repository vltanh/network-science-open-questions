module

public import Mathlib.Algebra.GCDMonoid.Multiset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Replicate

@[expose] public section

open scoped Classical

namespace SeparableParts

open Multiset

def Divides (g : ℕ) (s : Multiset ℕ) : Prop := ∀ x ∈ s, g ∣ x

def Blocked (s : Multiset ℕ) : Prop :=
  ∃ a p i j : ℕ, 0 < a ∧ 0 < p ∧ 0 < i ∧ 0 < j ∧
    s = (p+i*a) ::ₘ (p+j*a) ::ₘ replicate (i+j) a

def Positive (s : Multiset ℕ) : Prop := ∀ z ∈ s, 0 < z

def Balanced (s : Multiset ℕ) : Prop :=
  ∃ u v : Multiset ℕ, s = u+v ∧ u.sum = v.sum

structure Block (s : Multiset ℕ) : Prop where
  order : 2 ≤ s.card
  positive : Positive s
  even : 2 ∣ s.sum
  minimum : 3 ≤ s.card → ∀ z ∈ s, 2 ≤ z
  maximum : ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum + 4

inductive Parts : ℕ → ℕ → Multiset ℕ → Prop
  | empty : Parts 0 0 0
  | isolated {b c : ℕ} {s t : Multiset ℕ}
      (block : Block s) (rest : Parts b c t) : Parts (b+1) (c+1) (s+t)
  | attach {b c x y : ℕ} {s t : Multiset ℕ}
      (block : Block (x ::ₘ s)) (rest : Parts b c (y ::ₘ t)) :
      Parts (b+1) c ((x+y) ::ₘ (s+t))

def RootBound (s : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum + 2*b + 2

def LeafBound (s : Multiset ℕ) : ℕ :=
  (s.count 1 + 1)/2 + if s.count 1 + 2 ≤ s.card then 1 else 0

structure Degrees (s : Multiset ℕ) (m D : ℕ) : Prop where
  order : 2 ≤ s.card
  positive : Positive s
  total : s.sum = 2*m
  top : D ∈ s
  dominates : ∀ z ∈ s, z ≤ D
  bound : D ≤ m

def leastCount (s : Multiset ℕ) (m D : ℕ) : ℕ :=
  max (s.card + D - (m+1)) (LeafBound s)

def leastConnected (s : Multiset ℕ) (m D : ℕ) : ℕ :=
  if m+1 = s.card then s.card-1 else max (s.card + D - (m+1)) (s.count 1 + 1)

def AtRank (s : Multiset ℕ) : Prop := Balanced s ∧ 2*s.card-2 ≤ s.sum/s.gcd

noncomputable def mostCount (s : Multiset ℕ) (m : ℕ) : ℕ :=
  if m+1 < s.card then m else
  if AtRank s then s.card-1 else
  if 2*s.card ≤ s.sum/s.gcd+4 then s.card-2 else
  if s.gcd = 2 then m/2 else s.card-3

noncomputable def mostConnected (s : Multiset ℕ) (m : ℕ) : ℕ :=
  if AtRank s then s.card-1 else
  if 2*s.card ≤ s.sum/s.gcd+3 then s.card-2 else
  if s.gcd = 2 then m+1-s.card else s.card-3

def Twos (s : Multiset ℕ) : Prop := ∀ z ∈ s, z = 2

def Profile (x y b : ℕ) : Prop :=
  (∃ p i j, 2 ≤ p ∧ x = p+2*i ∧ y = p+2*j ∧ b = i+j+1) ∨
  (∃ i j, x = 1+2*i ∧ y = 1+2*j ∧ i+j+1 ≤ b)

def ParityTest (s : Multiset ℕ) (b : ℕ) : Prop :=
  Divides 2 s → 2*(s.card+b) ≤ s.sum+2 ∧ 2*(s.card+b) ≠ s.sum

def PairCheck (s : Multiset ℕ) (b : ℕ) : Prop :=
  ∀ x y t, s = x ::ₘ y ::ₘ t → 2 ≤ x → 2 ≤ y → Twos t → Profile x y b

structure Window (s : Multiset ℕ) (b : ℕ) : Prop where
  positive : Positive s
  even : 2 ∣ s.sum
  rank : b+3 ≤ s.card
  size : 2*s.card ≤ s.sum
  leaves : s.count 1+1 ≤ b
  roots : RootBound s b

structure Eligible (s : Multiset ℕ) (b : ℕ) : Prop extends Window s b where
  parity : ParityTest s b
  pairs : PairCheck s b
  two : b=2 → (∀ z ∈ s, z ≤ 3) → 1 ∈ s
  three : b=3 → (∀ z ∈ s, z=1 ∨ z=3) → s.count 1 ≠ 1
  four : b=4 → ¬∀ z ∈ s, z=3

def ConnectedTest (s : Multiset ℕ) (m D b : ℕ) : Prop :=
  (b+1 = s.card ∧ AtRank s) ∨
  (b+2 = s.card ∧ D < m ∧ 2*s.card ≤ s.sum/s.gcd+3 ∧
     s.sum/s.gcd ≠ 2*s.card-2 ∧ ¬Blocked s) ∨ Eligible s b

def HubRanges (x y k b : ℕ) : Prop :=
  (∃ i, i ≤ (x-2)/2 ∧ (y-x)/2+2*i ≤ k ∧ b=1+(y-x)/2+2*i) ∨
    (x%2=1 ∧ (x+y)/2 ≤ b ∧ b ≤ k+1)

def tags (B : ℕ) : List ℕ → Multiset ℕ :=
  List.rec 0 (fun x xs t => B*3^xs.length ::ₘ (B*3^xs.length+x) ::ₘ t)

def raiseBy (A C x : ℕ) : ℕ := A + C*x

def scale (s : Multiset ℕ) : ℕ :=
  2 * (s.map (fun x => (s.map (fun y => max 1 (x-y))).prod)).prod

def base (s : Multiset ℕ) (R : ℕ) : ℕ :=
  1 + scale s * (R*s.sum+s.sum+s.card+4)

def spread (s : Multiset ℕ) (R : ℕ) : Multiset ℕ :=
  s.map (raiseBy (base s R) (scale s))

def encoding (xs : List ℕ) (R : ℕ) : Multiset ℕ :=
  spread (tags (xs.sum+1) xs) R

inductive Frequencies : List ℕ → Multiset ℕ → Prop
  | empty : Frequencies [] 0
  | next {h : List ℕ} {s : Multiset ℕ} {u x : ℕ}
      (hu : 0 < u) (hx : x ∉ s) (t : Frequencies h s) :
      Frequencies (u :: h) (replicate u x + s)

def weight : List ℕ → ℕ := List.rec 0 (fun u h w => u+h.sum+w)

def Sorted (h : List ℕ) : Prop :=
  (∀ u ∈ h, 0 < u) ∧ h.Pairwise (· ≥ ·)

namespace Graph

open Finset

abbrev Adj := ℕ → ℕ → ℕ

structure Undirected (A : Adj) : Prop where
  symm : ∀ x y, A x y = A y x
  diag : ∀ x, A x x = 0

def seq (V : Finset ℕ) (d : ℕ → ℕ) : Multiset ℕ := V.val.map d

def row (A : Adj) (V : Finset ℕ) (x : ℕ) : ℕ := ∑ y ∈ V, A x y

def Closed (A : Adj) (V U : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, 0 < A x y → y ∈ U

def Connected (A : Adj) (V : Finset ℕ) : Prop :=
  ∀ U ⊆ V, U.Nonempty → Closed A V U → U = V

structure Nonseparable (A : Adj) (V : Finset ℕ) : Prop where
  order : 2 ≤ V.card
  whole : Connected A V
  delete : ∀ x ∈ V, Connected A (V.erase x)

def Separate (A : Adj) (U V : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, A x y = 0

inductive Division (A : Adj) : Finset ℕ → ℕ → ℕ → Prop
  | empty : Division A ∅ 0 0
  | isolated {U V : Finset ℕ} {b c : ℕ} (hd : Disjoint U V)
      (hs : Separate A U V) (hl : Nonseparable A U) (hr : Division A V b c) :
      Division A (U ∪ V) (b+1) (c+1)
  | attach {U V : Finset ℕ} {b c r : ℕ} (hd : Disjoint U V) (hu : r ∉ U) (hv : r ∉ V)
      (hs : Separate A U V) (hl : Nonseparable A (insert r U))
      (hr : Division A (insert r V) b c) : Division A (insert r (U ∪ V)) (b+1) c

noncomputable def shores (A : Adj) (V : Finset ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter (Closed A V)

noncomputable def components (A : Adj) (V : Finset ℕ) : ℕ := (shores A V).card.log2

noncomputable def blocks (A : Adj) (V : Finset ℕ) : ℕ :=
  (∑ x ∈ V, components A (V.erase x)) + components A V - components A V*V.card

end Graph

open Graph

def Realizes (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) : Prop :=
  Undirected A ∧ ∀ z ∈ V, row A V z = d z

def Achievable (V : Finset ℕ) (d : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ A, Realizes A V d ∧ blocks A V = b

def ConnectedCount (V : Finset ℕ) (d : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ A, Realizes A V d ∧ Connected A V ∧ blocks A V = b

def Protects (h : List ℕ) : Prop :=
  ∀ (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ), Degrees (seq V d) m D →
    Frequencies h (seq V d) → ∀ l b u, ConnectedCount V d l → ConnectedCount V d u →
      l ≤ b → b ≤ u → ConnectedCount V d b

end SeparableParts

open SeparableParts SeparableParts.Graph

namespace SeparablePartsChallenge

variable {V : Finset ℕ} {A : Adj} {d : ℕ → ℕ} {b c m D l u x y k : ℕ}

theorem realizes_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d) ↔ ∃ m, (∑ z ∈ V, d z) = 2*m ∧ ∀ z ∈ V, d z ≤ m := by sorry

theorem one_block_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d ∧ Nonseparable A V) ↔ Block (seq V d) := by sorry

theorem connected_exists (h : Degrees (seq V d) m D) :
    (∃ A, Realizes A V d ∧ Connected A V) ↔ V.card ≤ m+1 := by sorry

theorem decomposition_counts (ha : Undirected A) (hp : ∀ z ∈ V, 0 < row A V z) :
    Division A V (blocks A V) (components A V) ∧
      ∀ b c, Division A V b c → blocks A V=b ∧ components A V=c := by sorry

theorem graph_parts (hp : Positive (seq V d)) (b c : ℕ) :
    (∃ A, Realizes A V d ∧ blocks A V=b ∧ components A V=c) ↔
      Parts b c (seq V d) := by sorry

theorem graph_extrema (h : Degrees (seq V d) m D) :
    IsLeast {b | Achievable V d b} (leastCount (seq V d) m D) ∧
      IsGreatest {b | Achievable V d b} (mostCount (seq V d) m) := by sorry

theorem graph_interval (h : Degrees (seq V d) m D) (b : ℕ) :
    Achievable V d b ↔
      leastCount (seq V d) m D ≤ b ∧ b ≤ mostCount (seq V d) m := by sorry

theorem connected_extrema (h : Degrees (seq V d) m D) (hm : V.card ≤ m+1) :
    IsLeast {b | ConnectedCount V d b} (leastConnected (seq V d) m D) ∧
      IsGreatest {b | ConnectedCount V d b} (mostConnected (seq V d) m) := by sorry

theorem graph_gaps (h : Degrees (seq V d) m D)
    (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b+1 ≤ u) :
    ConnectedCount V d b ∨ ConnectedCount V d (b+1) := by sorry

theorem graph_tree (h : Degrees (seq V d) m D) :
    (Achievable V d (V.card-1) ↔ AtRank (seq V d)) ∧
      (ConnectedCount V d (V.card-1) ↔ AtRank (seq V d)) := by sorry

theorem graph_near_rank (h : Degrees (seq V d) m D) :
    Achievable V d (V.card-2) ↔ D < m ∧ 2*V.card ≤ (seq V d).sum/(seq V d).gcd+4 := by sorry

theorem connected_near_rank (h : Degrees (seq V d) m D) :
    ConnectedCount V d (V.card-2) ↔ D < m ∧
      2*V.card ≤ (seq V d).sum/(seq V d).gcd+3 ∧
      (seq V d).sum/(seq V d).gcd ≠ 2*V.card-2 ∧ ¬Blocked (seq V d) := by sorry

theorem graph_lower (h : Degrees (seq V d) m D) (hb : b+3 ≤ V.card) :
    Achievable V d b ↔ leastCount (seq V d) m D ≤ b ∧ b ≤ m ∧
      (Divides 2 (seq V d) → 2*b ≤ m) := by sorry

theorem graph_connected (h : Degrees (seq V d) m D) (b : ℕ) :
    ConnectedCount V d b ↔ ConnectedTest (seq V d) m D b := by sorry

theorem graph_hubs (h : Degrees (seq V d) m D)
    (ht : seq V d = x ::ₘ y ::ₘ Multiset.replicate k 2)
    (hx : 2 ≤ x) (hy : x ≤ y) (b : ℕ) :
    ConnectedCount V d b ↔ HubRanges x y k b := by sorry

theorem graph_alternating (h : Degrees (seq V d) m D)
    (ht : seq V d = (2*k+2) ::ₘ (2*k+2) ::ₘ Multiset.replicate (2*k) 2)
    (b : ℕ) :
    ConnectedCount V d b ↔ b%2=1 ∧ b ≤ 2*k+1 := by sorry

theorem graph_profiles (h : List ℕ) (hs : Sorted h) (hn : 5 ≤ h.sum) :
    Protects h ↔ 2*h.sum ≤ weight h+1 ∨ (h.length=1 ∧ h.sum%2=1) := by sorry

theorem graph_cap (h : Degrees (seq V d) m D) (hn : 5 ≤ V.card)
    (hm : ∀ z, 3*(seq V d).count z ≤ V.card+1)
    (l b u : ℕ) (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b ≤ u) : ConnectedCount V d b := by sorry

theorem partition_reduction (xs : List ℕ) (R : ℕ)
    (hk : 2 ≤ xs.length) (hp : ∀ x ∈ xs, 0 < x) :
    let s := encoding xs R
    s.card = 2*xs.length ∧ s.Nodup ∧
    (∀ x ∈ s, x%2=1) ∧
    (∀ x ∈ s, ∀ y ∈ s, R*x ≤ (R+1)*y ∧ (x ≠ y → x.Coprime y)) ∧
    (∀ b, 1 ≤ b → b+2 ≤ s.card → ConnectedCount s.toFinset id b) ∧
    (Achievable s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) ∧
    (ConnectedCount s.toFinset id (s.card-1) ↔ Balanced (xs : Multiset ℕ)) := by sorry

end SeparablePartsChallenge
