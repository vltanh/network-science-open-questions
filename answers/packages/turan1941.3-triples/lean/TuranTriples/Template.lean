module

public import TuranTriples.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace TuranTriples

open Finset
open scoped BigOperators

abbrev Rule (X : Type) := X → X → X → Bool

variable {X Y : Type} {n : ℕ}

/-- Symmetry of an unordered edge rule. -/
structure Symm (e : Rule X) : Prop where
  left (x y z : X) : e x y z = e y x z
  right (x y z : X) : e x y z = e x z y

def Avoids (e : Rule X) (f : Fin n → X) (t : Finset (Fin n)) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, ∀ k ∈ t, i ≠ j → i ≠ k → j ≠ k → e (f i) (f j) (f k) = false

/-- A bound on the independence number allowing identical labels. -/
def Capacity (e : Rule X) (m : ℕ) : Prop :=
  ∀ {n : ℕ} (f : Fin n → X) (t : Finset (Fin n)), Avoids e f t → #t ≤ m

def bit (b : Bool) : ℚ := if b then 1 else 0

def density [Fintype X] (e : Rule X) : ℚ :=
  𝔼 x : X, 𝔼 y : X, 𝔼 z : X, bit (e x y z)

/-- Triple probability scaled by the cube of the independent-set bound. -/
def Block (m : ℕ) (d : ℚ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (e : Rule X),
    Symm e ∧ Capacity e m ∧ (m : ℚ)^3 * density e = d


/-- Exchange the label at a given vertex with an independent extra label. -/
def exchange (i : Fin n) (u : X × (Fin n → X)) : X × (Fin n → X) :=
  (u.2 i, Function.update u.2 i u.1)

theorem exchange_twice (i : Fin n) : Function.Involutive (exchange (X := X) i) := by
  rintro ⟨x, f⟩
  simp [exchange, Function.update_idem]

variable [Fintype X] [Nonempty X]

theorem resample (i : Fin n) (g : (Fin n → X) → ℚ) :
    (𝔼 f, g f) = 𝔼 x : X, 𝔼 f, g (Function.update f i x) := by
  let T := X × (Fin n → X)
  calc
    _ = 𝔼 u : T, g u.2 := by
      rw [← univ_product_univ, expect_product]
      exact (Fintype.expect_const _).symm
    _ = 𝔼 u : T, g (exchange i u).2 :=
      Fintype.expect_equiv ((exchange_twice i).toPerm _) _ _ fun u => by
        change g u.2 = g (exchange i (exchange i u)).2
        rw [exchange_twice]
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      rfl

theorem triple_mean (e : Rule X) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (𝔼 f : Fin n → X, bit (e (f i) (f j) (f k))) = density e := by
  rw [resample i]
  apply expect_congr rfl
  intro x _
  simp only [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hik.symm]
  rw [resample j]
  apply expect_congr rfl
  intro y _
  simp only [Function.update_self, Function.update_of_ne hjk.symm]
  rw [resample k]
  simp only [Function.update_self, Fintype.expect_const]


section Cases
omit [Fintype X] [Nonempty X]
variable {e : Rule X} {f : Fin n → X}

def Hit (e : Rule X) (f : Fin n → X) (s : Finset (Fin n)) : Prop :=
  ∃ i j k, s = {i,j,k} ∧ e (f i) (f j) (f k)

theorem hit_iff (he : Symm e) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Hit e f {i,j,k} ↔ e (f i) (f j) (f k) := by
  constructor
  · rintro ⟨x,y,z,ht,h⟩
    have hi : i ∈ ({x,y,z} : Finset (Fin n)) := ht ▸ mem_insert_self _ _
    have hj : j ∈ ({x,y,z} : Finset (Fin n)) := ht ▸ by simp
    have hk : k ∈ ({x,y,z} : Finset (Fin n)) := ht ▸ by simp
    simp only [mem_insert, mem_singleton] at hi hj hk
    have h₁ := he.left (f x) (f y) (f z)
    have h₂ := he.right (f x) (f y) (f z)
    have h₃ := he.left (f x) (f z) (f y)
    have h₄ := he.right (f y) (f x) (f z)
    have h₅ := he.left (f y) (f z) (f x)
    grind
  · exact fun h => ⟨i,j,k,rfl,h⟩

noncomputable def sample (e : Rule X) (f : Fin n → X) :=
  open Classical in (univ.powersetCard 3).filter (Hit e f)

theorem sample_covers {m : ℕ} (hc : Capacity e m) (f : Fin n → X)
    (t : Finset (Fin n)) (ht : #t = m+1) : ∃ s ∈ sample e f, s ⊆ t := by
  classical
  by_contra h
  have ha : Avoids e f t := by
    intro i hi j hj k hk hij hik hjk
    apply Bool.eq_false_iff.mpr
    intro hb
    apply h
    refine ⟨{i,j,k}, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩⟩, ⟨i,j,k,rfl,hb⟩⟩, ?_⟩
    exact insert_subset_iff.mpr ⟨hi,insert_subset_iff.mpr ⟨hj,singleton_subset_iff.mpr hk⟩⟩
  have hm := hc f t ha
  omega


end Cases

theorem sample_mean {e : Rule X} (he : Symm e) :
    (𝔼 f : Fin n → X, (#(sample e f) : ℚ)) = density e * n.choose 3 := by
  classical
  simp only [sample, ← sum_boole, expect_sum_comm]
  calc
    _ = ∑ _s ∈ (univ : Finset (Fin n)).powersetCard 3, density e := by
      refine sum_congr rfl ?_
      intro s hs
      obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp (mem_powersetCard.mp hs).2
      simp only [hit_iff he hij hik hjk]
      exact triple_mean e hij hik hjk
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, mul_comm]

theorem Block.bound {m : ℕ} {d p : ℚ} (hb : Block m d) (n : ℕ)
    (hm : 0 < m) (hp : d ≤ (m : ℚ)^3 * p) : Bound n (m+1) p := by
  classical
  obtain ⟨X, ft, ne, e, he, hc, hd⟩ := hb
  have h : density e ≤ p := by
    rw [← hd] at hp
    exact le_of_mul_le_mul_left hp (by positivity)
  obtain ⟨f, _, hf⟩ := exists_le_of_expect_le univ_nonempty (sample_mean (n := n) he).le
  refine ⟨sample e f, ?_, sample_covers hc f, hf.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩
  exact fun _ hs => (mem_powersetCard.mp (mem_filter.mp hs).1).2

end TuranTriples
