module

public import HakimiCircuits.Hub

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

def actors (A : Adj) (V : Finset ℕ) :=
  V.filter (fun i => 0 < row A V i)

def quadratic (p : Adj) (W : Finset ℕ) (w : ℕ → ℕ) :=
  ∑ i ∈ W, ∑ j ∈ W, p i j * w i * w j

def linear (p : Adj) (W : Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  ∑ j ∈ W, (p i j + p j i) * w j

def adjustment (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) :=
  ∑ i ∈ actors A V, row A V i * d (σ i)

def baseCost (A : Adj) (V : Finset ℕ) (d : ℕ → ℕ) :=
  circuits A V + ∑ i ∈ V, (digon (d i) + digon (row A V i + 1))

def benefit (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) :=
  quadratic (ordered A V) (actors A V) (spare A V d σ)

def factor (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) (i : ℕ) :=
  linear (ordered A V) ((actors A V).erase i) (spare A V d σ) i

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

theorem inactive (hi : i ∈ V) (hh : i ∉ actors A V) :
    row A V i = 0 := by
  by_contra hz
  exact hh (mem_filter.mpr ⟨hi,Nat.one_le_iff_ne_zero.mpr hz⟩)

theorem ordered_zero (hg : Undirected A) (hi : i ∈ V) (hj : j ∈ V)
    (hz : i ∉ actors A V ∨ j ∉ actors A V) : ordered A V i j = 0 := by
  unfold ordered
  by_cases h : i < j
  · rw [ite_eq_left h]
    rcases hz with h₁ | h₂
    · exact paths_zero hi h.ne (inactive hi h₁)
    · rw [paths_reverse hg hi hj]
      exact paths_zero hj h.ne.symm (inactive hj h₂)
  · simp [h]

theorem quadratic_actors (hg : Undirected A) (V : Finset ℕ) (w : ℕ → ℕ) :
    quadratic (ordered A V) (actors A V) w = quadratic (ordered A V) V w := by
  have hs : actors A V ⊆ V := filter_subset _ _
  unfold quadratic
  rw [sum_subset hs]
  · apply sum_congr rfl
    intro i hi
    apply sum_subset hs
    intro j hj hh
    rw [ordered_zero hg hi hj (.inr hh),zero_mul,zero_mul]
  · intro i hi hh
    apply sum_eq_zero
    intro j hj
    rw [ordered_zero hg hi (hs hj) (.inl hh),zero_mul,zero_mul]

theorem hub_identity (hf : Fits A σ d V s) :
    score A σ d V + adjustment A V d σ = baseCost A V d + benefit A V d σ := by
  have hs : actors A V ⊆ V := filter_subset _ _
  have hh : adjustment A V d σ = ∑ i ∈ V, row A V i * d (σ i) := by
    apply sum_subset hs
    intro i hi hh
    rw [inactive hi hh,zero_mul]
  have hb : (∑ i ∈ V, digon (spare A V d σ i)) + adjustment A V d σ =
      ∑ i ∈ V, (digon (d i) + digon (row A V i + 1)) := by
    rw [hh,sum_add_distrib,← hf.labels.sum (fun i => digon (d i)),← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have he := digon_balance (spare A V d σ i) (row A V i)
    rw [show spare A V d σ i + row A V i = d (σ i) from
       Nat.sub_add_cancel (hf.cap i hi)] at he
    exact he
  unfold score around baseCost benefit
  rw [quadratic_actors hf.graph,← hb]
  unfold quadratic
  omega

theorem quadratic_split (p : Adj) (w : ℕ → ℕ) (hi : i ∈ V) (hd : p i i = 0) :
    quadratic p V w = quadratic p (V.erase i) w +
      linear p (V.erase i) w i * w i := by
  unfold quadratic
  rw [← sum_erase_add V _ hi,← sum_erase_add V (fun j => p i j * w i * w j) hi,hd,
    zero_mul,zero_mul,add_zero]
  have hc : ∀ a ∈ V.erase i, (∑ j ∈ V, p a j * w a * w j) =
      (∑ j ∈ V.erase i, p a j * w a * w j) + p a i * w a * w i :=
    fun a _ => (sum_erase_add V (fun j => p a j * w a * w j) hi).symm
  rw [sum_congr rfl hc,sum_add_distrib,add_assoc]
  congr 1
  unfold linear
  rw [sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem score_affine (hf : Fits A σ d V s) (hf' : Fits A τ d V s)
    (hi : i ∈ actors A V)
    (hs : ∀ j ∈ (actors A V).erase i, τ j = σ j) :
    score A τ d V + row A V i*d (τ i) + factor A V d σ i*d (σ i) =
    score A σ d V + row A V i*d (σ i) + factor A V d σ i*d (τ i) := by
  set W := (actors A V).erase i
  have hu : adjustment A V d τ + row A V i*d (σ i) =
      adjustment A V d σ + row A V i*d (τ i) := by
    have hc : (∑ j ∈ W, row A V j * d (τ j)) = ∑ j ∈ W, row A V j * d (σ j) :=
      sum_congr rfl fun j hj => by rw [hs j hj]
    unfold adjustment
    rw [← sum_erase_add _ (fun j => row A V j * d (τ j)) hi,
        ← sum_erase_add _ (fun j => row A V j * d (σ j)) hi,hc,add_right_comm]
  have hw (j : ℕ) (hj : j ∈ W) : spare A V d τ j = spare A V d σ j := by
    unfold spare
    rw [hs j hj]
  have hq : quadratic (ordered A V) W (spare A V d τ) =
      quadratic (ordered A V) W (spare A V d σ) := by
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    exact fun k hk => by rw [hw j hj,hw k hk]
  have hl : linear (ordered A V) W (spare A V d τ) i =
      linear (ordered A V) W (spare A V d σ) i :=
    sum_congr rfl fun j hj => by rw [hw j hj]
  have hi' := (mem_filter.mp hi).1
  have ht : spare A V d τ i + d (σ i) = spare A V d σ i + d (τ i) := by
    have h₁ := hf.cap _ hi'
    have h₂ := hf'.cap _ hi'
    unfold spare
    omega
  have hb : benefit A V d τ + factor A V d σ i*d (σ i) =
      benefit A V d σ + factor A V d σ i*d (τ i) := by
    have hd : ordered A V i i = 0 := by simp [ordered]
    unfold benefit factor
    rw [quadratic_split _ _ hi hd,quadratic_split _ (spare A V d σ) hi hd,hq,hl,
      add_assoc,add_assoc,← mul_add,← mul_add,ht]
  have ht₁ := hub_identity hf
  have ht₂ := hub_identity hf'
  omega

end HakimiCircuits
