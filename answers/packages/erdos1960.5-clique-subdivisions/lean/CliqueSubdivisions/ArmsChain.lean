module

public import CliqueSubdivisions.ArmsLaw

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {I : Type} {P τ Q : I → I} {i j k : I} {n : ℕ}

/-- Follow matching edges and continue through the other slot at a degree-two vertex. -/
inductive Chain (P τ : I → I) : ℕ → I → I → Prop
  | edge (i : I) : Chain P τ 0 i (P i)
  | cons {n : ℕ} {i j : I} (h : τ (P i) ≠ P i)
      (tail : Chain P τ n (τ (P i)) j) : Chain P τ (n+1) i j

lemma Chain.snoc (h : Chain P τ n i j) (hj : τ j ≠ j) :
    Chain P τ (n+1) i (P (τ j)) := by
  induction h with
  | edge i => exact .cons hj (.edge _)
  | cons hi _ ih => exact .cons hi (ih hj)

lemma Chain.reverse (h : Chain P τ n i j) (hp : Function.Involutive P)
    (ht : Function.Involutive τ) : Chain P τ n j i := by
  induction h with
  | edge i => simpa only [hp i] using (Chain.edge (P := P) (τ := τ) (P i))
  | @cons n i j hi _ ih =>
    have hn : τ (τ (P i)) ≠ τ (P i) := by rw [ht]; exact hi.symm
    simpa only [ht (P i),hp i] using ih.snoc hn

lemma Chain.different (h : Chain P τ n i j) (hp : Function.Involutive P)
    (ht : Function.Involutive τ) (hn : ∀ i, P i ≠ i) : j ≠ i := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    cases h with
    | edge i => exact hn _
    | @cons k i j he tail =>
      intro hij
      subst j
      have hr := tail.reverse hp ht
      cases k with
      | zero =>
        have hh : ∀ {x y}, Chain P τ 0 x y → y = P x := by intro x y hx; cases hx; rfl
        exact he (hh hr)
      | succ k =>
        have hh : ∀ {x y}, Chain P τ (k+1) x y → Chain P τ k (τ (P x)) y := by
          intro x y hx
          cases hx
          assumption
        exact ih k (by omega) (hh hr) rfl

lemma Chain.unique {r : ℕ} (h : Chain P τ n i j) (h' : Chain P τ r i k)
    (hj : τ j = j) (hk : τ k = k) : j = k := by
  induction h generalizing r k with
  | edge i =>
    cases h' with
    | edge => rfl
    | cons he _ => exact (he hj).elim
  | cons he _ ih =>
    cases h' with
    | edge => exact (he hk).elim
    | cons _ tail => exact ih tail hj hk

lemma Chain.relabel (h : Chain P τ n i j) {σ : I → I} (hσ : Function.Injective σ)
    (hc : ∀ k, Q (σ k) = σ (P k)) (he : ∀ k, τ (σ k) = σ (τ k)) :
    Chain Q τ n (σ i) (σ j) := by
  induction h with
  | edge i => rw [← hc]; exact .edge _
  | cons hi _ ih =>
    apply Chain.cons
    · rw [hc,he]; exact hσ.ne hi
    rw [hc,he]
    exact ih

def Reaches (P τ : I → I) (i j : I) := τ j = j ∧ ∃ n, Chain P τ n i j

lemma Reaches.unique (h : Reaches P τ i j) (h' : Reaches P τ i k) : j = k := by
  obtain ⟨hj,_,hj'⟩ := h
  obtain ⟨hk,_,hk'⟩ := h'
  exact hj'.unique hk' hj hk

private lemma orbit_return [Finite I] (p : I → I) (hp : Function.Injective p) (i : I) :
    ∃ n : ℕ, p^[n+1] i = i := by
  have h (a b : ℕ) (hlt : a < b) (he : p^[a] i = p^[b] i) :
      ∃ n : ℕ, p^[n+1] i = i := by
    refine ⟨b-a-1,(hp.iterate a) ?_⟩
    rw [← Function.iterate_add_apply,show a + (b-a-1+1) = b by omega, he]
  obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => p^[n] i
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact h a b hab he
  exact h b a hab he.symm

private lemma reach_of_orbit (ht : Function.Involutive τ) (i : I) (n : ℕ)
    (h : τ ((τ ∘ P)^[n+1] i) = (τ ∘ P)^[n+1] i) : ∃ j, Reaches P τ i j := by
  induction n generalizing i with
  | zero =>
    change τ (τ (P i)) = τ (P i) at h
    rw [ht] at h
    exact ⟨P i,h.symm,0,.edge i⟩
  | succ n ih =>
    by_cases he : τ (P i) = P i
    · exact ⟨P i,he,0,.edge i⟩
    rw [Function.iterate_succ_apply] at h
    obtain ⟨j,hj,k,hk⟩ := ih _ h
    exact ⟨j,hj,k+1,.cons he hk⟩

def terminal (P τ : I → I) (i : I) :=
  if h : ∃ j, Reaches P τ i j then h.choose else i

lemma terminal_eq (h : Reaches P τ i j) : terminal P τ i = j := by
  have he : ∃ k, Reaches P τ i k := ⟨j,h⟩
  rw [terminal,dite_eq_left he]
  exact he.choose_spec.unique h

lemma terminal_spec [Finite I] (hp : Function.Involutive P) (ht : Function.Involutive τ)
    (hi : τ i = i) : Reaches P τ i (terminal P τ i) := by
  obtain ⟨n,hn⟩ := orbit_return (τ ∘ P) (ht.injective.comp hp.injective) i
  have he := reach_of_orbit (P := P) ht i n (by rw [hn,hi])
  rw [terminal,dite_eq_left he]
  exact he.choose_spec

lemma terminal_back [Finite I] (hp : Function.Involutive P) (ht : Function.Involutive τ)
    (hi : τ i = i) : terminal P τ (terminal P τ i) = i := by
  obtain ⟨_,n,hn⟩ := terminal_spec hp ht hi
  exact terminal_eq ⟨hi,n,hn.reverse hp ht⟩

lemma terminal_relabel [Finite I] (hp : Function.Involutive P) (ht : Function.Involutive τ)
    (hi : τ i = i) {σ : I → I} (hσ : Function.Injective σ)
    (hc : ∀ k, Q (σ k) = σ (P k)) (he : ∀ k, τ (σ k) = σ (τ k)) :
    terminal Q τ (σ i) = σ (terminal P τ i) := by
  obtain ⟨hj,n,hn⟩ := terminal_spec hp ht hi
  exact terminal_eq ⟨by rw [he,hj],n,hn.relabel hσ hc he⟩

variable [DecidableEq I]

lemma swap_turn (ht : Function.Involutive τ) (hi : τ i = i) (hj : τ j = j) (k : I) :
    τ (Equiv.swap i j k) = Equiv.swap i j (τ k) := by
  by_cases hki : k = i
  · subst k; rw [Equiv.swap_apply_left,hi,hj,Equiv.swap_apply_left]
  by_cases hkj : k = j
  · subst k; rw [Equiv.swap_apply_right,hi,hj,Equiv.swap_apply_right]
  have h₁ : τ k ≠ i := fun h => hki (ht.injective (h.trans hi.symm))
  have h₂ : τ k ≠ j := fun h => hkj (ht.injective (h.trans hj.symm))
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma law_terminal [Fintype I] {Ω : Type} {M : Ω → I → I} {H : Finset Ω}
    (h : Law M H univ) (hin : ∀ ω, Function.Involutive (M ω)) (ht : Function.Involutive τ)
    {R : Finset I} (hr : ∀ i, i ∈ R ↔ τ i = i) :
    Law (fun ω => terminal (M ω) τ) H R := by
  constructor
  · intro ω _ i hi
    exact (hr _).mpr (terminal_spec (hin ω) ht ((hr i).mp hi)).1
  · intro ω hω i hi
    obtain ⟨_,_,hn⟩ := terminal_spec (hin ω) ht ((hr i).mp hi)
    exact hn.different (hin ω) ht (fun k => h.different ω hω k (mem_univ _))
  · intro x hx y hy
    obtain ⟨g,hg,hc⟩ := h.exchange x (mem_univ _) y (mem_univ _)
    refine ⟨g,hg,fun ω i hi => ?_⟩
    exact terminal_relabel (hin ω) ht ((hr i).mp hi) (Equiv.swap x y).injective
      (fun k => hc ω k (mem_univ _)) (swap_turn ht ((hr x).mp hx) ((hr y).mp hy))
  exact fun ω _ i hi => terminal_back (hin ω) ht ((hr i).mp hi)

end

end CliqueSubdivisions.Arms
