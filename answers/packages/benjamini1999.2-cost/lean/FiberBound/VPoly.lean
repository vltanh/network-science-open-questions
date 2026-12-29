module

public import FiberBound.VForms

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace LP

variable {I : Type} [Fintype I]

def affine (f : (I → ℝ) → ℝ) : Prop :=
  ∃ l : Form I, ∀ x, read univ x l = f x

def poly (p : (I → ℝ) → Prop) : Prop :=
  ∃ S : Finset (Form I), ∀ x, valid univ S x ↔ p x

lemma constant (t : ℚ) : affine (fun _ : I → ℝ => (t:ℝ)) :=
  ⟨⟨t,fun _ => 0⟩,fun x => by simp [read]⟩

lemma zero : affine (fun _ : I → ℝ => 0) := by
  simpa using constant (I := I) 0

lemma one : affine (fun _ : I → ℝ => 1) := by
  simpa using constant (I := I) 1

lemma coord (i : I) : affine (fun x => x i) := by
  refine ⟨⟨0,fun j => if i = j then 1 else 0⟩,fun x => ?_⟩
  simp [read,apply_ite Rat.cast,ite_mul]

variable {f g : (I → ℝ) → ℝ} {p q : (I → ℝ) → Prop}

lemma affine.mix (hf : affine f) (hg : affine g) (a b : ℚ) :
    affine (fun x => a * f x + b * g x) := by
  obtain ⟨l,hl⟩ := hf
  obtain ⟨k,hk⟩ := hg
  exact ⟨combine a b l k,fun x => by rw [read_combine,hl,hk]⟩

lemma affine.neg (hf : affine f) : affine (fun x => -f x) := by
  simpa using hf.mix zero (-1) 0

lemma affine.add (hf : affine f) (hg : affine g) : affine (fun x => f x + g x) := by
  simpa using hf.mix hg 1 1

lemma affine.sub (hf : affine f) (hg : affine g) : affine (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma affine.times (hf : affine f) (n : ℕ) : affine (fun x => f x * n) := by
  simpa [mul_comm] using hf.mix zero n 0

lemma affine_sum {J : Type} (U : Finset J) {u : J → (I → ℝ) → ℝ}
    (h : ∀ i, affine (u i)) : affine (fun x => ∑ i ∈ U, u i x) := by
  induction U using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | insert i s hi ih => simpa [sum_insert hi] using (h i).add ih

lemma affine.le (hf : affine f) (hg : affine g) : poly (fun x => f x ≤ g x) := by
  obtain ⟨l,hl⟩ := hg.sub hf
  refine ⟨{l},fun x => ?_⟩
  simp [valid,hl,sub_nonneg]

lemma poly.and (hp : poly p) (hq : poly q) : poly (fun x => p x ∧ q x) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  refine ⟨s ∪ t,fun x => ?_⟩
  dsimp only
  rw [← hs,← ht]
  simp only [valid,mem_union]
  exact ⟨fun h => ⟨fun l hl => h _ (.inl hl),fun l hl => h _ (.inr hl)⟩,
    fun h l hl => hl.elim (h.1 l) (h.2 l)⟩

lemma affine.eq (hf : affine f) (hg : affine g) : poly (fun x => f x = g x) := by
  simpa only [le_antisymm_iff] using (hf.le hg).and (hg.le hf)

lemma poly_imp (a : Prop) (hp : poly p) : poly (fun x => a → p x) := by
  by_cases h : a
  · simpa [h] using hp
  · exact ⟨∅,fun x => by simp [valid,h]⟩

lemma poly_all {J : Type} [Fintype J] {u : J → (I → ℝ) → Prop}
    (h : ∀ i, poly (u i)) : poly (fun x => ∀ i, u i x) := by
  choose s hs using h
  refine ⟨univ.biUnion s,fun x => ?_⟩
  simp only [valid,mem_biUnion,mem_univ,true_and]
  constructor
  · exact fun h i => (hs i x).mp (fun l hl => h l ⟨i,hl⟩)
  · rintro h l ⟨i,hi⟩
    exact (hs i x).mpr (h i) l hi

lemma poly.min (hp : poly p) (k : I) {c : ℝ}
    (hn : ∃ x, p x) (hb : ∀ x, p x → c ≤ x k) :
    ∃ x : I → ℚ, p (lift x) ∧ ∀ y, p y → lift x k ≤ y k := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨z,hz⟩ := hn
  have h := minimize k (univ.erase k) (notMem_erase _ _) s (c := c)
  rw [insert_erase (mem_univ k)] at h
  obtain ⟨x,hx,hmin⟩ := h ⟨z,(hs _).mpr hz⟩ (fun y hy => hb _ ((hs _).mp hy))
  exact ⟨x,(hs _).mp hx,fun y hy => hmin y ((hs _).mpr hy)⟩

end LP

end Virtual

end FiberBound
