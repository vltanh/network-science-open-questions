module

public import SeparableParts.Tree

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



/-- Successive multiplicities of distinct values, in the order given by the list. -/
inductive Frequencies : List ℕ → Multiset ℕ → Prop
  | empty : Frequencies [] 0
  | next {h : List ℕ} {s : Multiset ℕ} {u x : ℕ}
      (hu : 0 < u) (hx : x ∉ s) (t : Frequencies h s) :
      Frequencies (u :: h) (replicate u x + s)

/-- Sum with weights 1, 2, ... in the listed order. -/
def weight : List ℕ → ℕ := List.rec 0 (fun u h w => u+h.sum+w)

theorem weight_cons (u : ℕ) (h : List ℕ) : weight (u::h) = u+h.sum+weight h := rfl

theorem weight_nil : weight [] = 0 := rfl

def Sorted (h : List ℕ) : Prop :=
  (∀ u ∈ h, 0 < u) ∧ h.Pairwise (· ≥ ·)

variable {h : List ℕ} {s : Multiset ℕ} {a x y g u : ℕ}

theorem Frequencies.card (hf : Frequencies h s) : s.card = h.sum := by
  induction hf with
  | empty => simp
  | next _ _ _ ih => simp [ih]

theorem Frequencies.support (hf : Frequencies h s) : s.toFinset.card = h.length := by
  induction hf with
  | empty => simp
  | @next h s u x hu hx hf ih =>
    rw [toFinset_add,toFinset_replicate,ite_eq_right hu.ne',Finset.singleton_union,
      Finset.card_insert_of_notMem (by simpa using hx),ih,List.length_cons]

theorem Frequencies.frequency (hf : Frequencies h s) (hx : x ∈ s) : s.count x ∈ h := by
  induction hf with
  | empty => simp at hx
  | @next h s u y hu hy hf ih =>
    rw [count_add,count_replicate]
    by_cases he : y=x
    · subst x
      simp [count_eq_zero_of_notMem hy]
    simp only [mem_add,mem_replicate] at hx
    simp [he,ih (by tauto)]

theorem Frequencies.rename (hf : Frequencies h s) (f : ℕ → ℕ)
    (hi : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a=b) : Frequencies h (s.map f) := by
  induction hf with
  | empty => simp; exact .empty
  | @next h s u y hu hy hf ih =>
    rw [map_add,map_replicate]
    have hr : ∀ z ∈ s, z ∈ replicate u y+s := fun _ hz => mem_add.mpr (.inr hz)
    refine .next hu ?_ (ih (fun a ha b hb => hi a (hr a ha) b (hr b hb)))
    intro hm
    obtain ⟨z,hz,he⟩ := mem_map.mp hm
    have hzy := hi z (hr z hz) y (mem_add.mpr (.inl
      (mem_replicate.mpr ⟨hu.ne',rfl⟩))) he
    exact hy (hzy ▸ hz)

theorem Sorted.tail (hs : Sorted (u::h)) : Sorted h :=
  ⟨fun a ha => hs.1 a (List.mem_cons_of_mem u ha),(List.pairwise_cons.mp hs.2).2⟩

theorem Sorted.bound (hs : Sorted (u::h)) (hf : Frequencies h s) (x : ℕ) :
    s.count x ≤ u := by
  by_cases hx : x ∈ s
  · exact (List.pairwise_cons.mp hs.2).1 _ (hf.frequency hx)
  simp [hx]

/-- Make room for a value x of largest frequency at the first available
multiple g. The former copies of g take the vacated position. -/
def compress (x g y : ℕ) : ℕ := if y = g then x-g else y-g

theorem compress_sum (hg : g ≤ x) (h : ∀ z ∈ s, g ≤ z) :
    (s.map (compress x g)).sum+s.card*g = s.sum+s.count g*(x-g) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (mem_cons_self ..)
    specialize ih (fun a ha => h a (mem_cons_of_mem ha))
    rw [map_cons,sum_cons,card_cons,sum_cons,count_cons]
    by_cases he : z=g
    · subst z
      simp only [compress,ite_true,add_mul,one_mul]
      omega
    simp only [compress,ite_eq_right he,ite_eq_right (Ne.symm he),add_mul,one_mul]
    omega

theorem compress_data (hp : Positive s) (hd : Divides g s) (hx : x ∉ s)
    (hg : g ≤ x) (hdx : g ∣ x) :
    Positive (s.map (compress x g)) ∧ Divides g (s.map (compress x g)) ∧
    (∀ a ∈ s, ∀ b ∈ s, compress x g a = compress x g b → a=b) := by
  have hl : ∀ a ∈ s, g ≤ a := fun a ha => Nat.le_of_dvd (hp a ha) (hd a ha)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    have := hl z hz
    have : x ≠ z := fun h => hx (h ▸ hz)
    unfold compress
    split <;> omega
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    unfold compress
    split
    · exact Nat.dvd_sub hdx dvd_rfl
    exact Nat.dvd_sub (hd z hz) dvd_rfl
  intro a ha b hb
  have := hl a ha
  have := hl b hb
  have : x ≠ a := fun h => hx (h ▸ ha)
  have : x ≠ b := fun h => hx (h ▸ hb)
  unfold compress
  split <;> split <;> omega

theorem Frequencies.weighted (hf : Frequencies h s) (hs : Sorted h)
    (hp : Positive s) (hd : Divides g s) : weight h*g ≤ s.sum := by
  induction h generalizing s with
  | nil => simp [weight]
  | cons u h ih =>
    cases hf with
    | @next _ t _ x hu hx hf =>
      have hr : ∀ z ∈ t, z ∈ replicate u x+t := fun _ hz => mem_add.mpr (.inr hz)
      have hp' : Positive t := fun z hz => hp z (hr z hz)
      have hd' : Divides g t := fun z hz => hd z (hr z hz)
      have hm : x ∈ replicate u x+t := mem_add.mpr (.inl (mem_replicate.mpr ⟨hu.ne',rfl⟩))
      have hg := Nat.le_of_dvd (hp x hm) (hd x hm)
      obtain ⟨h1,h2,h3⟩ := compress_data hp' hd' hx hg (hd x hm)
      have hw := ih (hf.rename _ h3) hs.tail h1 h2
      have he := compress_sum hg (s:=t)
        (fun z hz => Nat.le_of_dvd (hp' z hz) (hd' z hz))
      have hc := Nat.mul_le_mul_right (x-g) (hs.bound hf g)
      rw [hf.card] at he
      rw [weight_cons,sum_add,sum_replicate]
      change (_ : ℕ) ≤ u*x+t.sum
      linarith [congrArg (u*·) (Nat.sub_add_cancel hg)]


theorem Sorted.sparse (hs : Sorted h) (hm : h.sum ≤ 2) : weight h ≤ 3 := by
  rcases h with _ | ⟨a,h⟩
  · simp [weight]
  rcases h with _ | ⟨b,h⟩
  · simp [weight] at hm ⊢
    omega
  rcases h with _ | ⟨c,h⟩
  · have := hs.1 a (by simp)
    simp [weight] at hm ⊢
    omega
  have := hs.1 a (by simp)
  have := hs.1 b (by simp)
  have := hs.1 c (by simp)
  simp only [List.sum_cons] at hm
  omega

theorem Sorted.no_large (hs : Sorted h) (hf : Frequencies h s)
    (hn : 5 ≤ s.card) (hw : 2*s.card ≤ weight h+1) (x : ℕ) :
    s.count x + 2 < s.card := by
  by_contra! hc
  have hm := hf.card
  rcases h with _ | ⟨u,h⟩
  · simp only [List.sum_nil] at hm
    omega
  have hu : s.count x ≤ u := by
    by_cases hx : x ∈ s
    · have h' := hf.frequency hx
      rcases List.mem_cons.mp h' with he | hh
      · omega
      exact (List.pairwise_cons.mp hs.2).1 _ hh
    simp [hx]
  rw [List.sum_cons] at hm
  rw [weight_cons] at hw
  have := hs.tail.sparse (by omega)
  omega

theorem Sorted.many (hs : Sorted h) (hn : 5 ≤ h.sum)
    (hw : 2*h.sum ≤ weight h+1) : 3 ≤ h.length := by
  rcases h with _ | ⟨a,h⟩
  · simp at hn
  rcases h with _ | ⟨b,h⟩
  · simp [weight] at hn hw
    omega
  rcases h with _ | ⟨c,h⟩
  · have := (List.pairwise_cons.mp hs.2).1 b (by simp)
    simp [weight] at hn hw
    omega
  simp only [List.length_cons]
  omega

theorem weight_sum (h : List ℕ) : h.sum ≤ weight h := by
  cases h <;> simp [weight]

theorem weight_cap (h : List ℕ) (u : ℕ) (hu : ∀ a ∈ h, a ≤ u) :
    3*h.sum ≤ weight h + 3*u := by
  rcases h with _ | ⟨a,h⟩
  · simp
  have := hu a (by simp)
  rcases h with _ | ⟨b,h⟩
  · simp [weight]
    omega
  have := hu b (by simp)
  have := weight_sum h
  simp only [List.sum_cons,weight_cons]
  omega

end SeparableParts
