module

public import SeparableParts.Unsafe
public import SeparableParts.Sharp

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts



open Graph

variable {h : List ℕ} {s : Multiset ℕ} {V : Finset ℕ} {d : ℕ → ℕ} {m D : ℕ}

theorem Frequencies.count_of (hf : Frequencies h s) {u : ℕ} (hu : u ∈ h) :
    ∃ x ∈ s, s.count x = u := by
  induction hf with
  | empty => simp at hu
  | @next h s a x ha hx hf ih =>
    rcases List.mem_cons.mp hu with rfl | h'
    · exact ⟨x,mem_add.mpr (.inl (mem_replicate.mpr ⟨ha.ne',rfl⟩)),
        by rw [count_add,count_replicate_self,count_eq_zero_of_notMem hx,add_zero]⟩
    obtain ⟨y,hy,he⟩ := ih h'
    have hne : x ≠ y := fun h => hx (h ▸ hy)
    exact ⟨y,mem_add.mpr (.inr hy),by simp [count_add,count_replicate,hne,he]⟩

theorem sorted_exists (s : Multiset ℕ) : ∃ h, Sorted h ∧ Frequencies h s := by
  by_cases hz : s=0
  · subst s
    exact ⟨[],by simp [Sorted],.empty⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image _ (fun x => count x s)
    (toFinset_nonempty.mpr hz)
  let t := s.filter fun z => ¬ x=z
  have he : replicate (s.count x) x+t = s := by
    have := filter_add_not (Eq x) s
    rw [filter_eq] at this
    exact this
  have hp := count_pos.mpr (mem_toFinset.mp hx)
  have hc : t.card < s.card := by
    have := congrArg card he
    rw [card_add,card_replicate] at this
    omega
  obtain ⟨h,hs,hf⟩ := sorted_exists t
  have hc' : ∀ a ∈ h, s.count x ≥ a := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := hf.count_of ha
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    rw [show t = s.filter (fun z => ¬ x=z) from rfl,count_filter_of_pos (p:=fun z => ¬ x=z) hn]
    exact hmax y (mem_toFinset.mpr hy)
  have ht := Frequencies.next (x:=x) hp (by simp [t]) hf
  rw [he] at ht
  exact ⟨_,⟨by simpa [hp] using hs.1,List.pairwise_cons.mpr ⟨hc',hs.2⟩⟩,ht⟩
termination_by s.card

theorem seq_on_range (s : Multiset ℕ) :
    ∃ d, seq (Finset.range s.card) d = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨id,rfl⟩
  | cons x s ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨pinDegree d s.card x,?_⟩
    rw [card_cons,Finset.range_add_one,pin_degree_seq (by simp),hd]

def Protects (h : List ℕ) : Prop :=
  ∀ (V : Finset ℕ) (d : ℕ → ℕ) (m D : ℕ), Degrees (seq V d) m D →
    Frequencies h (seq V d) → ∀ l b u, ConnectedCount V d l → ConnectedCount V d u →
      l ≤ b → b ≤ u → ConnectedCount V d b

theorem protects_iff (h : List ℕ) : Protects h ↔ ¬Unsafe h := by
  constructor
  · rintro hp ⟨s,m,D,hf,hs,hn⟩
    obtain ⟨d,hd⟩ := seq_on_range s
    have he : Degrees (seq (Finset.range s.card) d) m D := by rwa [hd]
    apply hn
    intro l b u
    have hh := hp _ d m D he (by rwa [hd]) l b u
    rwa [graph_connected_iff he,graph_connected_iff he,graph_connected_iff he,hd] at hh
  intro h' V d m D hs hf l b u
  rw [graph_connected_iff hs,graph_connected_iff hs,graph_connected_iff hs]
  by_contra hn
  exact h' ⟨_,_,_,hf,hs,fun h => hn (h l b u)⟩

theorem graph_profiles (h : List ℕ) (hs : Sorted h) (hn : 5 ≤ h.sum) :
    Protects h ↔ 2*h.sum ≤ weight h+1 ∨ (h.length=1 ∧ h.sum%2=1) := by
  rw [protects_iff]
  constructor
  · intro hp
    by_cases hw : 2*h.sum ≤ weight h+1
    · exact .inl hw
    rcases h with _ | ⟨a,h⟩
    · simp at hn
    rcases h with _ | ⟨b,h⟩
    · simp at hn
      exact .inr ⟨rfl,by simp;by_contra! ha;exact hp (unsafe_cubic (by omega) (by omega))⟩
    exfalso
    apply hp
    by_cases hh : h=[]
    · subst h
      have hb := hs.1 b (by simp)
      by_cases hb1 : b=1
      · subst b
        simp at hn
        exact unsafe_almost (by omega)
      exact unsafe_even hs hn (by simp) (by simp [weight];omega) (by omega)
    have hlen : 3 ≤ (a :: b :: h).length := by simp;exact List.length_pos_iff.mpr hh
    exact unsafe_even hs hn (by omega) (hs.large_weight hlen) (by omega)
  rintro (hw | ⟨hh,ho⟩) ⟨s,m,D,hf,d,hb⟩
  · have := hf.card
    exact hb (hs.full hf (by omega) (by omega) d)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hh
  cases hf with
  | next _ _ hf =>
    cases hf
    rw [add_zero] at d hb
    exact hb (full_constant_odd (by simpa using hn) (by simpa using ho) d)

theorem graph_cap (h : Degrees (seq V d) m D) (hn : 5 ≤ V.card)
    (hm : ∀ z, 3*(seq V d).count z ≤ V.card+1)
    (l b u : ℕ) (hl : ConnectedCount V d l) (hu : ConnectedCount V d u)
    (ha : l ≤ b) (hb : b ≤ u) : ConnectedCount V d b := by
  obtain ⟨f,hs,hf⟩ := sorted_exists (seq V d)
  have hc := hf.card
  rw [seq_card] at hc
  have hw := weight_cap f ((V.card+1)/3) (fun a ha => by
    obtain ⟨x,_,rfl⟩ := hf.count_of ha
    have := hm x
    omega)
  have hp := (graph_profiles f hs (by omega)).mpr (.inl (by omega))
  exact hp V d m D h hf l b u hl hu ha hb

end SeparableParts
