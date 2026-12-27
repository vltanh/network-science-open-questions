module

public import SeparableParts.Main

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts


open Graph

variable {A : Adj} {V : Finset ℕ} {d : ℕ → ℕ} {D m b x y k : ℕ}

theorem realizes_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d) ↔ ∃ m, (∑ z ∈ V, d z) = 2*m ∧ ∀ z ∈ V, d z ≤ m := by
  constructor
  · rintro ⟨A,ha,hr⟩
    obtain ⟨m,hm⟩ := ha.even V
    refine ⟨m,?_,?_⟩
    · rw [← hm]
      exact sum_congr rfl (fun z hz => (hr z hz).symm)
    intro z hz
    rw [← hr z hz]
    have := ha.handshake hz
    omega
  rintro ⟨m,hs,hh⟩
  exact matrix_exists hs hh

theorem one_block_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    (∃ A, Realizes A V d ∧ Nonseparable A V) ↔ Block (seq V d) := by
  rw [block_iff]
  constructor
  · rintro ⟨A,⟨ha,hr⟩,hn⟩
    exact ⟨A,ha,hn,hr⟩
  rintro ⟨A,ha,hn,hr⟩
  exact ⟨A,⟨ha,hr⟩,hn⟩

theorem connected_exists (h : Degrees (seq V d) m D) :
    (∃ A, Realizes A V d ∧ Connected A V) ↔ V.card ≤ m+1 := by
  rw [← seq_card V d,← connected_iff h]
  constructor
  · rintro ⟨A,ha,hc⟩
    exact ⟨_,(graph_connected_iff h _).mp ⟨A,ha,hc,rfl⟩⟩
  rintro ⟨b,hb⟩
  obtain ⟨A,ha,hc,_⟩ := (graph_connected_iff h _).mpr hb
  exact ⟨A,ha,hc⟩

theorem graph_tree (h : Degrees (seq V d) m D) :
    (Achievable V d (V.card-1) ↔ AtRank (seq V d)) ∧
      (ConnectedCount V d (V.card-1) ↔ AtRank (seq V d)) := by
  rw [graph_iff h,graph_connected_iff h,h.at_rank,← seq_card V d]
  have hn := h.order
  refine ⟨⟨?_,fun ht => ⟨_,ht.parts⟩⟩,⟨?_,Tree.parts⟩⟩
  · rintro ⟨c,hc⟩
    exact (hc.rank_one hn (by omega)).2
  intro hc
  exact hc.tree rfl (by omega)

def HubRanges (x y k b : ℕ) : Prop :=
  (∃ i, i ≤ (x-2)/2 ∧ (y-x)/2+2*i ≤ k ∧ b=1+(y-x)/2+2*i) ∨
    (x%2=1 ∧ (x+y)/2 ≤ b ∧ b ≤ k+1)

theorem profile_ranges (hx : 2 ≤ x) (hy : x ≤ y) (he : 2 ∣ x+y) :
    (b ≤ k+1 ∧ Profile x y b) ↔ HubRanges x y k b := by
  constructor
  · rintro ⟨hb,hp⟩
    rcases hp with ⟨p,i,j,hp,hi,hj,hh⟩ | ⟨i,j,hi,hj,hh⟩
    · exact .inl ⟨i,by omega,by omega,by omega⟩
    exact .inr ⟨by omega,by omega,hb⟩
  rintro (⟨i,hi,ht,hb⟩ | ⟨hh,ht,hb⟩)
  · exact ⟨by omega,.inl ⟨x-2*i,i,i+(y-x)/2,by omega,by omega,by omega,by omega⟩⟩
  exact ⟨hb,.inr ⟨x/2,y/2,by omega,by omega,by omega⟩⟩

theorem graph_hubs (h : Degrees (seq V d) m D)
    (ht : seq V d = x ::ₘ y ::ₘ Multiset.replicate k 2)
    (hx : 2 ≤ x) (hy : x ≤ y) (b : ℕ) :
    ConnectedCount V d b ↔ HubRanges x y k b := by
  have hs := h.even
  rw [ht] at hs
  simp at hs
  rw [graph_connected_iff h,ht,two_hubs hx (hx.trans hy),profile_ranges hx hy (by omega)]

theorem graph_alternating (h : Degrees (seq V d) m D)
    (ht : seq V d = (2*k+2) ::ₘ (2*k+2) ::ₘ Multiset.replicate (2*k) 2)
    (b : ℕ) :
    ConnectedCount V d b ↔ b%2=1 ∧ b ≤ 2*k+1 := by
  rw [graph_hubs h ht (by omega) le_rfl]
  unfold HubRanges
  constructor
  · rintro (⟨i,hi,ht,hb⟩ | ⟨hh,ht,hb⟩) <;> omega
  rintro ⟨hh,hb⟩
  exact .inl ⟨b/2,by omega,by omega,by omega⟩

theorem graph_lower (h : Degrees (seq V d) m D) (hb : b+3 ≤ V.card) :
    Achievable V d b ↔ leastCount (seq V d) m D ≤ b ∧ b ≤ m ∧
      (Divides 2 (seq V d) → 2*b ≤ m) := by
  rw [graph_iff h]
  constructor
  · rintro ⟨c,hc⟩
    have := h.total
    have := hc.size.1
    refine ⟨hc.minimum h,by omega,?_⟩
    intro hd
    have := (hc.parity hd).1
    omega
  rintro ⟨hl,hm,he⟩
  exact low_count h ⟨hl,by rwa [seq_card],hm,he⟩

end SeparableParts
