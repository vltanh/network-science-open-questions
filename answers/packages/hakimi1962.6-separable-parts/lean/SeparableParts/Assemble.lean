module

public import SeparableParts.Division

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


def overlay (A B : Adj) (U V : Finset ℕ) : Adj :=
  plus (restrict A U) (restrict B V)

def Pin (U V : Finset ℕ) : Prop :=
  ∀ x ∈ U, x ∈ V → ∀ y ∈ U, y ∈ V → x=y

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ} {b c r : ℕ} {s t : Multiset ℕ}

theorem overlay_ok (ha : Undirected A) (hb : Undirected B) (U V : Finset ℕ) :
    Undirected (overlay A B U V) := (ha.restrict U).plus (hb.restrict V)

theorem overlay_left (A : Adj) (hb : Undirected B) (hp : Pin U V) :
    Agree A (overlay A B U V) U := by
  intro x hx y hy
  have hz : restrict B V x y = 0 := by
    unfold restrict
    split
    · rename_i h
      rw [hp x hx h.1 y hy h.2,hb.diag]
    rfl
  rw [overlay,plus,hz,add_zero,restrict,ite_eq_left ⟨hx,hy⟩]

theorem overlay_right (B : Adj) (ha : Undirected A) (hp : Pin U V) :
    Agree B (overlay A B U V) V := by
  intro x hx y hy
  have hz : restrict A U x y = 0 := by
    unfold restrict
    split
    · rename_i h
      rw [hp x h.1 hx y h.2 hy,ha.diag]
    rfl
  rw [overlay,plus,hz,zero_add,restrict,ite_eq_left ⟨hx,hy⟩]

theorem assemble_isolated (hd : Disjoint U V) (hl : Block (seq U d))
    (hr : Counts V d b c) : Counts (U ∪ V) d (b+1) (c+1) := by
  obtain ⟨A,ha,hu,he⟩ := (block_iff _ _).mp hl
  obtain ⟨B,hb,hv,hf⟩ := hr
  have hp : Pin U V := fun x hx h => (disjoint_left.mp hd hx h).elim
  have hm := overlay_left A hb hp
  have hn := overlay_right B ha hp
  have hg := overlay_ok ha hb U V
  have hs : Separate (overlay A B U V) U V := by
    intro x hx y hy
    simp [overlay,plus,restrict,disjoint_left.mp hd hx,disjoint_left.mp hd.symm hy]
  refine ⟨_,hg,.isolated hd hs (hm.connected hu) (hv.transfer hn),?_⟩
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · rw [hs.row_eq hd hz,← hm.row_eq hz,he z hz]
  have ht := (hs.flip hg).row_eq hd.symm hz
  rw [union_comm] at ht
  rw [ht,← hn.row_eq hz,hf z hz]

def pinDegree (d : ℕ → ℕ) (r x z : ℕ) : ℕ := if z=r then x else d z

theorem pin_degree_seq (hu : r ∉ U) (x : ℕ) :
    seq (insert r U) (pinDegree d r x) = x ::ₘ seq U d := by
  rw [seq_insert hu,seq_congr (d:=pinDegree d r x) (f:=d)
    (fun z hz => by simp [pinDegree,show z ≠ r by rintro rfl; contradiction])]
  simp [pinDegree]

theorem assemble_at (hd : Disjoint U V) (hu : r ∉ U) (hv : r ∉ V)
    (hd' : d r=x+y) (hl : Block (seq (insert r U) (pinDegree d r x)))
    (hr : Counts (insert r V) (pinDegree d r y) b c) :
    Counts (insert r (U ∪ V)) d (b+1) c := by
  obtain ⟨A,ha,hl,he⟩ := (block_iff _ _).mp hl
  obtain ⟨B,hb,hr,hf⟩ := hr
  have hp : Pin (insert r U) (insert r V) := by
    have ht : ∀ z ∈ insert r U, z ∈ insert r V → z=r := by
      intro z h1 h2
      rcases mem_insert.mp h1 with h | h
      · exact h
      exact (mem_insert.mp h2).resolve_right (disjoint_left.mp hd h)
    exact fun z hz hz' w hw hw' => (ht z hz hz').trans (ht w hw hw').symm
  have hm := overlay_left A hb hp
  have hn := overlay_right B ha hp
  have hg := overlay_ok ha hb (insert r U) (insert r V)
  have hs : Separate (overlay A B (insert r U) (insert r V)) U V := by
    intro u hu' v hv'
    have h1 : u ∉ insert r V := by simp [disjoint_left.mp hd hu',show u≠r by rintro rfl;contradiction]
    have h2 : v ∉ insert r U := by simp [disjoint_left.mp hd.symm hv',show v≠r by rintro rfl;contradiction]
    simp [overlay,plus,restrict,h1,h2]
  refine ⟨_,hg,.attach hd hu hv hs (hm.connected hl) (hr.transfer hn),?_⟩
  intro z hz
  rcases mem_insert.mp hz with h | h
  · subst z
    rw [cut_degree hg hd hu hv,← hm.row_eq (mem_insert_self ..),← hn.row_eq (mem_insert_self ..),
      he r (mem_insert_self ..),hf r (mem_insert_self ..),hd']
    simp [pinDegree]
  rcases mem_union.mp h with h | h
  · rw [hs.row_join hd hu hv h,← hm.row_eq (mem_insert_of_mem h),he _ (mem_insert_of_mem h)]
    simp [pinDegree,show z≠r by rintro rfl;contradiction]
  have ht := (hs.flip hg).row_join hd.symm hv hu h
  rw [union_comm] at ht
  rw [ht,← hn.row_eq (mem_insert_of_mem h),hf _ (mem_insert_of_mem h)]
  simp [pinDegree,show z≠r by rintro rfl;contradiction]

theorem build (h : Parts b c s) (he : seq V d = s) : Counts V d b c := by
  induction h generalizing V d with
  | empty =>
    have hv := congrArg Multiset.card he
    rw [seq_card,Multiset.card_zero] at hv
    rw [card_eq_zero.mp hv]
    exact ⟨fun _ _ => 0,⟨fun _ _ => rfl,fun _ => rfl⟩,.empty,by simp⟩
  | isolated hl _ ih =>
    obtain ⟨U,W,rfl,hd,hu,hw⟩ := seq_split he
    rw [← hu] at hl
    exact assemble_isolated hd hl (ih hw)
  | @attach b c x y s t hl _ ih =>
    obtain ⟨r,hr,hxy,ht⟩ := seq_take he
    obtain ⟨U,W,hv,hd,hu,hw⟩ := seq_split ht
    have hnot := notMem_erase r V
    rw [hv] at hnot
    simp only [mem_union,not_or] at hnot
    obtain ⟨hu',hw'⟩ := hnot
    have hs : seq (insert r U) (pinDegree d r x) = x ::ₘ s :=
      by rw [pin_degree_seq hu',hu]
    have ht : seq (insert r W) (pinDegree d r y) = y ::ₘ t :=
      by rw [pin_degree_seq hw',hw]
    rw [← hs] at hl
    have ha := assemble_at hd hu' hw' hxy hl (ih ht)
    rwa [← hv,insert_erase hr] at ha

theorem counts_iff (V : Finset ℕ) (d : ℕ → ℕ) (b c : ℕ) :
    Counts V d b c ↔ Parts b c (seq V d) := by
  constructor
  · rintro ⟨A,ha,h,hr⟩
    rw [← seq_congr hr]
    exact h.parts ha
  exact fun h => build h rfl

end SeparableParts.Graph
