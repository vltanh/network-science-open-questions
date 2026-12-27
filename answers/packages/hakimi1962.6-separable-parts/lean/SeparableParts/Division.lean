module

public import SeparableParts.Residual

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


def Separate (A : Adj) (U V : Finset ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, A x y = 0

/-- Remove a whole block component or split off a terminal block at r.
The sets U and V in attach omit the shared vertex. -/
inductive Division (A : Adj) : Finset ℕ → ℕ → ℕ → Prop
  | empty : Division A ∅ 0 0
  | isolated {U V : Finset ℕ} {b c : ℕ} (hd : Disjoint U V)
      (hs : Separate A U V) (hl : Nonseparable A U) (hr : Division A V b c) :
      Division A (U ∪ V) (b+1) (c+1)
  | attach {U V : Finset ℕ} {b c r : ℕ} (hd : Disjoint U V) (hu : r ∉ U) (hv : r ∉ V)
      (hs : Separate A U V) (hl : Nonseparable A (insert r U))
      (hr : Division A (insert r V) b c) : Division A (insert r (U ∪ V)) (b+1) c

def Counts (V : Finset ℕ) (d : ℕ → ℕ) (b c : ℕ) : Prop :=
  ∃ A, Undirected A ∧ Division A V b c ∧ ∀ z ∈ V, row A V z = d z

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ} {b c r : ℕ} {s t : Multiset ℕ}

theorem seq_insert (hx : x ∉ V) (d : ℕ → ℕ) :
    seq (insert x V) d = d x ::ₘ seq V d := by
  rw [← cons_eq_insert _ _ hx]
  exact Multiset.map_cons _ _ _

theorem seq_union (hd : Disjoint U V) (d : ℕ → ℕ) :
    seq (U ∪ V) d = seq U d + seq V d := by
  rw [← disjUnion_eq_union _ _ hd]
  exact Multiset.map_add _ _ _

theorem seq_congr (h : ∀ z ∈ V, d z = f z) : seq V d = seq V f :=
  Multiset.map_congr rfl h

theorem Separate.flip (h : Separate A U V) (ha : Undirected A) : Separate A V U :=
  fun _ hx _ hy => (ha.symm _ _).trans (h _ hy _ hx)

theorem Separate.row_eq (h : Separate A U V) (hd : Disjoint U V) (hx : x ∈ U) :
    row A (U ∪ V) x = row A U x := by
  unfold row
  rw [sum_union hd,sum_eq_zero (h x hx),add_zero]

theorem Separate.row_join (h : Separate A U V) (hd : Disjoint U V) (hu : r ∉ U)
    (hv : r ∉ V) (hx : x ∈ U) :
    row A (insert r (U ∪ V)) x = row A (insert r U) x := by
  have hw : r ∉ U ∪ V := by simp [hu,hv]
  have he := h.row_eq hd hx
  unfold row at he ⊢
  rw [sum_insert hw,sum_insert hu,he]

theorem cut_degree (ha : Undirected A) (hd : Disjoint U V) (hu : r ∉ U) (hv : r ∉ V) :
    row A (insert r (U ∪ V)) r = row A (insert r U) r + row A (insert r V) r := by
  have hw : r ∉ U ∪ V := by simp [hu,hv]
  unfold row
  rw [sum_insert hw,sum_insert hu,sum_insert hv,sum_union hd,ha.diag]
  omega

theorem Division.parts (h : Division A V b c) (ha : Undirected A) :
    Parts b c (seq V (row A V)) := by
  induction h with
  | empty => exact Parts.empty
  | @isolated U V b c hd hs hl _ ih =>
    rw [seq_union hd,seq_congr (fun z hz => hs.row_eq hd hz)]
    have hr : seq V (row A (U ∪ V)) = seq V (row A V) := by
      rw [union_comm]
      exact seq_congr (fun _ hz => (hs.flip ha).row_eq hd.symm hz)
    rw [hr]
    exact Parts.isolated (hl.local_test ha) ih
  | @attach U V b c r hd hu hv hs hl _ ih =>
    have hw : r ∉ U ∪ V := by simp [hu,hv]
    have hb := hl.local_test ha
    rw [seq_insert hu] at hb
    rw [seq_insert hv] at ih
    rw [seq_insert hw,seq_union hd, cut_degree ha hd hu hv,
      seq_congr (fun z hz => hs.row_join hd hu hv hz)]
    have hr : seq V (row A (insert r (U ∪ V))) = seq V (row A (insert r V)) := by
      rw [union_comm]
      exact seq_congr (fun _ hz => (hs.flip ha).row_join hd.symm hv hu hz)
    rw [hr]
    exact Parts.attach hb ih

def Agree (A B : Adj) (V : Finset ℕ) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, A x y = B x y

theorem Agree.subset (h : Agree A B V) (hu : U ⊆ V) : Agree A B U :=
  fun _ hx _ hy => h _ (hu hx) _ (hu hy)

theorem Agree.row_eq (h : Agree A B V) (hx : x ∈ V) : row A V x = row B V x :=
  sum_congr rfl (h x hx)

theorem Agree.connected (h : Agree A B V) (ha : Nonseparable A V) : Nonseparable B V :=
  ha.mono (fun _ hx _ hy he => by rwa [← h _ hx _ hy])

theorem Division.transfer (h : Division A V b c) (he : Agree A B V) : Division B V b c := by
  induction h with
  | empty => exact .empty
  | isolated hd hs hl _ ih =>
    refine .isolated hd ?_ ((he.subset subset_union_left).connected hl) (ih (he.subset subset_union_right))
    exact fun _ hx _ hy => (he _ (mem_union_left _ hx) _ (mem_union_right _ hy)).symm.trans
      (hs _ hx _ hy)
  | attach hd hu hv hs hl _ ih =>
    refine .attach hd hu hv ?_ ((he.subset (insert_subset_insert _ subset_union_left)).connected hl)
      (ih (he.subset (insert_subset_insert _ subset_union_right)))
    exact fun _ hx _ hy => (he _ (mem_insert_of_mem (mem_union_left _ hx))
      _ (mem_insert_of_mem (mem_union_right _ hy))).symm.trans (hs _ hx _ hy)

theorem seq_take (h : seq V d = x ::ₘ s) :
    ∃ r ∈ V, d r = x ∧ seq (V.erase r) d = s := by
  obtain ⟨r,hr,he⟩ := mem_seq.mp (show x ∈ seq V d by rw [h];simp)
  refine ⟨r,hr,he,?_⟩
  have ht := seq_insert (notMem_erase r V) d
  rw [insert_erase hr,h,he] at ht
  exact (Multiset.cons_inj_right _).mp ht.symm

theorem seq_split (h : seq W d = s+t) :
    ∃ U V : Finset ℕ, W=U ∪ V ∧ Disjoint U V ∧ seq U d=s ∧ seq V d=t := by
  induction s using Multiset.induction_on generalizing W with
  | empty =>
    rw [zero_add] at h
    exact ⟨∅,W,by simp,by simp,rfl,h⟩
  | cons x s ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨r,hr,he,ht⟩ := seq_take h
    obtain ⟨U,V,hv,hd,hu,hw⟩ := ih ht
    have hna := notMem_erase r W
    rw [hv] at hna
    simp at hna
    refine ⟨insert r U,V,?_,?_,?_,hw⟩
    · rw [insert_union,← hv,insert_erase hr]
    · exact disjoint_insert_left.mpr ⟨hna.2,hd⟩
    rw [seq_insert hna.1,he,hu]

end SeparableParts.Graph
