module

public import SeparableParts.Trail

@[expose] public section

open Finset
open scoped Classical

namespace SeparableParts.Graph


variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ}

theorem pin_sum (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    ∑ z ∈ V, pin x y z = 2 := by
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hy']
  have hh : ∑ z ∈ (V.erase x).erase y, pin x y z = 0 := by
    apply sum_eq_zero
    intro z hz
    simp only [mem_erase] at hz
    simp [pin,hz.1,hz.2.1]
  rw [hh]
  simp [pin]

theorem subtract_edge (hm : 0 < m) (hs : ∑ z ∈ V, d z = 2*m)
    (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧
      (∀ z ∈ V, pin x y z ≤ d z) ∧
      ∀ z ∈ V, d z - pin x y z ≤ m-1 := by
  have hn : V.Nonempty := by
    by_contra! h
    simp [h] at hs
    omega
  obtain ⟨x,hx,hmax⟩ := V.exists_max_image d hn
  have hs' := sum_erase_add V d hx
  have hm' := hd x hx
  have hn' : 0 < ∑ z ∈ V.erase x, d z := by omega
  obtain ⟨w,hw,hw'⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hn'
  obtain ⟨y,hy,hy'⟩ := (V.erase x).exists_max_image d ⟨w,hw⟩
  have hp := hw'.trans_le (hy' w hw)
  have hv := mem_of_mem_erase hy
  have hxy := hmax y hv
  refine ⟨x,hx,y,hv,(mem_erase.mp hy).1.symm,?_,?_⟩
  · intro z _
    unfold pin
    split
    · rename_i h
      rcases h with rfl | rfl <;> omega
    omega
  intro z hz
  have hz' := hd z hz
  unfold pin
  split
  · omega
  rename_i h
  have hz'' := mem_erase.mpr ⟨(not_or.mp h).1,hz⟩
  have hl := hy' z hz''
  have hk := sum_erase_add (V.erase x) d hy
  have hb := single_le_sum (f:=d) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨(not_or.mp h).2,hz''⟩)
  omega

theorem matrix_exists {d : ℕ → ℕ} {m : ℕ}
    (hs : ∑ z ∈ V, d z = 2*m) (hd : ∀ z ∈ V, d z ≤ m) :
    ∃ A, Undirected A ∧ ∀ z ∈ V, row A V z = d z := by
  by_cases hm : m=0
  · exact ⟨fun _ _ => 0,⟨fun _ _ => rfl,fun _ => rfl⟩,
      fun z hz => by have := hd z hz; simp [row];omega⟩
  obtain ⟨x,hx,y,hy,hne,hp,he⟩ := subtract_edge (by omega) hs hd
  have ht : ∑ z ∈ V, (d z-pin x y z) = 2*(m-1) := by
    rw [sum_tsub_distrib V hp,hs,pin_sum hx hy hne]
    omega
  obtain ⟨A,hu,hr⟩ := matrix_exists ht he
  refine ⟨plus A (edge x y),hu.plus (edge_ok hne),fun z hz => ?_⟩
  rw [row_plus,hr z hz,edge_row hx hy,Nat.sub_add_cancel (hp z hz)]
termination_by m
decreasing_by omega

theorem core_exists (hn : 3 ≤ V.card) (h : Block (seq V d)) :
    ∃ A, Undirected A ∧ Nonseparable A V ∧ ∀ z ∈ V, row A V z = d z := by
  obtain ⟨m,hm⟩ := h.even
  rw [seq_sum] at hm
  have hl : ∀ z ∈ V, 2 ≤ d z := fun z hz =>
    h.minimum (by rwa [seq_card]) _ (mem_seq.mpr ⟨z,hz,rfl⟩)
  have ht : ∑ z ∈ V, (d z-2) = 2*(m-V.card) := by
    rw [sum_tsub_distrib V (g:=fun _ => 2) hl,hm,sum_const]
    simp
    omega
  have hd : ∀ z ∈ V, d z-2 ≤ m-V.card := by
    intro z hz
    have hmax := h.maximum _ (mem_seq.mpr ⟨z,hz,rfl⟩)
    rw [seq_card,seq_sum,hm] at hmax
    omega
  obtain ⟨A,ha,hA⟩ := matrix_exists ht hd
  obtain ⟨C,hc,hb,hC⟩ := cycle_exists (V:=V) (by omega)
  refine ⟨plus A C,ha.plus hc,hb.mono ?_,?_⟩
  · exact fun i _ j _ hij => hij.trans_le (Nat.le_add_left _ _)
  intro z hz
  rw [row_plus,hA z hz,hC z hz,Nat.sub_add_cancel (hl z hz)]

theorem bundle_exists (hn : V.card = 2) (h : Block (seq V d)) :
    ∃ A, Undirected A ∧ Nonseparable A V ∧ ∀ z ∈ V, row A V z = d z := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hn
  have hp := h.positive _ (mem_seq.mpr ⟨x,by simp,rfl⟩)
  have hu := h.maximum _ (mem_seq.mpr ⟨x,by simp,rfl⟩)
  have hv := h.maximum _ (mem_seq.mpr ⟨y,by simp,rfl⟩)
  rw [seq_sum,seq_card,hn,sum_insert (by simp [hxy]),sum_singleton] at hu hv
  have he : d x = d y := by omega
  let A := fun i j => d x * edge x y i j
  have ha : Undirected A := by
    constructor
    · intro i j
      exact congrArg (d x * ·) ((edge_ok hxy).symm i j)
    intro i
    simp [A,(edge_ok hxy).diag]
  refine ⟨A,ha,⟨hn.ge,?_,?_⟩,?_⟩
  · exact (connected_singleton A y).grow ha (mem_singleton_self _) (by simp [A,edge,hp])
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [erase_insert (by simp [hxy])]
      exact connected_singleton _ _
    rw [show ({x,z} : Finset ℕ) = {z,x} by ext;simp [or_comm],
        erase_insert (by simp [hxy.symm])]
    exact connected_singleton _ _
  intro z hz
  have hr : row A {x,y} z = d x * row (edge x y) {x,y} z := by
    simp only [A,row,sum_insert (by simp [hxy] : x ∉ ({y} : Finset ℕ)),sum_singleton,mul_add]
  rw [hr,edge_row (by simp) (by simp)]
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [pin,he]

theorem block_iff (V : Finset ℕ) (d : ℕ → ℕ) :
    Block (seq V d) ↔ ∃ A, Undirected A ∧ Nonseparable A V ∧
      ∀ z ∈ V, row A V z = d z := by
  constructor
  · intro h
    have hn := h.order
    rw [seq_card] at hn
    rcases hn.eq_or_lt with he | he
    · exact bundle_exists he.symm h
    exact core_exists he h
  rintro ⟨A,ha,hb,hr⟩
  have hs : seq V (row A V) = seq V d := Multiset.map_congr rfl hr
  rw [← hs]
  exact hb.local_test ha

end SeparableParts.Graph
