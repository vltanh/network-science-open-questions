module

public import HakimiCircuits.Line

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

def plus (A B : Adj) : Adj := fun x y => A x y + B x y

def edge (x y : ℕ) : Adj := fun u v =>
  if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then 1 else 0

def pin (x y z : ℕ) : ℕ := if z=x ∨ z=y then 1 else 0

variable {A B : Adj} {U V W : Finset ℕ} {d f : ℕ → ℕ} {x y m : ℕ}

theorem row_plus : row (plus A B) V x = row A V x + row B V x := by
  simp [row,plus,sum_add_distrib]

theorem Undirected.plus (h : Undirected A) (h' : Undirected B) :
    Undirected (HakimiCircuits.plus A B) := by
  constructor
  · intro x y
    rw [HakimiCircuits.plus,h.symm x,h'.symm x]
    rfl
  intro x
  simp [HakimiCircuits.plus,h.diag,h'.diag]

theorem edge_ok (h : x ≠ y) : Undirected (edge x y) := by
  constructor
  · intro i j
    unfold edge
    split_ifs <;> tauto
  intro i
  simp only [edge]
  split_ifs <;> grind

theorem edge_row (hx : x ∈ V) (hy : y ∈ V) (z : ℕ) :
    row (edge x y) V z = pin x y z := by
  unfold row
  by_cases h : z=x
  · subst z
    rw [sum_eq_single_of_mem y hy]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  by_cases h' : z=y
  · subst z
    rw [sum_eq_single_of_mem x hx]
    · simp [edge,pin]
    intro b _ hb
    unfold edge
    split_ifs <;> grind
  rw [sum_eq_zero (fun i _ => by simp [edge,h,h'])]
  simp [pin,h,h']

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

variable {s h D k : ℕ} {σ : ℕ → ℕ}

theorem realization (hd : ListData d V h D s) :
    ∃ A, Realizes A id d V h D := by
  let f := fun i => if i=h then D else d i
  have fe (i) (hi : i ∈ V) : f i = d i := ite_eq_right (ne_of_mem_of_not_mem hi hd.fresh)
  have eq : ∑ i ∈ insert h V, f i = 2*(D+s) := by
    rw [sum_insert hd.fresh,sum_congr (s₂:=V) (g:=d) rfl fe,hd.budget]
    have hf : f h = D := ite_eq_left rfl
    omega
  have cap : ∀ i ∈ insert h V, f i ≤ D+s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [f]
    rw [fe _ hi]
    exact (hd.bounds i hi).2.trans (by omega)
  obtain ⟨A,hg,hs⟩ := matrix_exists eq cap
  refine ⟨A,hg,⟨fun _ hi => hi,fun _ _ _ _ he => he,fun i hi => ⟨i,hi,rfl⟩⟩,
    (hs h (mem_insert_self h V)).trans (ite_eq_left rfl),?_⟩
  intro i hi
  exact (hs i (mem_insert_of_mem hi)).trans (fe i hi)

theorem realizes_mass (hd : ListData d V h D s) (hr : Realizes A σ d V h D) :
    mass A (insert h V) = D+s := by
  have hh := hr.graph.own (mem_insert_self h V)
  rw [erase_insert hd.fresh,hr.hub] at hh
  rw [mass_extend hr.graph hd.top,hh,(hr.fits hd).edges]

theorem optimum_exists (up : Bool) (hd : ListData d V h D s) :
    ∃ A σ, Optimal up A σ d V h D := by
  let W := (range (2*peak (D+s)+1)).filter (fun x =>
    ∃ A σ, Realizes A σ d V h D ∧ circuits A (insert h V) = x)
  have inW (A σ) (hr : Realizes A σ d V h D) : circuits A (insert h V) ∈ W := by
    have hp := circuit_peak hr.graph (insert h V)
    rw [realizes_mass hd hr] at hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨A,σ,hr,rfl⟩⟩
  obtain ⟨A,hr⟩ := realization hd
  have hn : W.Nonempty := ⟨_,inW A id hr⟩
  have pick : ∃ x ∈ W, ∀ y ∈ W, Improves up y x := by
    cases up
    · exact ⟨_,W.min'_mem hn,fun y hy => min'_le W y hy⟩
    · exact ⟨_,W.max'_mem hn,fun y hy => le_max' W y hy⟩
  obtain ⟨x,hx,hopt⟩ := pick
  obtain ⟨B,τ,hb,rfl⟩ := (mem_filter.mp hx).2
  exact ⟨B,τ,hb,fun C ρ hc => hopt _ (inW C ρ hc)⟩

end HakimiCircuits
