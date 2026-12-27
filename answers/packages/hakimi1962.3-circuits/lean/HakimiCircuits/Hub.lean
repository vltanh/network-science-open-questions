module

public import HakimiCircuits.Circuits

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

/-- A bijection from graph positions to slots of the prescribed list. -/
structure Labels (V : Finset ℕ) (σ : ℕ → ℕ) : Prop where
  mem : ∀ i ∈ V, σ i ∈ V
  inj : ∀ i ∈ V, ∀ j ∈ V, σ i = σ j → i = j
  onto : ∀ j ∈ V, ∃ i ∈ V, σ i = j

/-- A degree list with the largest degree reserved for a separate hub. -/
structure ListData (d : ℕ → ℕ) (V : Finset ℕ) (h D s : ℕ) : Prop where
  top : ∀ i ∈ V, i < h
  bounds : ∀ i ∈ V, 1 ≤ d i ∧ d i ≤ D
  budget : (∑ i ∈ V, d i) = D+2*s

structure Realizes (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (h D : ℕ) : Prop where
  graph : Undirected A
  labels : Labels V σ
  hub : row A (insert h V) h = D
  degrees : ∀ i ∈ V, row A (insert h V) i = d (σ i)

/-- A candidate on the positions away from the hub. -/
structure Fits (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) (s : ℕ) : Prop where
  graph : Undirected A
  labels : Labels V σ
  edges : mass A V = s
  cap : ∀ i ∈ V, row A V i ≤ d (σ i)

def spare (A : Adj) (V : Finset ℕ) (d σ : ℕ → ℕ) (i : ℕ) :=
  d (σ i) - row A V i

def attach (A : Adj) (V : Finset ℕ) (h : ℕ) (w : ℕ → ℕ) : Adj :=
  fun i j => if i=h then (if j=h then 0 else w j)
    else if j=h then w i else if i ∈ V ∧ j ∈ V then A i j else 0

def score (A : Adj) (σ d : ℕ → ℕ) (V : Finset ℕ) :=
  circuits A V + around A V (spare A V d σ)

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

variable {d σ τ : ℕ → ℕ} {D h : ℕ}

theorem Labels.sum (p : Labels V σ) (f : ℕ → ℕ) :
    ∑ i ∈ V, f (σ i) = ∑ j ∈ V, f j := by
  apply sum_bij (fun i _ => σ i)
  · exact p.mem
  · exact p.inj
  · intro j hj
    obtain ⟨i,hi,he⟩ := p.onto j hj
    exact ⟨i,hi,he⟩
  · intro i _; rfl

theorem ListData.fresh (hd : ListData d V h D s) : h ∉ V :=
  fun hx => lt_irrefl h (hd.top h hx)

theorem attach_graph (hg : Undirected A) (V : Finset ℕ) (h : ℕ) (w : ℕ → ℕ) :
    Undirected (attach A V h w) where
  symm := by
    intro i j
    by_cases hi : i=h <;> by_cases hj : j=h <;> simp [attach,hi,hj,hg.symm i j,and_comm]
  diag := by intro i; by_cases hi : i=h <;> simp [attach,hi,hg.diag]

theorem Realizes.row_split (hd : ListData d V h D s)
    (hr : Realizes A σ d V h D) (hi : i ∈ V) :
    A h i + row A V i = d (σ i) := by
  have he := hr.degrees _ hi
  unfold row at *
  rw [sum_insert hd.fresh,hr.graph.symm i h] at he
  exact he

theorem Realizes.fits (hd : ListData d V h D s) (hr : Realizes A σ d V h D) :
    Fits A σ d V s := by
  have hb : ∑ i ∈ V, (A h i + row A V i) = ∑ i ∈ V, d (σ i) :=
    sum_congr rfl fun i hi => hr.row_split hd hi
  rw [sum_add_distrib,hr.labels.sum,hd.budget] at hb
  have hh := hr.hub
  unfold row at hh
  rw [sum_insert hd.fresh,hr.graph.diag,zero_add] at hh
  have he := hr.graph.mass_eq V
  unfold total at he
  exact ⟨hr.graph,hr.labels,by omega,fun i hi => by have := hr.row_split hd hi;omega⟩

theorem Realizes.count (hd : ListData d V h D s) (hr : Realizes A σ d V h D) :
    circuits A (insert h V) = score A σ d V := by
  rw [circuits_insert A hd.top]
  unfold score
  congr 1
  refine around_congr (fun _ _ _ _ => rfl) ?_
  intro i hi
  have := hr.row_split hd hi
  unfold spare
  omega

theorem Fits.spare_sum (hd : ListData d V h D s) (hf : Fits A σ d V s) :
    ∑ i ∈ V, spare A V d σ i = D := by
  have hh : ∑ i ∈ V, (spare A V d σ i + row A V i) = ∑ i ∈ V, d (σ i) :=
    sum_congr rfl fun i hi => Nat.sub_add_cancel (hf.cap i hi)
  rw [sum_add_distrib,hf.labels.sum,hd.budget] at hh
  have he := hf.graph.mass_eq V
  rw [hf.edges] at he
  unfold total at he
  omega

theorem attach_agrees {w : ℕ → ℕ} (hh : h ∉ V) :
    ∀ i ∈ V, ∀ j ∈ V, attach A V h w i j = A i j := by
  intro i hi j hj
  simp [attach,ne_of_mem_of_not_mem hi hh,ne_of_mem_of_not_mem hj hh,hi,hj]

theorem Fits.complete (hd : ListData d V h D s) (hf : Fits A σ d V s) :
    Realizes (attach A V h (spare A V d σ)) σ d V h D := by
  have hg := attach_graph hf.graph V h (spare A V d σ)
  refine ⟨hg,hf.labels,?_,?_⟩
  · unfold row
    rw [sum_insert hd.fresh,hg.diag,zero_add,← hf.spare_sum hd]
    apply sum_congr rfl
    intro i hi
    simp [attach,ne_of_mem_of_not_mem hi hd.fresh]
  · intro i hi
    unfold row
    rw [sum_insert hd.fresh]
    have hi' : i ≠ h := ne_of_mem_of_not_mem hi hd.fresh
    have he : ∀ j ∈ V, attach A V h (spare A V d σ) i j = A i j :=
      attach_agrees hd.fresh i hi
    rw [sum_congr rfl he]
    simp only [attach,hi',ite_false,ite_true]
    exact Nat.sub_add_cancel (hf.cap i hi)

theorem attach_count (hd : ListData d V h D s) (A : Adj) (σ : ℕ → ℕ) :
    circuits (attach A V h (spare A V d σ)) (insert h V) = score A σ d V := by
  rw [circuits_insert _ hd.top,circuits_congr (attach_agrees hd.fresh)]
  unfold score
  congr 1
  apply around_congr (attach_agrees hd.fresh)
  intro i hi
  simp [attach,ne_of_mem_of_not_mem hi hd.fresh]

theorem score_iff (hd : ListData d V h D s) :
    (∃ A σ, Realizes A σ d V h D ∧ circuits A (insert h V) = k) ↔
    (∃ A σ, Fits A σ d V s ∧ score A σ d V = k) := by
  constructor
  · rintro ⟨A,σ,hr,hk⟩
    exact ⟨A,σ,hr.fits hd,(hr.count hd).symm.trans hk⟩
  · rintro ⟨A,σ,hf,hk⟩
    exact ⟨_,_,hf.complete hd,(attach_count hd A σ).trans hk⟩

end HakimiCircuits
