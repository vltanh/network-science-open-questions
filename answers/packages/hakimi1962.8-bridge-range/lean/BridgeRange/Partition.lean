module

public import BridgeRange.Cuts

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V} {b p k : ℕ}

omit [DecidableEq V] in
private theorem even_mass (rest : ∀ x ∈ S, d x % 2 = 0) :
    (∑ x ∈ S, d x) % 2 = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S n ih =>
    rw [sum_insert n]
    have a := rest x (mem_insert_self _ _)
    have t := ih (fun y hy ↦ rest y (mem_insert_of_mem hy))
    omega

private theorem Plan.even (h : Plan (Good d) S b p) (rest : ∀ x ∈ S, d x % 2 = 0) :
    2*p ≤ b := by
  induction h with
  | nil => omega
  | @cons A B u v q dis g _ ih =>
    obtain ⟨e,sum,_⟩ := g.account
    have z := even_mass (d := d) (S := A) (fun x hx ↦ rest x (mem_union_left _ hx))
    have a := ih (fun x hx ↦ rest x (mem_union_right _ hx))
    unfold nz
    split <;> omega

private theorem hubs {j : ℕ} (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y)
    (left : d x = 2*k+1) (right : d y = 2*k+1)
    (rest : ∀ v ∈ S, 2 ≤ d v ∧ d v % 2 = 0) (sum : ∑ v ∈ S, d v = 4*k)
    (pos : 0 < j) (att : Attains d (insert x (insert y S)) j) :
    j = 1 ∧ ∃ A ⊆ S, (∑ v ∈ A, d v) = 2*k := by
  obtain ⟨p,m,c⟩ := decompose att
  rw [show nz j = 1 by simp [nz,pos.ne']] at c
  obtain ⟨A,B,u,v,q,eq,dis,ax,g,t,b,a⟩ := m.extract (mem_insert_self _ _)
  have bx : x ∉ B := disjoint_left.mp dis ax
  have sub (v) (hv : v ∈ B) (n : v ≠ y) : v ∈ S := by
    have q : v ∈ insert x (insert y S) := eq.symm ▸ mem_union_right A hv
    simp only [mem_insert] at q
    rcases q with rfl|rfl|h
    · exact False.elim (bx hv)
    · exact False.elim (n rfl)
    · exact h
  have by' : y ∈ B := by
    by_contra h
    have vq := t.even (fun v hv ↦ (rest v (sub v hv (fun e ↦ h (e ▸ hv)))).2)
    unfold nz at a
    split at a <;> omega
  obtain ⟨C,D,w,l,r,e,cd,cy,z,f,b',a'⟩ := t.extract by'
  have ev : 2*r ≤ l := by
    apply f.even
    intro v hv
    have h : v ∈ B := e.symm ▸ mem_union_right C hv
    have ye : v ≠ y := fun s ↦ disjoint_left.mp cd cy (s ▸ hv)
    exact (rest v (sub v h ye)).2
  have units : u = 1 ∧ w = 1 := by
    unfold nz at a a'
    split_ifs at * <;> omega
  obtain ⟨i,sa,ca⟩ := g.account
  obtain ⟨m,sc,cc⟩ := z.account
  obtain ⟨_,n,sd⟩ := f.account
  have ua := ca x ax
  have wc := cc y cy
  have total := congrArg (fun L : Finset V ↦ ∑ v ∈ L, d v) eq
  simp only [sum_insert (by simp [ne,hx] : x ∉ insert y S),sum_insert hy,
    sum_union dis,left,right,sum] at total
  rw [e,sum_union cd,sa,sc,sd] at total
  refine ⟨by omega,A.erase x,?_,?_⟩
  · intro v hv
    obtain ⟨nx,av⟩ := mem_erase.mp hv
    have ny : v ≠ y := fun e ↦ disjoint_right.mp dis by' (e ▸ av)
    have q : v ∈ insert x (insert y S) := eq.symm ▸ mem_union_left B av
    simpa [nx,ny] using q
  · have := sum_erase_add A d ax
    omega


private theorem hub_side (hx : x ∉ A) (left : d x = 2*k+1)
    (sum : ∑ v ∈ A, d v = 2*k) : Side d (insert x A) := by
  refine ⟨2*k,by rw [sum_insert hx,left,sum]; omega,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · omega
  · have : d v ≤ ∑ z ∈ A, d z := single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
    omega

theorem partition_gap (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y)
    (left : d x = 2*k+1) (right : d y = 2*k+1)
    (rest : ∀ v ∈ S, 2 ≤ d v ∧ d v % 2 = 0) (sum : ∑ v ∈ S, d v = 4*k) :
    (∀ j, Attains d (insert x (insert y S)) j → j ≤ 1) ∧
    (Attains d (insert x (insert y S)) 1 ↔ ∃ A ⊆ S, (∑ v ∈ A, d v) = 2*k) := by
  refine ⟨?_,fun a ↦ (hubs hx hy ne left right rest sum (by decide) a).2,?_⟩
  · intro j a
    by_cases n : j = 0
    · omega
    · exact (hubs hx hy ne left right rest sum (by omega) a).1.le
  · rintro ⟨A,sub,sa⟩
    have n (v) (hv : v ∈ insert x (insert y S)) : 0 < d v := by
      simp only [mem_insert] at hv
      rcases hv with rfl | rfl | h
      · omega
      · omega
      · have := rest v h
        omega
    have sb : ∑ v ∈ S \ A, d v = 2*k := by
      have := sum_sdiff sub (f := d)
      omega
    have xa : x ∉ A := fun h ↦ hx (sub h)
    have ya : y ∉ A := fun h ↦ hy (sub h)
    have split : insert x (insert y S) = insert x A ∪ insert y (S \ A) := by
      ext v
      simp only [mem_insert,mem_union,mem_sdiff]
      have : v ∈ A → v ∈ S := fun h ↦ sub h
      tauto
    have dis : Disjoint (insert x A) (insert y (S \ A)) := by
      rw [disjoint_insert_left,disjoint_insert_right]
      simp [ne,hx,ya]
      exact disjoint_left.mpr fun _ h e ↦ (mem_sdiff.mp e).2 h
    obtain ⟨t,m,a⟩ := (some_bridge (d := d) n).mpr
      ⟨_,_,split,dis,hub_side xa left sa,hub_side (by simp [hy]) right sb⟩
    rw [(hubs hx hy ne left right rest sum m a).1] at a
    exact a

end BridgeRange
