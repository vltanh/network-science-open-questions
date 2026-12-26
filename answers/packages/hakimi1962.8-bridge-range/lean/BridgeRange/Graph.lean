module

public import BridgeRange.Defs

public section

namespace BridgeRange

open Finset
variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S A B : Finset V}
  {E F : List (V × V)} {x y : V}

@[simp] theorem degree_cons {a : V} : degree ((x,y)::E) a =
    (if x = a then 1 else 0) + (if y = a then 1 else 0) + degree E a := by
  simp [degree]

@[simp] theorem degree_append : degree (E ++ F) x = degree E x + degree F x := by
  simp [degree]

theorem outside (w : Within E S) (hx : x ∉ S) : degree E x = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨x',y'⟩ := e
    obtain ⟨h,k,_⟩ := w (x',y') (by simp)
    have a : x' ≠ x := fun e ↦ hx (e ▸ h)
    have b : y' ≠ x := fun e ↦ hx (e ▸ k)
    simp [a,b,ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))]

theorem mass (w : Within E S) : (∑ v ∈ S, degree E v) = 2*E.length := by
  induction E with
  | nil => simp [degree]
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy,_⟩ := w (x,y) (by simp)
    change x ∈ S at hx
    change y ∈ S at hy
    have h := ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))
    simp [sum_add_distrib,hx,hy,h,Nat.mul_add,add_comm]

theorem upper (w : Within E S) : degree E x ≤ E.length := by
  induction E with
  | nil => exact le_rfl
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    have ne : u ≠ v := (w (u,v) (by simp)).2.2
    have := ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))
    rw [degree_cons,List.length_cons]
    split_ifs <;> first | omega | grind


theorem Within.append (a : Within E A) (b : Within F B) : Within (E ++ F) (A ∪ B) := by
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨u,v,t⟩ := a e h
    exact ⟨mem_union_left _ u,mem_union_left _ v,t⟩
  · obtain ⟨u,v,t⟩ := b e h
    exact ⟨mem_union_right _ u,mem_union_right _ v,t⟩

omit [DecidableEq V] in
theorem Within.mono (a : Within E A) (h : A ⊆ B) : Within E B := by
  intro e he
  obtain ⟨u,v,t⟩ := a e he
  exact ⟨h u,h v,t⟩

omit [DecidableEq V] in
theorem Within.cons (a : Within E S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    Within ((x,y)::E) S := by
  intro e he
  rcases List.mem_cons.mp he with rfl | h
  · exact ⟨hx,hy,ne⟩
  · exact a e h

omit [DecidableEq V] in
theorem Within.perm (w : Within E S) (h : E.Perm F) : Within F S :=
  fun e he ↦ w e (h.mem_iff.mpr he)

theorem degree_perm (h : E.Perm F) (z : V) : degree E z = degree F z :=
  (h.map _).sum_eq

section Cuts
omit [DecidableEq V]

@[simp] theorem cut_cons {e : V × V} {f : V → Bool} :
    cut (e::E) f = cross f e + cut E f := by simp [cut]

@[simp] theorem cut_append {f : V → Bool} : cut (E ++ F) f = cut E f + cut F f := by
  simp [cut]

theorem cut_perm (h : E.Perm F) (f : V → Bool) : cut E f = cut F f :=
  (h.map _).sum_eq

theorem bridges_perm (h : E.Perm F) : bridges E = bridges F := by
  classical
  have eq : Bridge E = Bridge F := by
    funext e
    simp only [Bridge,cut_perm h]
  unfold bridges
  rw [eq]
  exact (h.map _).sum_eq

theorem cut_congr (w : Within E S) {f g : V → Bool} (eq : ∀ x ∈ S, f x = g x) :
    cut E f = cut E g := by
  unfold cut
  congr 1
  apply List.map_congr_left
  intro e h
  obtain ⟨a,b,_⟩ := w e h
  simp [cross, eq _ a, eq _ b]

theorem cut_zero (w : Within E S) {f : V → Bool} {u : Bool}
    (eq : ∀ x ∈ S, f x = u) : cut E f = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨a,b,_⟩ := w e (by simp)
    have h := ih (fun z hz ↦ w z (List.mem_cons_of_mem _ hz))
    simp [cross, eq _ a, eq _ b,h]

theorem cost_le {e : V × V} (h : e ∈ E) (f : V → Bool) : cross f e ≤ cut E f := by
  induction E with
  | nil => simp at h
  | cons a E ih =>
    rw [cut_cons]
    rcases List.mem_cons.mp h with rfl | he
    · omega
    · exact (ih he).trans (Nat.le_add_left _ _)

theorem Robust.noBridges (r : Robust E S) (w : Within E S) : bridges E = 0 := by
  classical
  unfold bridges
  suffices h : ∀ e ∈ E, ¬Bridge E e by
    rw [List.map_congr_left (g := fun _ ↦ (0 : ℕ)) (fun e he ↦ ite_eq_right (h e he))]
    simp
  intro e he hb
  obtain ⟨f,c,k⟩ := hb
  obtain ⟨x,y,_⟩ := w e he
  have diff : f e.1 ≠ f e.2 := by simpa [cross] using c
  have := r f _ x _ y diff
  omega

end Cuts

theorem cut_at (w : Within E S) (x : V) : cut E (fun v ↦ decide (v = x)) = degree E x := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨u,v⟩ := e
    have ne : u ≠ v := (w (u,v) (by simp)).2.2
    rw [cut_cons, degree_cons, ih (fun e he ↦ w e (List.mem_cons_of_mem _ he))]
    by_cases hu : u = x
    · subst u
      simp [cross,Ne.symm ne]
    · by_cases hv : v = x <;> simp [cross,hu,hv]

theorem robust_lower (w : Within E S) (r : Robust E S) (size : 2 ≤ S.card) (hx : x ∈ S) :
    2 ≤ degree E x := by
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (by omega : 1 < S.card) x
  rw [← cut_at w]
  exact r _ _ hx _ hy (by simp [ne])

end BridgeRange
