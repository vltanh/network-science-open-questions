module

public import SafeSwitches.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}

theorem Legal.parts (h : Legal W G u v x y) (hs : Simple G) :
    x ∈ W ∧ y ∈ W ∧ x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧
    G u x ∧ ¬G v x ∧ G v y ∧ ¬G u y := by
  obtain ⟨_,_,_,a,b⟩ := h
  obtain ⟨xu,xv,_⟩ := clash hs a
  obtain ⟨yv,yu,_⟩ := clash hs b
  rw [mem_only] at a b
  grind

theorem Legal.afterX (h : Legal W G u v x y) (hs : Simple G) :
    nbr W (swapEdges G u v x y) x = insert v ((nbr W G x).erase u) := by
  obtain ⟨_,_,xu,xv,yu,yv,xy,ux,vx,vy,uy⟩ := h.parts hs
  have hw := h.1
  have vw := h.2.1
  have uv := h.2.2.1
  ext a
  simp only [mem_nbr,mem_insert,mem_erase,swapEdges,shift,plus,minus,ends]
  grind

theorem Legal.other (_h : Legal W G u v x y) (a : z ≠ u)
    (b : z ≠ v) (c : z ≠ x) (d : z ≠ y) (w : V) :
    G z w ↔ swapEdges G u v x y z w := by
  simp only [swapEdges,shift,plus,minus,ends]
  grind

theorem eq_card_replace (h : B = insert x (A.erase y)) (hx : x ∉ A)
    (hy : y ∈ A) : A.card = B.card := by
  have he : x ∉ A.erase y := fun e => hx (mem_of_mem_erase e)
  rw [h,card_insert_of_notMem he,card_erase_add_one hy]

theorem Legal.preserves (h : Legal W G u v x y) (hs : Simple G) :
    Same W G (swapEdges G u v x y) := by
  obtain ⟨xw,yw,xu,xv,yu,yv,xy,ux,vx,vy,uy⟩ := h.parts hs
  have hw := h.1
  have vw := h.2.1
  have uv := h.2.2.1
  constructor
  · intro a _
    unfold degree
    by_cases au : a = u
    · subst a
      apply eq_card_replace (x := y) (y := x) _
        (fun e => uy (mem_nbr.mp e).2) (mem_nbr.mpr ⟨xw,ux⟩)
      ext w
      simp only [mem_nbr,mem_insert,mem_erase,swapEdges,shift,plus,minus,ends]
      grind
    by_cases av : a = v
    · subst a
      apply eq_card_replace (x := x) (y := y) _
        (fun e => vx (mem_nbr.mp e).2) (mem_nbr.mpr ⟨yw,vy⟩)
      ext w
      simp only [mem_nbr,mem_insert,mem_erase,swapEdges,shift,plus,minus,ends]
      grind
    by_cases ax : a = x
    · subst a
      exact eq_card_replace (h.afterX hs) (fun e => vx (hs.1 _ _ (mem_nbr.mp e).2))
        (mem_nbr.mpr ⟨hw,hs.1 _ _ ux⟩)
    by_cases ay : a = y
    · subst a
      apply eq_card_replace (x := u) (y := v) _
        (fun e => uy (hs.1 _ _ (mem_nbr.mp e).2)) (mem_nbr.mpr ⟨vw,hs.1 _ _ vy⟩)
      ext w
      simp only [mem_nbr,mem_insert,mem_erase,swapEdges,shift,plus,minus,ends]
      grind
    congr 1
    ext w
    simp only [mem_nbr,h.other au av ax ay]
  · intro a ha
    exact h.other (fun e => ha (e.symm ▸ hw)) (fun e => ha (e.symm ▸ vw))
      (fun e => ha (e.symm ▸ xw)) (fun e => ha (e.symm ▸ yw))

omit [DecidableEq V] in
theorem Same.refl (W : Finset V) (G : Graph V) : Same W G G :=
  ⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl⟩

omit [DecidableEq V] in
theorem Same.symm (h : Same W G H) : Same W H G :=
  ⟨fun _ m => (h.1 _ m).symm,fun _ m _ => (h.2 _ m _).symm⟩

omit [DecidableEq V] in
theorem Same.trans (h : Same W G H) (e : Same W H L) : Same W G L :=
  ⟨fun _ m => (h.1 _ m).trans (e.1 _ m), fun _ m _ => (h.2 _ m _).trans (e.2 _ m _)⟩

omit [DecidableEq V] in
theorem Same.degrees (h : Same W G H) : degree W G = degree W H := by
  funext a
  by_cases m : a ∈ W
  · exact h.1 _ m
  unfold degree
  congr 1
  ext b
  simp only [mem_nbr,h.2 _ m _]

theorem Route.spec {n : ℕ} (h : Route W k G H n) :
    Good W k G ∧ Good W k H ∧ Same W G H := by
  induction h with
  | stay g => exact ⟨g,g,Same.refl _ _⟩
  | move g l a => exact ⟨g,a,l.preserves g.1⟩
  | back _ ih => exact ⟨ih.2.1,ih.1,ih.2.2.symm⟩
  | join _ _ i j => exact ⟨i.1,j.2.1,i.2.2.trans j.2.2⟩

theorem missing_exists (ha : A.card = B.card) (hv : v ∈ A) (nv : v ∉ B) :
    ∃ u ∈ B, u ∉ A := by
  by_contra no
  have sub : B ⊆ A := by
    intro u m
    exact Classical.byContradiction fun g => no ⟨u,m,g⟩
  exact nv ((eq_of_subset_of_card_le sub ha.le).symm ▸ hv)

/-- Any prescribed top neighbourhood is reachable at the cost of its missing ties. See `thm:normalize`. -/
theorem normalize (W : Finset V) (q : ℕ) (G : Graph V) (x : V) (A : Finset V)
    (hg : Good W (q+1) G) (hx : x ∈ W) (ha : Top W (degree W G) x A) :
    ∃ H, Route W (q+1) G H (A \ nbr W G x).card ∧ nbr W H x = A := by
  generalize hsize : (A \ nbr W G x).card = n
  induction n generalizing G with
  | zero =>
    have sub : A ⊆ nbr W G x := by
      intro a m
      by_contra no
      have p := card_pos.mpr (show (A \ nbr W G x).Nonempty from
        ⟨_, mem_sdiff.mpr ⟨m,no⟩⟩)
      omega
    exact ⟨G, .stay hg, (eq_of_subset_of_card_le sub (le_of_eq ha.2.1.symm)).symm⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.zero_lt_of_lt (Nat.lt_of_lt_of_eq
      (Nat.lt_succ_self n) hsize.symm))
    obtain ⟨va,vn⟩ := mem_sdiff.mp hv
    obtain ⟨u,un,na⟩ := missing_exists ha.2.1 va vn
    obtain ⟨uw,xu⟩ := mem_nbr.mp un
    obtain ⟨vx,vw⟩ := mem_erase.mp (ha.1 va)
    have xx : u ≠ x := fun e => hg.1.2 x (e ▸ xu)
    have d := ha.2.2 u (mem_erase.mpr ⟨xx,uw⟩) na v va
    have xm : x ∈ only W G u v := mem_only.mpr
      ⟨hx,vx.symm,hg.1.1 _ _ xu,fun e => vn (mem_nbr.mpr ⟨vw,hg.1.1 _ _ e⟩)⟩
    obtain ⟨y,leg,g⟩ := transfer W q G u v x hg uw vw xm d
    have h' : Top W (degree W (swapEdges G u v x y)) x A := by
      rw [← (leg.preserves hg.1).degrees]
      exact ha
    have eq : A \ nbr W (swapEdges G u v x y) x = (A \ nbr W G x).erase v := by
      rw [leg.afterX hg.1]
      ext a
      simp only [mem_sdiff,mem_insert,mem_erase]
      grind
    have size : (A \ nbr W (swapEdges G u v x y) x).card = n := by
      rw [eq]
      have := card_erase_add_one (mem_sdiff.mpr ⟨va,vn⟩)
      omega
    obtain ⟨K,p,o⟩ := ih _ g h' size
    rw [Nat.add_comm n 1]
    exact ⟨K, .join (.move hg leg g) p, o⟩

end SafeSwitches
