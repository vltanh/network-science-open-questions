module

public import PathCover.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

private def Witness (G F : Arc V) (m : ℕ) (u v : V) (p : Box V) :=
  Tight G m p ∧ u ∈ p.1 ∧ v ∈ p.2 ∧
    ∀ x ∈ p.1, ∀ y ∈ p.2, F x y → x = u ∧ y = v

private theorem flipWitness {G F : Arc V} {m : ℕ} {u v : V} {p : Box V}
    (hs : ∀ ⦃x y⦄, G x y → G y x) (hf : ∀ ⦃x y⦄, F x y → F y x)
    (h : Witness G F m u v p) : Witness G F m v u (p.2, p.1) := by
  obtain ⟨⟨⟨ha, hb, he⟩, hm⟩, hu, hv, hw⟩ := h
  refine ⟨⟨⟨hb, ha, ?_⟩, ?_⟩, hv, hu, ?_⟩
  · intro x hx y hy
    exact ⟨(he y hy x hx).1.symm, fun hxy ↦ (he y hy x hx).2 (hs hxy)⟩
  · simpa [spanOf, add_comm] using hm
  · intro x hx y hy hxy
    exact (hw y hy x hx (hf hxy)).symm

private theorem shortGap {G F : Arc V} {m : ℕ} (hb : Bound G m) (hc : Spans G F m)
    (p : Box V) (hp : Gap G p) (hn : ¬ Cuts F p) : spanOf p < m := by
  exact lt_of_le_of_ne (hb p hp) (fun he ↦ hn (hc p ⟨hp, he⟩))

private theorem adjacentWitness {G F : Arc V} {m : ℕ} {u v w : V} {p q : Box V}
    (hb : Bound G m) (hc : Spans G F m)
    (hp : Witness G F m u v p) (hq : Witness G F m u w q)
    (huv : F u v) (huw : F u w) (hne : v ≠ w) : #q.2 < #p.1 := by
  obtain ⟨⟨⟨_, _, ep⟩, mp⟩, up, vp, wp⟩ := hp
  obtain ⟨⟨⟨_, _, eq⟩, mq⟩, uq, wq, wq'⟩ := hq
  have vd : v ∉ q.2 := fun h ↦ hne (wq' u uq v h huv).2
  have wb : w ∉ p.2 := fun h ↦ hne (wp u up w h huw).2.symm
  have eb : (p.2 ∪ q.2).Nonempty := ⟨v, mem_union_left _ vp⟩
  have bound : 1 + #(p.2 ∪ q.2) ≤ m := by
    have he : EmptyOn G ({u}, p.2 ∪ q.2) := by
      intro x hx y hy
      obtain rfl := mem_singleton.mp hx
      exact (mem_union.mp hy).elim (ep _ up y) (eq _ uq y)
    simpa [spanOf] using hb ({u}, p.2 ∪ q.2) ⟨singleton_nonempty _, eb, he⟩
  unfold spanOf at mp mq
  have h₁ := card_union_add_card_inter p.1 q.1
  have h₂ := card_union_add_card_inter p.2 q.2
  by_cases h : 0 < #(p.2 ∩ q.2)
  · have big : spanOf (high p q) < m := by
      refine shortGap hb hc _ ⟨⟨u, mem_union_left _ up⟩, card_pos.mp h, ?_⟩ ?_
      · intro x hx y hy
        obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
        exact (mem_union.mp hx).elim (fun t ↦ ep x t y hy₁) (fun t ↦ eq x t y hy₂)
      · rintro ⟨x, hx, y, hy, hxy⟩
        obtain ⟨hy₁, hy₂⟩ := mem_inter.mp hy
        rcases mem_union.mp hx with hxp | hxq
        · exact vd ((wp x hxp y hy₁ hxy).2 ▸ hy₂)
        · exact wb ((wq' x hxq y hy₂ hxy).2 ▸ hy₁)
    simp only [spanOf, high] at big
    have size := card_erase_of_mem (mem_inter.mpr ⟨up, uq⟩)
    have small : spanOf ((p.1 ∩ q.1).erase u, p.2 ∪ q.2) < m := by
      refine shortGap hb hc _ ⟨card_pos.mp (by dsimp; omega), eb, ?_⟩ ?_
      · intro x hx y hy
        obtain ⟨hx₁, hx₂⟩ := mem_inter.mp (mem_of_mem_erase hx)
        exact (mem_union.mp hy).elim (ep x hx₁ y) (eq x hx₂ y)
      · rintro ⟨x, hx, y, hy, hxy⟩
        obtain ⟨hx₁, hx₂⟩ := mem_inter.mp (mem_of_mem_erase hx)
        apply ne_of_mem_erase hx
        exact (mem_union.mp hy).elim (fun t ↦ (wp x hx₁ y t hxy).1)
          (fun t ↦ (wq' x hx₂ y t hxy).1)
    simp only [spanOf] at small
    omega
  · omega

private def arcCount [Fintype V] (F : Arc V) :=
  #(univ.filter fun e : V × V ↦ F e.1 e.2)

private theorem arcCount_lt [Fintype V] {D F : Arc V} {u v : V}
    (h : ∀ x y, D x y → F x y) (hf : F u v) (hd : ¬ D u v) : arcCount D < arcCount F := by
  apply card_lt_card
  refine ⟨fun e he ↦ mem_filter.mpr ⟨mem_univ e, h _ _ (mem_filter.mp he).2⟩, ?_⟩
  exact fun sub ↦ hd (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ (u,v), hf⟩))).2

private theorem orientedWitness {G F : Arc V} {m : ℕ} {u v : V} {p : Box V}
    (ht : Tight G m p) (hu : u ∈ p.1) (hv : v ∈ p.2)
    (hw : ∀ x ∈ p.1, ∀ y ∈ p.2, F x y → (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    Witness G F m u v p := by
  refine ⟨ht, hu, hv, ?_⟩
  intro x hx y hy hxy
  exact (hw x hx y hy hxy).resolve_right (fun e ↦ (ht.1.2.2 x hx v hv).1 e.1)

private theorem minimalCover [Fintype V] (G H : Arc V) (m : ℕ)
    (hs : ∀ ⦃x y⦄, G x y → G y x) (hh : ∀ ⦃x y⦄, H x y → H y x)
    (hc : Spans G H m) :
    ∃ F : Arc V, (∀ x y, F x y → H x y) ∧ (∀ ⦃x y⦄, F x y → F y x) ∧ Spans G F m ∧
      ∀ u v, F u v → ∃ p, Witness G F m u v p := by
  let Good (F : Arc V) :=
    (∀ x y, F x y → H x y) ∧ (∀ ⦃x y⦄, F x y → F y x) ∧ Spans G F m
  have existsCover : ∃ n, ∃ F, Good F ∧ arcCount F = n :=
    ⟨_, H, ⟨fun _ _ h ↦ h, hh, hc⟩, rfl⟩
  obtain ⟨F, ⟨sub, sym, spans⟩, hsize⟩ := Nat.find_spec existsCover
  refine ⟨F, sub, sym, spans, ?_⟩
  intro u v huv
  let R (x y : V) := (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  let D : Arc V := fun x y ↦ F x y ∧ ¬ R x y
  have no : ¬ Spans G D m := by
    intro hd
    have hd' : Good D := by
      refine ⟨fun x y h ↦ sub x y h.1, ?_, hd⟩
      intro x y h
      refine ⟨sym h.1, fun e ↦ h.2 ?_⟩
      exact e.elim (fun t ↦ Or.inr t.symm) (fun t ↦ Or.inl t.symm)
    have strict : arcCount D < arcCount F :=
      arcCount_lt (fun _ _ h ↦ h.1) huv (fun h ↦ h.2 (Or.inl ⟨rfl, rfl⟩))
    rw [hsize] at strict
    exact (Nat.not_le_of_lt strict) (Nat.find_min' existsCover ⟨D, hd', rfl⟩)
  unfold Spans at no
  obtain ⟨p, ht, hmiss⟩ := not_forall.mp no |>.imp (fun _ h ↦ not_imp.mp h)
  have hw (x : V) (hx : x ∈ p.1) (y : V) (hy : y ∈ p.2) (hxy : F x y) : R x y :=
    by_contra fun h ↦ hmiss ⟨x, hx, y, hy, hxy, h⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := spans p ht
  rcases hw x hx y hy hxy with h | h
  · exact ⟨p, orientedWitness ht (h.1 ▸ hx) (h.2 ▸ hy) hw⟩
  · refine ⟨(p.2, p.1), flipWitness hs sym (orientedWitness ht (h.1 ▸ hx) (h.2 ▸ hy) ?_)⟩
    exact fun i hi j hj h' ↦ (hw i hi j hj h').symm

private theorem shortWalk {G F : Arc V} {m : ℕ} (hb : Bound G m)
    (hs : ∀ ⦃x y⦄, G x y → G y x) (sym : ∀ ⦃x y⦄, F x y → F y x)
    (spans : Spans G F m) (crit : ∀ u v, F u v → ∃ p, Witness G F m u v p) :
    Short F m := by
  have tail (n : ℕ) (x : ℕ → V) (h : ∀ i ≤ n, F (x i) (x (i+1)))
      (t : ∀ i < n, x i ≠ x (i+2)) (p : Box V) (w : Witness G F m (x 0) (x 1) p) :
      n < #p.2 := by
    induction n generalizing x p with
    | zero => exact card_pos.mpr w.1.1.2.1
    | succ n ih =>
      have e := h 1 (by omega)
      obtain ⟨q,hq⟩ := crit _ _ e
      have lt : #q.2 < #p.2 := adjacentWitness hb spans (flipWitness hs sym w) hq
        (sym (h 0 (by omega))) e (t 0 (by omega))
      have r := ih (fun i => x (i+1)) (fun i hi => h (i+1) (by omega))
        (fun i hi => t (i+1) (by omega)) q hq
      omega
  intro n x h t
  obtain ⟨p,w⟩ := crit _ _ (h 0 (by omega))
  have b := tail n x h t p w
  have a := card_pos.mpr w.1.1.1
  have e := w.1.2
  unfold spanOf at e
  omega

/-- A minimal cover of degree at most two is a forest of short paths. See `lem:prune`. -/
theorem prune (V : Type) [Fintype V] (G H : Arc V) (m : ℕ)
    (hs : (∀ ⦃x y⦄, G x y → G y x)) (hb : Bound G m) (hh : (∀ ⦃x y⦄, H x y → H y x))
    (hn : Fresh G H) (hc : Spans G H m)
    (hd : ∀ x y z w, H x y → H x z → H x w → y = z ∨ y = w ∨ z = w) :
    ∃ F : Arc V, (∀ x y, F x y → H x y) ∧ (∀ ⦃x y⦄, F x y → F y x) ∧ Spans G F m ∧ Linear F ∧ Short F m := by
  obtain ⟨F, sub, sym, spans, crit⟩ := minimalCover G H m hs hh hc
  refine ⟨F, sub, sym, spans, ⟨?_, ?_⟩, shortWalk hb hs sym spans crit⟩
  · exact fun x y z w hy hz hw ↦ hd x y z w (sub x y hy) (sub x z hz) (sub x w hw)
  intro S hS
  by_contra! bad
  let candidate (p : Box V) :=
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ F u v ∧ Witness G F m u v p
  have existsShore : ∃ n, ∃ p, candidate p ∧ #p.1 = n := by
    obtain ⟨x, hx⟩ := hS
    obtain ⟨y, hy, z, hz, hxy, _, _⟩ := bad x hx
    obtain ⟨p, hp⟩ := crit x y hxy
    exact ⟨_, p, ⟨x, hx, y, hy, (hn x y (sub x y hxy)).1, hxy, hp⟩, rfl⟩
  obtain ⟨p, ⟨u, hu, v, _, _, huv, hp⟩, hmin⟩ := Nat.find_spec existsShore
  have other : ∃ w ∈ S, F u w ∧ v ≠ w := by
    obtain ⟨y, hy, z, hz, huy, huz, hne⟩ := bad u hu
    by_cases h : v = y
    · exact ⟨z, hz, huz, h ▸ hne⟩
    · exact ⟨y, hy, huy, h⟩
  obtain ⟨w, hw, huw, hne⟩ := other
  obtain ⟨q, hq⟩ := crit u w huw
  have smaller := adjacentWitness hb spans hp hq huv huw hne
  rw [hmin] at smaller
  have small : candidate (q.2, q.1) :=
    ⟨w, hw, u, hu, (hn u w (sub u w huw)).1.symm, sym huw, flipWitness hs sym hq⟩
  exact (Nat.not_le_of_lt smaller) (Nat.find_min' existsShore ⟨_, small, rfl⟩)

end PathCover
