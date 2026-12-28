module

public import BipartiteWalk.Packet

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace BipartiteWalk

variable {V : Type} [LinearOrder V] {c : V → Bool} {s : Finset V}
  {p : V → V} {x y z a b u v : V} [Fintype V] {k : Mode} {w : V × V} {f : State V} {e : Step V}

lemma mem_moves : (k,z,y) ∈ moves c s x ↔
    z ∈ parents c s x k ∧ y ∉ s ∧ c y = !shade c x k := by
  have h : k ∈ ({Mode.direct,.via,.same} : Finset Mode) := by cases k <;> simp
  simp only [moves,mem_biUnion,mem_image,Prod.mk.injEq,exists_eq_right_right,
    mem_product,inside,mem_filter,mem_compl]
  grind

lemma mem_outputs : (e,f,w) ∈ outputs c s x ↔
    e ∈ moves c s x ∧ f ∈ decorated c (insert e.2.2 s) e.2.2 ∧ w ∈ spare c s x e.1 := by
  simp [outputs,targets]

omit [LinearOrder V] [Fintype V] in
lemma parent_spec (hx : x ∈ s) (hz : z ∈ parents c s x k) :
    z ∈ s ∧ c z = shade c x k := by
  cases k <;> simp [parents,inside,shade] at * <;> grind

lemma step_spec (hx : x ∈ s) (he : (k,z,y) ∈ moves c s x) :
    y ∉ s ∧ z ∈ s ∧ c z = !c y := by
  obtain ⟨h,hy,hc⟩ := mem_moves.mp he
  obtain ⟨hz,hz'⟩ := parent_spec hx h
  exact ⟨hy,hz,by simp [hc,hz']⟩

lemma emit (hp : Forest c s p) (hx : x ∈ s)
    (ho : Offered c s p x (k,(a,b),w)) (hy : gate s p (tip c s p a b) = y) :
    ((k,p y,y),(close p y,b,a),w) ∈ outputs c s x := by
  obtain ⟨hr,hz,hw⟩ := ho
  change p (gate s p (tip c s p a b)) ∈ parents c s x k at hz
  rw [hy] at hz
  obtain ⟨hin,he⟩ := parent_spec hx hz
  have hgate : y ∉ s := hy ▸ (gate_spec hp _).outside (readyOutside hp hr)
  have hcol := hp.2.1 y hgate
  have ha : c a = c (p y) := by rw [← hy]; exact (readyColor hr).symm
  have hb : c b = c y := by simp [hr.1,ha,hcol]
  refine mem_outputs.mpr ⟨mem_moves.mpr ⟨hz,hgate,?_⟩,mem_decorated.mpr
    ⟨prune hp hgate hin,(reveal hp hgate hin ha hb).mpr ⟨hr,hy⟩⟩,hw⟩
  simp [← he,hcol]

lemma pull (hp : Forest c s p) (hx : x ∈ s)
    (ho : ((k,p y,y),(close p y,b,a),w) ∈ outputs c s x) :
    Offered c s p x (k,(a,b),w) ∧ gate s p (tip c s p a b) = y := by
  obtain ⟨he,hq,hw⟩ := mem_outputs.mp ho
  obtain ⟨hy,hz,hc⟩ := step_spec hx he
  obtain ⟨_,hm⟩ := mem_decorated.mp hq
  have ha : c a = c (p y) := hm.2.1.trans hc.symm
  obtain ⟨hr,hg⟩ := (reveal hp hy hz ha hm.1).mp hm
  refine ⟨⟨hr,?_,hw⟩,hg⟩
  rw [owner,hg]
  exact (mem_moves.mp he).1

lemma advance_ok (hx : x ∈ s) {t : Ticket V} (ht : t ∈ inputs c s x) :
    advance c s x t ∈ outputs c s x ∧ back s x (advance c s x t) = t := by
  rcases t with ⟨⟨p,a,b⟩,d⟩
  obtain ⟨hf,hd⟩ := mem_product.mp ht
  obtain ⟨hp,hm⟩ := mem_decorated.mp hf
  obtain ⟨ho,hi⟩ := prepare_ok hp hx hm hd
  generalize h : prepare c s p x ((a,b),d) = q at ho hi
  rcases q with ⟨k,⟨u,v⟩,w⟩
  simp only [advance,h,back,hi]
  exact ⟨emit hp hx ho rfl, by simp [close]⟩

lemma back_ok (hx : x ∈ s) {o : Step V × Ticket V} (ho : o ∈ outputs c s x) :
    back s x o ∈ inputs c s x ∧ advance c s x (back s x o) = o := by
  rcases o with ⟨⟨k,z,y⟩,⟨q,b,a⟩,w⟩
  obtain ⟨he,hf,_⟩ := mem_outputs.mp ho
  obtain ⟨hy,hz,hc⟩ := step_spec hx he
  obtain ⟨hq,_⟩ := mem_decorated.mp hf
  let p := Function.update q y z
  have hp : Forest c s p := join hq hy hz hc
  have heq : close p y = q := by
    have hq' : q y = y := hq.1 _ (mem_insert_self _ _)
    simp only [close,p,Function.update_idem]
    exact Function.update_eq_self_iff.mpr hq'.symm
  have hez : p y = z := Function.update_self ..
  obtain ⟨h,hg⟩ := pull hp hx (k := k) (y := y) (a := a) (b := b) (w := w)
    (by rw [heq,hez]; exact ho)
  obtain ⟨hm,hd,hi⟩ := restore_ok hp hx h
  change prepare c s p x (restore s x (k,(a,b),w)) = _ at hi
  exact ⟨mem_product.mpr ⟨mem_decorated.mpr ⟨hp,hm⟩,hd⟩,
    by simp only [back,advance,← show p = Function.update q y z from rfl,Prod.mk.eta,hi,hg,hez,heq]⟩

/-- The labelled update, including its branch and unused letter, is reversible. `thm:transport` -/
theorem transport {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s) :
    Set.BijOn (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    Set.InvOn (back s x) (advance c s x) ↑(inputs c s x) ↑(outputs c s x) ∧
    ∀ t ∈ inputs c s x, let o := advance c s x t
      t.1.1 o.1.2.2 = o.1.2.1 ∧ o.2.1.1 = close t.1.1 o.1.2.2 := by
  have hi : Set.InvOn (back s x) (advance c s x) ↑(inputs c s x) ↑(outputs c s x) :=
    ⟨fun _ ht ↦ (advance_ok hx ht).2,fun _ ho ↦ (back_ok hx ho).2⟩
  refine ⟨hi.bijOn (fun _ ht ↦ (advance_ok hx ht).1) (fun _ ho ↦ (back_ok hx ho).1),hi,?_⟩
  exact fun _ _ ↦ ⟨rfl,rfl⟩

lemma card_filter_advance (hx : x ∈ s) (P : Step V × Ticket V → Prop) [DecidablePred P] :
    #((inputs c s x).filter fun t ↦ P (advance c s x t)) = #((outputs c s x).filter P) := by
  obtain ⟨hb,hi,_⟩ := transport (c := c) hx
  refine card_bij' (fun t _ ↦ advance c s x t) (fun o _ ↦ back s x o) ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨hb.mapsTo (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  · intro o ho
    obtain ⟨h,hp⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨(back_ok hx h).1,by rwa [hi.2 h]⟩
  · exact fun _ ht ↦ hi.1 (mem_filter.mp ht).1
  · exact fun _ ho ↦ hi.2 (mem_filter.mp ho).1

/-- Each possible continuation has a fibre indexed by the unused letter. `thm:multiplicity` -/
theorem multiplicity {V : Type} [LinearOrder V] [Fintype V] {c : V → Bool}
    {s : Finset V} {x : V} (hx : x ∈ s)
    {e : Step V} (he : e ∈ moves c s x) {f : State V}
    (hf : f ∈ decorated c (insert e.2.2 s) e.2.2) :
    #((inputs c s x).filter fun t ↦
      let o := advance c s x t
      o.1 = e ∧ o.2.1 = f) = #(spare c s x e.1) := by
  rw [card_filter_advance (c := c) hx (fun o ↦ o.1 = e ∧ o.2.1 = f)]
  have eq : (outputs c s x).filter (fun o ↦ o.1 = e ∧ o.2.1 = f) =
      (spare c s x e.1).image (fun w ↦ (e,f,w)) := by
    ext ⟨a,b,w⟩
    simp only [mem_filter,mem_outputs,mem_image,Prod.mk.injEq]
    grind
  rw [eq,card_image_of_injective _ (by intro a b h; simpa using h)]

end BipartiteWalk
