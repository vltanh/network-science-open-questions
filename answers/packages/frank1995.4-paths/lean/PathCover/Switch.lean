module

public import PathCover.Capacity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PathCover

variable {V : Type}

lemma uncross {G : Arc V} {m : ℕ} {p q : Box V} (hb : Bound G m)
    (hp : Tight G m p) (hq : Tight G m q) (h : Touch p q) :
    Tight G m (low p q) ∧ Tight G m (high p q) := by
  have hlo : Gap G (low p q) := by
    refine ⟨h.1, hp.1.2.1.mono subset_union_left,?_⟩
    intro x hx y hy
    rcases mem_union.mp hy with l|r
    · exact hp.1.2.2 x (mem_inter.mp hx).1 y l
    · exact hq.1.2.2 x (mem_inter.mp hx).2 y r
  have hhi : Gap G (high p q) := by
    refine ⟨hp.1.1.mono subset_union_left,h.2,?_⟩
    intro x hx y hy
    rcases mem_union.mp hx with l|r
    · exact hp.1.2.2 x l y (mem_inter.mp hy).1
    · exact hq.1.2.2 x r y (mem_inter.mp hy).2
  have a := hb _ hlo
  have b := hb _ hhi
  have d := hp.2
  have e := hq.2
  have u := card_union_add_card_inter p.1 q.1
  have v := card_union_add_card_inter p.2 q.2
  refine ⟨⟨hlo,?_⟩,⟨hhi,?_⟩⟩ <;>
    simp only [spanOf, low, high] at a b d e ⊢ <;> omega

private lemma reverseTight {G : Arc V} {m : ℕ} {p : Box V} (h : Tight G m p) :
    Tight (fun x y => G y x) m (p.2,p.1) :=
  ⟨reverseGap h.1,(Nat.add_comm _ _).trans h.2⟩

private lemma reverseBound {G : Arc V} {m : ℕ} (h : Bound G m) :
    Bound (fun x y => G y x) m := by
  intro p hp
  simpa only [spanOf, add_comm] using h _ (reverseGap hp)

lemma flipTouch {x y : Box V} (h : Touch x y) : Touch y x := by
  simpa only [Touch,inter_comm] using h

private lemma forceTouch {G : Arc V} {m : ℕ} {k y r : Box V} {x z a : V}
    (hb : Bound G m) (hk : Tight G m k) (hy : Tight G m y) (hr : Tight G m r)
    (hky : Touch k y) (hxk : x ∈ k.1) (hxy : x ∈ y.1) (hxr : x ∈ r.1)
    (hak : a ∈ k.2) (har : a ∈ r.2) (hzk : z ∈ k.1) (hzy : z ∉ y.1) (hzr : z ∉ r.1) :
    Touch y r := by
  refine ⟨⟨x,mem_inter.mpr ⟨hxy,hxr⟩⟩,?_⟩
  by_contra hd
  have t := (uncross hb hk hy hky).1
  have f := (uncross hb hk hr
    ⟨⟨x,mem_inter.mpr ⟨hxk,hxr⟩⟩,⟨a,mem_inter.mpr ⟨hak,har⟩⟩⟩).2.2
  have g := (uncross hb t hr
    ⟨⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨hxk,hxy⟩,hxr⟩⟩,
      ⟨a,mem_inter.mpr ⟨mem_union_left _ hak,har⟩⟩⟩).2.2
  have e : (k.2 ∪ y.2) ∩ r.2 = k.2 ∩ r.2 := by
    ext b
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_right (fun c => hd ⟨b,mem_inter.mpr ⟨c,h.2⟩⟩),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have lt : #(k.1 ∩ y.1 ∪ r.1) < #(k.1 ∪ r.1) := by
    apply card_lt_card
    refine ⟨union_subset_union inter_subset_left (Subset.refl _),?_⟩
    intro h
    have hz := h (mem_union_left r.1 hzk)
    exact hzy (mem_inter.mp ((mem_union.mp hz).resolve_right hzr)).2
  simp only [spanOf, high, low, e] at f g
  omega

lemma chain {p q r : Box V} (h : Before p q) (i : Before q r) : Before p r :=
  ⟨Subset.trans h.1 i.1, Subset.trans i.2 h.2⟩

private lemma keepHits {G : Arc V} {m : ℕ} {S : Finset (Box V)}
    {k X Y : Box V} {f : Equiv.Perm V} {x z : V}
    (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p) (hc : Closed S)
    (hk : k ∈ S) (hX : X ∈ S) (hY : Y ∈ S) (noX : ¬Hit f X) (noY : ¬Hit f Y)
    (hXY : Before X Y) (tkX : Touch k X) (tkY : Touch k Y)
    (small : ∀ p ∈ S, ¬Hit f p → #X.1 ≤ #p.1)
    (large : ∀ p ∈ S, ¬Hit f p → Before X p → #Y.2 ≤ #p.2)
    (hx : x ∈ X.1) (hxk : x ∈ k.1) (hfk : f x ∈ k.2)
    (hz : f z ∈ Y.2) (hzk : z ∈ k.1) (hgk : f z ∈ k.2) :
    ∀ r ∈ S, Hit f r → Hit (f * Equiv.swap x z) r := by
  have hzY : z ∉ Y.1 := fun h => noY ⟨z,h,hz⟩
  have hfX : f x ∉ X.2 := fun h => noX ⟨x,hx,h⟩
  intro r hr hit
  by_contra bad
  have special (w : V) (hw : w ∈ r.1) (hf : f w ∈ r.2) : w = x ∨ w = z := by
    by_cases h : w = x
    · exact Or.inl h
    by_cases j : w = z
    · exact Or.inr j
    exact (bad ⟨w,hw,by rwa [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne h j]⟩).elim
  have left (h : x ∈ r.1) : f z ∉ r.2 :=
    fun c => bad ⟨x,h,by rwa [Equiv.Perm.mul_apply,Equiv.swap_apply_left]⟩
  have right (h : z ∈ r.1) : f x ∉ r.2 :=
    fun c => bad ⟨z,h,by rwa [Equiv.Perm.mul_apply,Equiv.swap_apply_right]⟩
  obtain ⟨w,hw,fw⟩ := hit
  rcases special w hw fw with rfl|rfl
  · have nz : z ∉ r.1 := fun h => right h fw
    have touch := forceTouch hb (ht k hk) (ht Y hY) (ht r hr) tkY hxk
      (hXY.1 hx) hw hfk fw hzk hzY nz
    have miss : ¬Hit f (high Y r) := by
      rintro ⟨v,hv,gv⟩
      obtain ⟨gY,gr⟩ := mem_inter.mp gv
      have nv : v ∉ Y.1 := fun h => noY ⟨v,h,gY⟩
      have vr := (mem_union.mp hv).resolve_left nv
      rcases special v vr gr with rfl|rfl
      · exact nv (hXY.1 hx)
      · exact nz vr
    have b := large _ (hc _ hY _ hr touch).2 miss
      (chain hXY ⟨subset_union_left,inter_subset_left⟩)
    exact left hw (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_left b).symm ▸ hz :
      f z ∈ Y.2 ∩ r.2)).2
  · have nf : f x ∉ r.2 := right hw
    have t := forceTouch (reverseBound hb) (reverseTight (ht k hk))
      (reverseTight (ht X hX)) (reverseTight (ht r hr)) ⟨tkX.2,tkX.1⟩
      hgk (hXY.2 hz) fw hzk hw hfk hfX nf
    have touch : Touch X r := ⟨t.2,t.1⟩
    have miss : ¬Hit f (low X r) := by
      rintro ⟨v,hv,gv⟩
      obtain ⟨vX,vr⟩ := mem_inter.mp hv
      have nv : f v ∉ X.2 := fun h => noX ⟨v,vX,h⟩
      have gr := (mem_union.mp gv).resolve_left nv
      rcases special v vr gr with rfl|rfl
      · exact left vr fw
      · exact hzY (hXY.1 vX)
    have b := small _ (hc _ hX _ hr touch).1 miss
    exact left (mem_inter.mp ((eq_of_subset_of_card_le inter_subset_left b).symm ▸ hx :
      x ∈ X.1 ∩ r.1)).2 fw

/-- Switching two images preserves all preceding hits while extending coverage. See `lem:switch`. -/
theorem switching (V : Type) [Fintype V] (G : Arc V) (m : ℕ) (S : Finset (Box V))
    (hb : Bound G m) (ht : ∀ p ∈ S, Tight G m p) (hc : Closed S) (k : Box V)
    (hk : k ∈ S) (f : Equiv.Perm V) (hf : ∀ p ∈ S, Compat p k → Hit f p) :
    ∃ g, Covers g S := by
  let F := univ.filter (fun g : Equiv.Perm V => ∀ p ∈ S, Compat p k → Hit g p)
  obtain ⟨g,hg,best⟩ := F.exists_max_image (fun g => #(S.filter (Hit g)))
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  have hg' := (mem_filter.mp hg).2
  refine ⟨g,?_⟩
  intro p hp
  by_contra miss
  let M := S.filter fun q => ¬ Hit g q
  obtain ⟨X,hX,lo⟩ := M.exists_min_image (fun q => #q.1)
    ⟨p,mem_filter.mpr ⟨hp,miss⟩⟩
  obtain ⟨Y,hY,hi⟩ := (M.filter (Before X)).exists_min_image (fun q => #q.2)
    ⟨X,mem_filter.mpr ⟨hX,Subset.refl _,Subset.refl _⟩⟩
  obtain ⟨hx,noX⟩ := mem_filter.mp hX
  obtain ⟨ym,b⟩ := mem_filter.mp hY
  obtain ⟨hy,noY⟩ := mem_filter.mp ym
  have touch (r : Box V) (hr : r ∈ S) (no : ¬Hit g r) : Touch k r := by
    by_contra h
    exact no (hg' r hr fun t => (h (flipTouch t)).elim)
  have tx := touch X hx noX
  have ty := touch Y hy noY
  obtain ⟨u,hu,fu⟩ := hg' _ (hc k hk X hx tx).1
    (fun _ => Or.inl ⟨inter_subset_left,subset_union_left⟩)
  obtain ⟨v,hv,fv⟩ := hg' _ (hc k hk Y hy ty).2
    (fun _ => Or.inr ⟨subset_union_left,inter_subset_left⟩)
  obtain ⟨uk,ux⟩ := mem_inter.mp hu
  obtain ⟨vk,vy⟩ := mem_inter.mp fv
  have ku := (mem_union.mp fu).resolve_right fun h => noX ⟨u,ux,h⟩
  have kv := (mem_union.mp hv).resolve_right fun h => noY ⟨v,h,vy⟩
  have keep := keepHits hb ht hc hk hx hy noX noY b tx ty
    (fun r hr h => lo r (mem_filter.mpr ⟨hr,h⟩))
    (fun r hr h l => hi r (mem_filter.mpr ⟨mem_filter.mpr ⟨hr,h⟩,l⟩))
    ux uk ku vy kv vk
  let j := g * Equiv.swap u v
  have hj : j ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun r hr h => keep r hr (hg' r hr h)⟩
  have inc : S.filter (Hit g) ⊂ S.filter (Hit j) := by
    refine ⟨?_,?_⟩
    · intro r hr
      obtain ⟨a,t⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨a,keep r a t⟩
    · intro sub
      have h : Hit j X := ⟨u,ux,by
        change (g * Equiv.swap u v) u ∈ X.2
        rw [Equiv.Perm.mul_apply,Equiv.swap_apply_left]
        exact b.2 vy⟩
      exact noX (mem_filter.mp (sub (mem_filter.mpr ⟨hx,h⟩))).2
  exact (not_lt_of_ge (best j hj)) (card_lt_card inc)

end PathCover
