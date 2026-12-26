module

public import FourSets.Requests

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H : Fam} {x y z t b m k : ℕ}

/-- A union of triangles with a free triple D and the two edges on D. -/
def Form (V : Pts) (E : Fam) (t : ℕ) : Prop :=
  ∃ D W G x y, #D = 3 ∧ Disjoint D W ∧ V = D ∪ W ∧
    E = insert (insert x D) (insert (insert y D) G) ∧ Tiles W G 0 t

theorem Form.join (h : Form V E t) (g : Tiles W G 0 k) (hd : Disjoint V W) :
    Form (V ∪ W) (E ∪ G) (t+k) := by
  obtain ⟨D,U,H,x,y,hc,hs,rfl,rfl,ht⟩ := h
  obtain ⟨h₁,h₂⟩ := disjoint_union_left.mp hd
  refine ⟨D,U ∪ W,H ∪ G,x,y,hc,disjoint_union_right.mpr ⟨hs,h₁⟩,
    union_assoc ..,by ext; simp,?_⟩
  clear h₁ hs hc hd
  generalize he : 0 = b at ht
  induction ht with
  | nil => simpa
  | block => omega
  | @triangle V E b t c hsep h ih =>
    subst b
    obtain ⟨h₃,h₄⟩ := disjoint_union_left.mp h₂
    rw [union_assoc,union_assoc,show t+2+k = t+k+2 by omega]
    exact Tiles.triangle c (disjoint_union_right.mpr ⟨hsep,h₃⟩) (ih h₄ rfl)

private def Locked (A B X Y Z : Pts) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, (a ∈ X ∨ b ∈ X) → (a ∈ Y ∨ b ∈ Y) → (a ∈ Z ∨ b ∈ Z) → False

variable {Y Z : Pts} {w : ℕ}

private theorem other_meets (lock : Locked A B X Y Z)
    (ha : #A = 4) (hb : #B = 4) (hx : #X = 3) (hy : #Y = 3) (hz : #Z = 3)
    (sx : X ⊆ B) (sy : Y ⊆ A ∪ B) (sz : Z ⊆ A ∪ B) :
    Meets Y A := by
  by_contra hn
  have sb : Y ⊆ B := by unfold Meets at hn; grind
  have hc := card_le_card (union_subset sx sb)
  have hi := card_union_add_card_inter X Y
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < #(X ∩ Y) by omega)
  obtain ⟨h1,h2⟩ := mem_inter.mp hb'
  have sc : Z ⊆ B := by
    intro z h
    apply (mem_union.mp (sz h)).resolve_left
    exact fun hm => lock _ hm b (sx h1) (Or.inr h1) (Or.inr h2) (Or.inl h)
  obtain ⟨a,ha'⟩ := card_pos.mp (show 0 < #A by omega)
  have hd : Disjoint (X ∩ Y) Z :=
    disjoint_left.mpr fun b h hz' =>
      lock _ ha' _ (sc hz') (Or.inr (mem_inter.mp h).1) (Or.inr (mem_inter.mp h).2)
        (Or.inr hz')
  have hn' := card_le_card (union_subset ((inter_subset_left (s₁ := X) (s₂ := Y)).trans sx) sc)
  rw [card_union_of_disjoint hd] at hn'
  omega

private theorem pure_shape (lock : Locked A B X Y Z) (hw : w ∉ A ∪ B)
    (ha : #A = 4) (hb : #B = 4) (hd : Disjoint A B)
    (hx : #X = 3) (hy : #Y = 3) (hz : #Z = 3)
    (sx : X ⊆ B) (sy : Y ⊆ A ∪ B) (sz : Z ⊆ A ∪ B) :
    Form (insert w (A ∪ B)) {A,B,insert w X,insert w Y,insert w Z} 2 := by
  obtain ⟨y,hy',hya⟩ := other_meets lock ha hb hx hy hz sx sy sz
  have lock' : Locked A B X Z Y := fun _ ha _ hb h1 h2 h3 => lock _ ha _ hb h1 h3 h2
  obtain ⟨z,hz',hza⟩ := other_meets lock' ha hb hx hz hy sx sz sy
  have xy : Disjoint X Y := disjoint_left.mpr fun _ h1 h2 =>
    lock _ hza _ (sx h1) (Or.inr h1) (Or.inr h2) (Or.inl hz')
  have xz : Disjoint X Z := disjoint_left.mpr fun _ h1 h2 =>
    lock _ hya _ (sx h1) (Or.inr h1) (Or.inl hy') (Or.inr h2)
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < #X by omega)
  have yz : Disjoint (Y ∩ A) (Z ∩ A) := disjoint_left.mpr fun _ h1 h2 =>
    lock _ (mem_inter.mp h1).2 _ (sx hx') (Or.inr hx') (Or.inl (mem_inter.mp h1).1)
      (Or.inl (mem_inter.mp h2).1)
  obtain ⟨b,hb'⟩ := card_eq_one.mp (show #(B \ X) = 1 by
    have := card_sdiff_add_card_eq_card sx
    omega)
  have bB : b ∈ B ∧ b ∉ X := mem_sdiff.mp (by rw [hb']; simp)
  have bEq : B = insert b X := by rw [← sdiff_union_of_subset sx,hb',singleton_union]
  have yEq : Y ⊆ insert b (Y ∩ A) := by
    have hi := disjoint_right.mp xy
    grind
  have zEq : Z ⊆ insert b (Z ∩ A) := by
    have hi := disjoint_right.mp xz
    grind
  have hY := card_le_card yEq
  have hZ := card_le_card zEq
  have bA := disjoint_right.mp hd bB.1
  rw [card_insert_of_notMem (by simp [bA])] at hY hZ
  have hsub : Y ∩ A ∪ Z ∩ A ⊆ A := by grind
  have hA := card_le_card hsub
  rw [card_union_of_disjoint yz] at hA
  have au : A = Y ∩ A ∪ Z ∩ A := by
    exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint yz]; omega)).symm
  have yE : Y = insert b (Y ∩ A) := eq_of_subset_of_card_le yEq
    (by rw [card_insert_of_notMem (by simp [bA])]; omega)
  have zE : Z = insert b (Z ∩ A) := eq_of_subset_of_card_le zEq
    (by rw [card_insert_of_notMem (by simp [bA])]; omega)
  have wA : w ∉ A := by grind
  have wb : w ≠ b := by grind
  have hwX : w ∉ X := by grind
  have hsep : Disjoint A {b,w} := by simp [bA,wA]
  let c : Tri := ⟨Y ∩ A,Z ∩ A,{b,w}, by omega,by omega,by simp [Ne.symm wb],yz,
    hsep.mono_left inter_subset_right,hsep.mono_left inter_subset_right⟩
  have cs : c.base = A ∪ {b,w} := by
    change (Y ∩ A ∪ Z ∩ A) ∪ {b,w} = _
    rw [← au]
  have edges : c.edges = {A,insert w Y,insert w Z} := by
    have h1 : Y ∩ A ∪ {b,w} = insert w Y := by
      ext a; simp only [mem_union,mem_insert,mem_singleton]; grind
    have h2 : Z ∩ A ∪ {b,w} = insert w Z := by
      ext a; simp only [mem_union,mem_insert,mem_singleton]; grind
    change {Y ∩ A ∪ Z ∩ A, Y ∩ A ∪ {b,w}, Z ∩ A ∪ {b,w}} = _
    rw [← au,h1,h2]
  refine ⟨X,c.base,c.edges,b,w,hx,?_,?_,?_,?_⟩
  · rw [cs]
    exact disjoint_union_right.mpr ⟨(hd.mono_right sx).symm,by simp [bB.2,hwX]⟩
  · rw [cs,bEq]
    ext; simp; tauto
  · rw [edges,bEq]
    ext; simp; tauto
  · simpa using Tiles.triangle c (disjoint_empty_right _) Tiles.nil


private theorem orient (lock : Locked A B X Y Z) (hw : w ∉ A ∪ B)
    (ha : #A = 4) (hb : #B = 4) (hd : Disjoint A B)
    (hx : #X = 3) (hy : #Y = 3) (hz : #Z = 3)
    (sx : X ⊆ A ∨ X ⊆ B) (sy : Y ⊆ A ∪ B) (sz : Z ⊆ A ∪ B) :
    Form (insert w (A ∪ B)) {A,B,insert w X,insert w Y,insert w Z} 2 := by
  rcases sx with sx|sx
  · have l : Locked B A X Y Z :=
      fun b hb a ha hx hy hz => lock a ha b hb hx.symm hy.symm hz.symm
    rw [union_comm] at hw sy sz ⊢
    rw [insert_comm A B]
    exact pure_shape l hw hb ha hd.symm hx hy hz sx sy sz
  · exact pure_shape lock hw ha hb hd hx hy hz sx sy sz

private theorem locked_sep (h : Locked A B X Y Z) (sx : X ⊆ A ∪ B) (sz : Z ⊆ A ∪ B)
    (hz : ¬(Z ⊆ A ∨ Z ⊆ B)) : Disjoint X Y := by
  obtain ⟨a,ha,hn⟩ := not_subset.mp (show ¬Z ⊆ B from fun ht => hz (.inr ht))
  obtain ⟨b,hb,hm⟩ := not_subset.mp (show ¬Z ⊆ A from fun ht => hz (.inl ht))
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases mem_union.mp (sx hx) with hx'|hx'
  · exact h _ hx' _ ((mem_union.mp (sz hb)).resolve_left hm) (.inl hx) (.inl hy) (.inr hb)
  · exact h _ ((mem_union.mp (sz ha)).resolve_right hn) _ hx' (.inr hx) (.inr hy) (.inl ha)

private theorem locked_form (l : Locked A B X Y Z) (hw : w ∉ A ∪ B)
    (ha : #A = 4) (hb : #B = 4) (hd : Disjoint A B)
    (hx : #X = 3) (hy : #Y = 3) (hz : #Z = 3)
    (sx : X ⊆ A ∪ B) (sy : Y ⊆ A ∪ B) (sz : Z ⊆ A ∪ B) :
    Form (insert w (A ∪ B)) {A,B,insert w X,insert w Y,insert w Z} 2 := by
  have l₁ : Locked A B Y X Z := fun _ a _ b y x z => l _ a _ b x y z
  have l₂ : Locked A B Z X Y := fun _ a _ b z x y => l _ a _ b x y z
  have l₃ : Locked A B Y Z X := fun _ a _ b y z x => l _ a _ b x y z
  by_cases px : X ⊆ A ∨ X ⊆ B
  · exact orient l hw ha hb hd hx hy hz px sy sz
  by_cases py : Y ⊆ A ∨ Y ⊆ B
  · rw [insert_comm (insert w X) (insert w Y)]
    exact orient l₁ hw ha hb hd hy hx hz py sx sz
  by_cases pz : Z ⊆ A ∨ Z ⊆ B
  · rw [show ({insert w Y,insert w Z} : Fam) = {insert w Z,insert w Y} by ext; simp [or_comm],
      insert_comm (insert w X) (insert w Z)]
    exact orient l₂ hw ha hb hd hz hx hy pz sx sy
  have d₁ := locked_sep l sx sz pz
  have d₂ := (locked_sep l₂ sz sy py).symm
  have d₃ := locked_sep l₃ sy sx px
  have hc := card_le_card (union_subset (union_subset sx sy) sz)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d₂,d₃⟩),card_union_of_disjoint d₁,
    card_union_of_disjoint hd] at hc
  omega

theorem classified (h : Tiles V E 0 t) (hw : w ∉ A ∪ (B ∪ V))
    (ha : #A = 4) (hb : #B = 4) (hd : Disjoint A (B ∪ V)) (hd' : Disjoint B V)
    (hx : #X = 3) (hy : #Y = 3) (hz : #Z = 3)
    (sx : X ⊆ A ∪ (B ∪ V)) (sy : Y ⊆ A ∪ (B ∪ V)) (sz : Z ⊆ A ∪ (B ∪ V))
    (bad : ¬Three (A ∪ (B ∪ V)) (insert A (insert B E)) (t+2) X Y Z) :
    Form (insert w (A ∪ (B ∪ V)))
      (insert (insert w X) (insert (insert w Y) (insert (insert w Z) (insert A (insert B E)))))
      (t+2) := by
  have sameX : ¬Meets X V := fun hm => bad (h.three_blocks ha hb sx sy sz hx hy hz hm)
  have sameY : ¬Meets Y V := fun hm => bad (h.three_blocks ha hb sy sx sz hy hx hz hm).swap
  have sameZ : ¬Meets Z V := fun hm =>
    bad (h.three_blocks ha hb sz sx sy hz hx hy hm).swap.last
  have l : Locked A B X Y Z := by
    intro a ha' b hb' xx yy zz
    obtain ⟨T,ht⟩ := (h.options le_rfl (by omega)).any
    refine bad ⟨insert a (insert b T),⟨?_,?_,?_⟩,?_,?_,?_⟩
    · have := ht.1
      grind
    · intro f hf
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨_,mem_insert_self ..,ha'⟩
      rcases mem_insert.mp hf with rfl|hf
      · exact ⟨_,by simp,hb'⟩
      · exact (ht.2.1 _ hf).mono ((subset_insert _ _).trans (subset_insert _ _))
    · have := ht.2.2
      have := card_insert_le b T
      have := card_insert_le a (insert b T)
      omega
    all_goals unfold Meets; grind
  have hw' : w ∉ A ∪ B := by grind
  have sx' : X ⊆ A ∪ B := by unfold Meets at sameX; grind
  have sy' : Y ⊆ A ∪ B := by unfold Meets at sameY; grind
  have sz' : Z ⊆ A ∪ B := by unfold Meets at sameZ; grind
  obtain ⟨h₁,h₂⟩ := disjoint_union_right.mp hd
  have ds : Disjoint (insert w (A ∪ B)) V :=
    disjoint_insert_left.mpr ⟨by grind,disjoint_union_left.mpr ⟨h₂,hd'⟩⟩
  have h' := (locked_form l hw' ha hb h₁ hx hy hz sx' sy' sz').join h ds
  rw [show insert w (A ∪ B) ∪ V = insert w (A ∪ (B ∪ V)) by ext; simp,
    show ({A,B,insert w X,insert w Y,insert w Z} : Fam) ∪ E =
      insert (insert w X) (insert (insert w Y) (insert (insert w Z) (insert A (insert B E))))
      by ext; simp; tauto, Nat.add_comm] at h'
  exact h'

end FourSets
