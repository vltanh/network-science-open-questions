module

public import DisjointDensity.RowCycle

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

namespace Rows

variable {V : Type} {w : ℕ}

def socket (r s : Slot w) : Slot w :=
  (s.1, if r.1 = s.1 then s.2 else (r.2 ^^ s.2 ^^ decide (r.1 < s.1)))

@[simp] theorem diagonal (r : Slot w) : socket r r = r := by simp [socket]

@[simp] theorem socketSwap (r s : Slot w) : socket r (socket r s) = s := by
  rcases r with ⟨i,a⟩
  rcases s with ⟨j,b⟩
  by_cases h : i = j
  · simp [socket,h]
  · by_cases h' : i < j <;> cases a <;> cases b <;> simp [socket,h,h']

theorem socketColor {r s : Slot w} (h : r ≠ s) : (socket r s).2 ≠ (socket s r).2 := by
  rcases r with ⟨i,a⟩
  rcases s with ⟨j,b⟩
  rcases lt_trichotomy i j with he|he|he
  · cases a <;> cases b <;> simp [socket,he,he.ne,he.ne',not_lt.mpr he.le]
  · subst j
    simpa [socket] using h.symm
  · cases a <;> cases b <;> simp [socket,he,he.ne,he.ne',not_lt.mpr he.le]

theorem far {r p : Slot w} (h : p ≠ r) : socket r p ≠ r := by
  intro he
  apply h
  rw [← socketSwap r p,he,diagonal]

def label (f : V ↪ Fin w) (y : V) (b : Bool) : Slot w := (f y,b)

def port (x : V) (r : Slot w) : Grid V (Slot w) := ((x,r),r)

def bridge (f : V ↪ Fin w) (x y : V) (b : Bool) := port x (label f y b)

variable [Nonempty V]

def live (H : Arc V) (f : V ↪ Fin w) (x : V) (i : Fin w) :=
  f (Function.invFun f i) = i ∧ H x (Function.invFun f i)

def plug (H : Arc V) (f : V ↪ Fin w) (x : V) (r : Slot w) : Grid V (Slot w) :=
  if live H f x r.1 then bridge f (Function.invFun f r.1) x (!r.2)
  else port x (r.1,!r.2)

def partner (H : Arc V) (f : V ↪ Fin w) (p : Grid V (Slot w)) : Grid V (Slot w) :=
  let r := p.1.2
  if p.2 = r then plug H f p.1.1 r
  else ((p.1.1,socket r p.2),socket (socket r p.2) r)

variable {H : Arc V} {f : V ↪ Fin w}

@[simp] theorem partnerPort (x : V) (r : Slot w) :
    partner H f (port x r) = plug H f x r := by simp [partner,port]

theorem partnerBridge {x y : V} (h : H x y) (b : Bool) :
    partner H f (bridge f x y b) = bridge f y x (!b) := by
  have hi := Function.leftInverse_invFun f.injective
  rw [bridge,partnerPort]
  simp [label,plug,live,hi y,h]

theorem partnerCore {r s : Slot w} (h : r ≠ s) (x : V) :
    partner H f ((x,r),socket r s) = ((x,s),socket s r) := by
  simp [partner,far h.symm]

theorem matchColor (x : Grid V (Slot w)) : x.2.2 ≠ (partner H f x).2.2 := by
  rcases x with ⟨⟨v,r⟩,p⟩
  by_cases he : p = r
  · subst p
    change r.2 ≠ (partner H f (port v r)).2.2
    rw [partnerPort,plug]
    split <;> simp [bridge,port,label]
  · have hc := socketColor (far he).symm
    simpa [partner,he] using hc

theorem matchRow (x : Grid V (Slot w)) : x.1 ≠ (partner H f x).1 := by
  rcases x with ⟨⟨v,r⟩,p⟩
  by_cases he : p = r
  · subst p
    change (v,r) ≠ (partner H f (port v r)).1
    rw [partnerPort,plug]
    split <;> intro h <;> have := congrArg (fun q => q.2.2) h <;>
      simp [bridge,port,label] at this
  · simp [partner,he,(far he).symm]

theorem matchSwap (hh : Simple H) (x : Grid V (Slot w)) :
    partner H f (partner H f x) = x := by
  rcases x with ⟨⟨v,r⟩,p⟩
  by_cases he : p = r
  · subst p
    change partner H f (partner H f (port v r)) = port v r
    rw [partnerPort,plug]
    split
    · rename_i hl
      rw [partnerBridge (hh.2 _ _ hl.2)]
      simp [bridge,label,hl.1]
    · rename_i hl
      rw [partnerPort,plug]
      simp [hl]
  · have h := partnerCore (H := H) (f := f) (far he) v
    simpa only [partner,he, ite_false, socketSwap] using h


def lattice (H : Arc V) (f : V ↪ Fin w) (k : ℕ) : Arc (Grid V (Slot w)) := fun p q =>
  (p.1 = q.1 ∧ around k p.2 q.2) ∨ q = partner H f p

variable {k : ℕ}

theorem acrossRows {x : V} {i j : Slot w} (hne : i ≠ j) :
    ∃ p q, lattice H f k ((x,i),p) ((x,j),q) :=
  ⟨socket i j,socket j i,Or.inr (partnerCore hne x).symm⟩

theorem blocksEdge {p q : Grid V (Slot w)} (he : lattice H f k p q)
    (hne : p.1.1 ≠ q.1.1) :
    H p.1.1 q.1.1 ∧ p = bridge f p.1.1 q.1.1 p.2.2 ∧
    q = bridge f q.1.1 p.1.1 (!p.2.2) := by
  rcases he with h|rfl
  · exact False.elim (hne (congrArg Prod.fst h.1))
  rcases p with ⟨⟨v,r⟩,s⟩
  by_cases h : s = r
  · subst s
    change v ≠ (partner H f (port v r)).1.1 at hne
    change H v (partner H f (port v r)).1.1 ∧ _ ∧ _
    simp only [show ((v,r),r) = port v r by rfl,partnerPort,plug] at hne ⊢
    split at hne
    · rename_i hl
      simp only [hl,ite_true]
      exact ⟨hl.2,by simp [bridge,label,hl.1,port],rfl⟩
    · exact (hne rfl).elim
  · simp [partner,h] at hne

theorem onePort (p q p' q' : Grid V (Slot w)) (he : lattice H f k p q)
    (he' : lattice H f k p' q') (hn : p.1.1 ≠ q.1.1) (hn' : p'.1.1 ≠ q'.1.1) (h : p.1 = p'.1) :
    p = p' ∧ q = q' := by
  have hs : p.2 = p.1.2 := by
    have hc := (blocksEdge he hn).2.1
    exact (congrArg Prod.snd hc).trans (congrArg (fun x => x.1.2) hc).symm
  have ht : p'.2 = p'.1.2 := by
    have hc := (blocksEdge he' hn').2.1
    exact (congrArg Prod.snd hc).trans (congrArg (fun x => x.1.2) hc).symm
  have hp : p = p' := Prod.ext h (by rw [hs,h,ht])
  rcases he with h₁|rfl
  · exact (hn (congrArg Prod.fst h₁.1)).elim
  rcases he' with h₁|rfl
  · exact (hn' (congrArg Prod.fst h₁.1)).elim
  exact ⟨hp,congrArg _ hp⟩

variable [Fintype V]

theorem blockCount (X : Finset V) :
    edges (lattice H f k) (whole (Slot w) X) (whole (Slot w) Xᶜ) = 2 * edges H X Xᶜ := by
  let A := (X ×ˢ Xᶜ).filter fun p => H p.1 p.2
  have ha : 2 * edges H X Xᶜ = #(A ×ˢ (univ : Finset Bool)) := by
    simp [edges,A,Nat.mul_comm]
  rw [ha,edges]
  symm
  apply card_bij fun p _ =>
    (bridge f p.1.1 p.1.2 p.2, bridge f p.1.2 p.1.1 (!p.2))
  · rintro ⟨⟨x,y⟩,b⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp (mem_product.mp hp).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨memWhole.mpr (mem_product.mp hm).1,
      memWhole.mpr (mem_product.mp hm).2⟩,Or.inr (partnerBridge he b).symm⟩
  · intro p _ q _ he
    exact Prod.ext (Prod.ext (congrArg (fun e => e.1.1.1) he)
      (congrArg (fun e => e.2.1.1) he)) (congrArg (fun e => e.1.2.2) he)
  · rintro ⟨p,q⟩ hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have h₁ := memWhole.mp (mem_product.mp hm).1
    have h₂ := memWhole.mp (mem_product.mp hm).2
    have h₃ : p.1.1 ≠ q.1.1 := fun he => mem_compl.mp h₂ (he ▸ h₁)
    obtain ⟨hh,hp,hq⟩ := blocksEdge he h₃
    exact ⟨((p.1.1,q.1.1),p.2.2),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,hh⟩,mem_univ _⟩,Prod.ext hp.symm hq.symm⟩


variable [NeZero w]

theorem regularPoint (hw : k ≤ w) (hk : 3 ≤ k) (p : Grid V (Slot w)) :
    #(univ.filter (lattice H f k p)) = k := by
  let A := univ.filter (around k p.2)
  let B := A.image (fun q => (p.1,q))
  have hc : #B = k-1 := by
    rw [show #B = #A from card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    exact aroundDegree hw _
  have hm (x : Grid V (Slot w)) : x ∈ B ↔ p.1 = x.1 ∧ around k p.2 x.2 := by
    rcases x with ⟨r,u⟩
    rw [mem_image]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨hr,hu⟩ := Prod.mk.inj h
      subst u
      exact ⟨hr,(mem_filter.mp hz).2⟩
    · rintro ⟨hr,h⟩
      exact ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩,Prod.ext hr rfl⟩
  have he : univ.filter (lattice H f k p) = insert (partner H f p) B := by
    ext x
    rw [mem_filter,mem_insert,hm]
    simp [lattice,or_comm]
  rw [he,card_insert_of_notMem (by rw [hm];exact fun h => matchRow p h.1),hc]
  omega

omit [Fintype V] in
theorem latticeSimple (hh : Simple H) : Simple (lattice H f k) := by
  refine ⟨?_,?_⟩
  · rintro p (h|h)
    · exact aroundSimple.1 _ h.2
    · exact matchRow p (congrArg Prod.fst h)
  · rintro p q (h|rfl)
    · exact Or.inl ⟨h.1.symm,aroundSimple.2 _ _ h.2⟩
    · exact Or.inr (matchSwap hh p).symm

omit [Fintype V] [NeZero w] in
theorem latticeColors : Bipartite (lattice H f k) := by
  refine ⟨fun x => x.2.2,?_⟩
  rintro p q (h|rfl)
  · exact aroundColor h.2
  · exact matchColor _

theorem latticeData (hh : Simple H) (hk : 3 ≤ k) (hw : k ≤ w) :
    RowData H (lattice H f k) :=
  ⟨latticeSimple hh, rowCross hk hw (fun _ _ _ h => Or.inl ⟨rfl,h⟩),
    fun _ _ _ h => acrossRows h, onePort, blockCount⟩

end Rows

/-- Bipartite regular graphs with the prescribed row and port structure.
See `lem:rowConstruction`. -/
theorem rowConstruction (V : Type) [Fintype V] [Nonempty V] (H : Arc V) (hh : Simple H)
    (w k : ℕ) (hk : 3 ≤ k) (hw : k ≤ w) (hv : Fintype.card V ≤ w) :
    ∃ J : Arc (Grid V (Fin w × Bool)), RowData H J ∧ Regular J k ∧
      Bipartite J ∧ (Connected H → Connected J) := by
  let _ : NeZero w := ⟨by omega⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin w) by simpa using hv)
  have hj := Rows.latticeData (f := f) hh hk hw
  refine ⟨Rows.lattice H f k,hj,Rows.regularPoint hw hk,Rows.latticeColors,?_⟩
  exact Rows.connected hj (by simp [Rows.Slot];omega)

end DisjointDensity
