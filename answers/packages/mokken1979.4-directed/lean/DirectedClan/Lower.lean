module

public import DirectedClan.Potential
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedClan

variable {V : Type}

/-- Every private path used by a strong enlargement has both interior terminals present. See `lem:terminals`. -/
theorem terminals {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (p : Port D a) (hp : Used U p) :
    (∃ i : Fin (a-1), i.val = 0 ∧ Sum.inr (p,i) ∈ U) ∧
      ∃ j : Fin (a-1), j.val+2 = a ∧ Sum.inr (p,j) ∈ U := by
  let B := univ.filter (fun i : Fin (a-1) => Sum.inr (p,i) ∈ U)
  obtain ⟨k,hk⟩ := hp
  have hb : B.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have hx := hs (basePoint p.val.1)
  constructor
  · obtain ⟨i,hi',hmin⟩ := exists_min_image B Fin.val hb
    have he := (mem_filter.mp hi').2
    refine ⟨i,?_,he⟩
    obtain ⟨x,hx',e⟩ := (hi _ hx _ he).enter (by simp)
    rcases x with x|⟨q,j⟩
    · exact e.2
    obtain ⟨rfl,hj⟩ := e
    have := hmin j (mem_filter.mpr ⟨mem_univ _,hx'⟩)
    omega
  obtain ⟨i,hi',hmax⟩ := exists_max_image B Fin.val hb
  have he := (mem_filter.mp hi').2
  refine ⟨i,?_,he⟩
  obtain ⟨x,hx',e⟩ := (hi _ he _ hx).leave (by simp)
  rcases x with x|⟨q,j⟩
  · exact e.2
  obtain ⟨rfl,hj⟩ := e
  have := hmax j (mem_filter.mpr ⟨mem_univ _,hx'⟩)
  omega

/-- All used terminal vertices are close behind the start of a fixed path on the cycle. See `lem:cluster`. -/
theorem cluster {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a)
    (p : Port D a) (hp : Used U p) :
    ∀ q, Used U q → cyclic q.val.2 p.val.1 + a ≤ D := by
  intro q hq
  by_cases he : q = p
  · subst q
    have hp' := p.property
    have := reverse_sum p.val.1 p.val.2 (by omega)
    omega
  obtain ⟨i,hi₀,hq'⟩ := (terminals hs hi q hq).1
  obtain ⟨j,hj,hp'⟩ := (terminals hs hi p hp).2
  have b := (hi _ hq' _ hp').compare (toPath p j) (pathLaw p j U)
  simp only [toPath, he, ↓reduceIte, Nat.sub_self, zero_add] at b
  omega

/-- A farthest terminal behind a fixed start obstructs every strict enlargement. See `thm:barrier`. -/
theorem barrier {D a m : ℕ} {U : Set (Label D a)}
    (hs : Base D a ⊆ U) (hi : Inside Arc U m)
    (ht : m+3 ≤ 3*a) (hd : m+2 ≤ D+a) :
    U ⊆ Base D a := by
  rintro (x|⟨p,i⟩) hx
  · exact basePoint x
  have hp : Used U p := ⟨i,hx⟩
  let B := univ.filter (Used U)
  let f (q : Port D a) := cyclic q.val.2 p.val.1
  have hb : B.Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
  obtain ⟨q,hq',hmax⟩ := exists_max_image B f hb
  have hq := (mem_filter.mp hq').2
  have hv := cluster hs hi ht hd p hp q hq
  have hc : Cap U (prevV q.val.2) (2*a) := by
    intro r hr
    have h₁ := hmax r (mem_filter.mpr ⟨mem_univ _,hr⟩)
    have h₂ := last_position (x:=p.val.1) (y:=r.val.2) (z:=q.val.2) h₁
    omega
  obtain ⟨j,hj,hj'⟩ := (terminals hs hi q hq).1
  have path := hi _ hj' _ (hs (basePoint (prevV q.val.2)))
  have b := path.compare (toCore (prevV q.val.2) (2*a)) (coreLaw hc)
  simp [toCore,cyclic_prev,hj] at b
  omega

/-- The directed cycle with private shortcuts realizes every admissible profile. See `thm:realization`. -/
theorem realization {m n a D : ℕ} (h : Admissible m n a D) :
    Profile Arc (Base D a) m n a D := by
  obtain ⟨hn,hm,han,hdm,had,hgap⟩ := h
  have hp : a = D ∨ 2 ≤ a := by
    rcases had.eq_or_lt with he|he
    · exact Or.inl he
    exact Or.inr (hgap he).1
  have old : Inside Arc (Base D a) D := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (distances hp x y D).1.mpr (cyclic_le x y)
  have seen : Ambient Arc (Base D a) a := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (distances hp x y a).2.mpr (min_le_left _ _)
  have genuine (p : Port D a) : a < D := lt_of_lt_of_le p.property (cyclic_le _ _)
  let x : Core D := ⟨0,by omega⟩
  refine ⟨⟨hn,hm,⟨_,basePoint x⟩,?_,?_,?_,?_⟩,seen,old,?_,?_⟩
  · exact fun u hu v hv => (seen u hu v hv).pad han
  · exact fun u hu v hv => (old u hu v hv).pad hdm
  · intro U hs hi
    rintro (u|⟨p,i⟩) hu
    · exact basePoint u
    obtain ⟨y,z,hout⟩ := outside p i
    have h₁ := (hout n).1 (hi _ (hs (basePoint y)) _ hu)
    have h₂ := (hout n).2 (hi _ hu _ (hs (basePoint z)))
    have := (hgap (genuine p)).2.1
    omega
  · intro U hs hi
    rintro (u|⟨p,i⟩) hu
    · exact basePoint u
    obtain ⟨_,_,hd,ht⟩ := hgap (genuine p)
    exact barrier hs hi ht hd hu
  · intro t ht
    have hf := (distances hp x (prevV x) t).2.mp (ht _ (basePoint _) _ (basePoint _))
    simpa [cyclic_prev,min_eq_left had] using hf
  intro t ht
  have hf := (distances hp x (prevV x) t).1.mp (ht _ (basePoint _) _ (basePoint _))
  simpa [cyclic_prev] using hf

/-- The bounds describe the entire set of directed profiles. See `thm:classification`. -/
theorem classification (m n a D : ℕ) :
    Possible m n a D ↔ Admissible m n a D := by
  constructor
  · rintro ⟨V,_,G,S,_,h⟩
    exact ceiling h
  intro h
  exact ⟨Label D a,inferInstance,Arc,Base D a,simple,realization h⟩

/-- Equal indices bound the diameter increase after restricting to the clan. See `cor:bound`. -/
theorem equalBound {n a D : ℕ} (h : Possible n n a D) :
    D - a ≤ (n-1)/3 := by
  obtain ⟨_,_,_,_,had,hg⟩ := (classification n n a D).mp h
  rcases had.eq_or_lt with he|he
  · omega
  have := hg he
  omega

/-- Each positive index has a clan attaining the extremal diameter increase. See `cor:sharp`. -/
theorem equalSharp {n : ℕ} (hn : 0 < n) :
    Possible n n (n - (n-1)/3) n := by
  apply (classification _ _ _ _).mpr
  unfold Admissible
  omega

end DirectedClan
