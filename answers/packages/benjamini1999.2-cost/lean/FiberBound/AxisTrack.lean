module

public import FiberBound.AxisTokens

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Axis

namespace Track

open Triple Lists

open Token

abbrev State (n : ℕ) := Token × ZMod n

def exponent (x : Words) := height false x + height true x

@[simp] lemma exp_mul (x y : Words) : exponent (x*y) = exponent x + exponent y := by
  unfold exponent
  rw [height_mul,height_mul]
  ring

@[simp] lemma exp_inv (x : Words) : exponent x⁻¹ = -exponent x := by
  simp [exponent,add_comm]

@[simp] lemma exp_repeat (q : Token) (j : ℕ) : exponent (stride q ^ j) = j := by
  by_cases h : q = hub <;> simp [exponent,stride,h]

variable {n : ℕ}

def seed (s : State n) (v : Point) := act v.1 s.1
def home (s : State n) (v : Point) := (offset (seed s v))⁻¹ * v.1
def phase (s : State n) (v : Point) := s.2 + (exponent (home s v) : ZMod n)
def groupAt (s : State n) (v : Point) := baseToken (seed s v)
def start (s : State n) (v : Point) :=
  (stride (groupAt s v)^(phase s v).val)⁻¹ * home s v

def location (z : Words) (q t : Token) (j : ℕ) : Point :=
  (offset t * (stride q^j * z),())

def segment (n : ℕ) (z : Words) (q : Token) :=
  ((tokens q) ×ˢ range n).image fun p => location z q p.1 p.2

def classes (s : State n) (v : Point) := segment n (start s v) (groupAt s v)

lemma at_start [NeZero n] (s : State n) (v : Point) :
    act (start s v) s.1 = groupAt s v ∧
      s.2 + (exponent (start s v) : ZMod n) = 0 := by
  constructor
  · have h : act (home s v) s.1 = groupAt s v := by
      rw [home,map_mul,Equiv.Perm.mul_apply,map_inv]
      change (act (offset (seed s v))).symm (seed s v) = _
      rw [Equiv.symm_apply_eq,groupAt,act_offset]
    rw [start,map_mul,Equiv.Perm.mul_apply,map_inv,h]
    change (act (stride (groupAt s v) ^ _) ).symm (groupAt s v) = _
    rw [Equiv.symm_apply_eq,groupAt,act_repeat]
  rw [start,exp_mul,exp_inv,exp_repeat]
  push_cast
  rw [ZMod.natCast_zmod_val,phase]
  ring

@[simp] lemma token_in {q t : Token} : t ∈ tokens q ↔ baseToken t = q := by
  simp [tokens]

lemma located (s : State n) {z : Words} {q t : Token} {j : ℕ}
    (hz : act z s.1 = q) (ht : t ∈ tokens q) :
    seed s (location z q t j) = t := by
  rw [seed,location,map_mul,Equiv.Perm.mul_apply,map_mul,Equiv.Perm.mul_apply,hz]
  rw [←token_in.mp ht,act_repeat,act_offset]

lemma member {z : Words} {q t : Token} {j : ℕ}
    (ht : t ∈ tokens q) (hj : j < n) : location z q t j ∈ segment n z q :=
  mem_image.mpr ⟨(t,j),mem_product.mpr ⟨ht,mem_range.mpr hj⟩,rfl⟩

lemma partition [NeZero n] (s : State n) : cells (classes s) := by
  constructor
  · intro v
    have h : location (start s v) (groupAt s v) (seed s v) (phase s v).val = v := by
      simp [location,start,home]
    have h' := member (z:=start s v) (q:=groupAt s v) (token_in.mpr (rfl : baseToken (seed s v) = groupAt s v))
      (ZMod.val_lt (phase s v))
    rw [h] at h'
    exact h'
  intro v w h
  obtain ⟨⟨t,j⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨ht,hj⟩ := mem_product.mp hm
  let u := location (start s v) (groupAt s v) t j
  have ht' : seed s u = t := located s (at_start s v).1 ht
  have hg : groupAt s u = groupAt s v := (congrArg baseToken ht').trans (token_in.mp ht)
  have hh : home s u = stride (groupAt s v)^j * start s v := by
    rw [home,ht']
    simp only [u,location,inv_mul_cancel_left]
  have hp : (phase s u).val = j := by
    rw [phase,hh,exp_mul,exp_repeat]
    push_cast
    rw [add_left_comm,(at_start s v).2,add_zero]
    exact ZMod.val_natCast_of_lt (mem_range.mp hj)
  change segment n (start s u) (groupAt s u) = segment n (start s v) (groupAt s v)
  rw [start,hh,hg,hp,inv_mul_cancel_left]

def rotate (x : Words) : Equiv.Perm (State n) :=
  (act x).symm.prodCongr (Equiv.subRight (exponent x : ZMod n))

lemma invariant [NeZero n] : valid (classes (n:=n)) := by
  refine ⟨partition,fun x => ⟨rotate x,?_⟩⟩
  intro s v
  have hs : seed (rotate x s) (shift x v) = seed s v := by
    change act (v.1*x) ((act x).symm s.1) = act v.1 s.1
    rw [map_mul,Equiv.Perm.mul_apply,Equiv.apply_symm_apply]
  have hh : home (rotate x s) (shift x v) = home s v*x := by
    rw [home,hs,home,mul_assoc]
    rfl
  have hg : groupAt (rotate x s) (shift x v) = groupAt s v := congrArg baseToken hs
  have hp : phase (rotate x s) (shift x v) = phase s v := by
    rw [phase,hh,phase,exp_mul,Int.cast_add]
    change s.2 - (exponent x : ZMod n) + _ = _
    ring
  have ht : start (rotate x s) (shift x v) = start s v*x := by
    rw [start,hg,hp,hh,start,mul_assoc]
  rw [classes,ht,hg,classes,segment,segment,map_eq_image,image_image]
  apply image_congr
  intro p _
  simp [location,shift_apply,mul_assoc]

lemma at_origin (s : State n) : groupAt s origin = baseToken s.1 := by
  simp [groupAt,seed,origin]

lemma is_array {q : Token} (hq : baseToken q = q) (hn : q ≠ hub)
    (n : ℕ) (z : Words) : segment n z q = array A₀ n z := by
  have he : (tokens q).image offset = A₀.image (fun i => horiz ^ i) := by
    cases q <;> simp [baseToken] at hq hn
    all_goals
      rename_i d
      ext x
      simp only [mem_image,token_in]
      constructor
      · rintro ⟨t,ht,rfl⟩
        cases t <;> simp [baseToken] at ht
        all_goals subst d; simp [A₀,offset]
      rintro ⟨j,hj,rfl⟩
      simp only [A₀,mem_insert,mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
    · exact ⟨d0 d,rfl,by simp [offset]⟩
    · exact ⟨d1 d,rfl,by simp [offset]⟩
    · exact ⟨d3 d,rfl,rfl⟩
    · exact ⟨s0 d,rfl,by simp [offset]⟩
    · exact ⟨s1 d,rfl,by simp [offset]⟩
    · exact ⟨s3 d,rfl,rfl⟩
  ext v
  constructor
  · intro hv
    obtain ⟨⟨t,j⟩,hm,rfl⟩ := mem_image.mp hv
    obtain ⟨ht,hj⟩ := mem_product.mp hm
    have e := mem_image_of_mem offset ht
    rw [he] at e
    obtain ⟨i,hi,hi'⟩ := mem_image.mp e
    simpa only [location,stride,ite_eq_right hn,←hi',node,point] using
      array_mem (x:=z) (mem_range.mp hj) hi
  intro hv
  obtain ⟨⟨j,i⟩,hm,rfl⟩ := mem_image.mp hv
  obtain ⟨hj,hi⟩ := mem_product.mp hm
  have e := mem_image_of_mem (fun p => horiz ^ p) hi
  rw [←he] at e
  obtain ⟨t,ht,ht'⟩ := mem_image.mp e
  simpa only [location,stride,ite_eq_right hn,ht',node,point] using
    member (z:=z) ht (mem_range.mp hj)

end Track

end Axis

end FiberBound
