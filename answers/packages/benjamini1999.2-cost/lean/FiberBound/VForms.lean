module

public import FiberBound.VDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

namespace Virtual

namespace LP

/-- A rational affine form. Constraints require nonnegative values. -/
structure Form (I : Type) where
  c : ℚ
  a : I → ℚ

variable {I : Type}

def read (V : Finset I) (x : I → ℝ) (l : Form I) : ℝ :=
  (l.c : ℝ) + ∑ i ∈ V, l.a i * x i

def valid (V : Finset I) (S : Finset (Form I)) (x : I → ℝ) : Prop :=
  ∀ l ∈ S, 0 ≤ read V x l

def combine (a b : ℚ) (l k : Form I) : Form I :=
  ⟨a*l.c + b*k.c, fun i => a*l.a i + b*k.a i⟩

lemma read_combine (V : Finset I) (x : I → ℝ) (a b : ℚ) (l k : Form I) :
    read V x (combine a b l k) = a * read V x l + b * read V x k := by
  simp only [read,combine,Rat.cast_add,Rat.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

lemma read_insert (V : Finset I) (x : I → ℝ) (l : Form I) (i : I) (hi : i ∉ V) :
    read (insert i V) x l = read V x l + l.a i * x i := by
  rw [read,read,sum_insert hi]
  ring

lemma read_agree {V : Finset I} {x y : I → ℝ} (h : ∀ i ∈ V, x i = y i) (l : Form I) :
    read V x l = read V y l := by
  unfold read
  congr 1
  exact sum_congr rfl (fun i hi => by rw [h i hi])

def lift (x : I → ℚ) : I → ℝ := fun i => x i

lemma read_rat (V : Finset I) (x : I → ℚ) (l : Form I) :
    ∃ r : ℚ, (r:ℝ) = read V (lift x) l := by
  refine ⟨l.c + ∑ i ∈ V, l.a i * x i, ?_⟩
  simp [read,lift]

def lower (S : Finset (Form I)) (i : I) := S.filter fun l => 0 < l.a i

def upper (S : Finset (Form I)) (i : I) := S.filter fun l => l.a i < 0

def cancel (i : I) (l k : Form I) := combine (-k.a i) (l.a i) l k

/-- Pair each lower bound on a coordinate with every upper bound. -/
def project (S : Finset (Form I)) (i : I) : Finset (Form I) :=
  (S.filter fun l => l.a i = 0) ∪
    (lower S i ×ˢ upper S i).image (fun p => cancel i p.1 p.2)

def cut (V : Finset I) (i : I) (x : I → ℝ) (l : Form I) : ℝ :=
  -read V x l / l.a i

lemma cut_rat (V : Finset I) (i : I) (x : I → ℚ) (l : Form I) :
    ∃ r : ℚ, (r:ℝ) = cut V i (lift x) l := by
  obtain ⟨r,hr⟩ := read_rat V x l
  exact ⟨-r/l.a i, by simp [cut,hr]⟩

lemma lower_iff (V : Finset I) (i : I) (x : I → ℝ) {l : Form I}
    (h : 0 < l.a i) (t : ℝ) :
    0 ≤ read V x l + l.a i * t ↔ cut V i x l ≤ t := by
  have hp : (0:ℝ) < l.a i := by exact_mod_cast h
  rw [cut,div_le_iff₀ hp,mul_comm t]
  constructor <;> intro h' <;> linarith

lemma upper_iff (V : Finset I) (i : I) (x : I → ℝ) {l : Form I}
    (h : l.a i < 0) (t : ℝ) :
    0 ≤ read V x l + l.a i * t ↔ t ≤ cut V i x l := by
  have hp : (l.a i:ℝ) < 0 := by exact_mod_cast h
  rw [cut,le_div_iff_of_neg hp,mul_comm t]
  constructor <;> intro h' <;> linarith

lemma compatible (V : Finset I) (i : I) (x : I → ℝ) {l k : Form I}
    (hl : 0 < l.a i) (hk : k.a i < 0) :
    0 ≤ read V x (cancel i l k) ↔ cut V i x l ≤ cut V i x k := by
  have hp : (0:ℝ) < l.a i := by exact_mod_cast hl
  have hn : (k.a i:ℝ) < 0 := by exact_mod_cast hk
  rw [cancel,read_combine,Rat.cast_neg,cut,cut,div_le_iff₀ hp,div_mul_eq_mul_div,
    le_div_iff_of_neg hn]
  constructor <;> intro h <;> linarith


lemma combine_bounds {V : Finset I} {i : I} {S : Finset (Form I)}
    (hi : i ∉ V) {x : I → ℝ} (hs : valid (insert i V) S x) :
    valid V (project S i) x := by
  intro l hl
  rcases mem_union.mp hl with h | h
  · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    simpa [read_insert V x l i hi,h₂] using hs l h₁
  · obtain ⟨⟨u,v⟩,hmem,rfl⟩ := mem_image.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hmem
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨hv,hv'⟩ := mem_filter.mp hv
    refine (compatible V i x hu' hv').mpr (le_trans
      ((lower_iff V i x hu' (x i)).mp ?_) ((upper_iff V i x hv' (x i)).mp ?_))
    · rw [← read_insert V x u i hi]
      exact hs u hu
    · rw [← read_insert V x v i hi]
      exact hs v hv

lemma bracket {J : Type} (L U : Finset J) (f : J → ℝ)
    (h : ∀ i ∈ L, ∀ j ∈ U, f i ≤ f j) :
    ∃ r : ℝ, (r = 0 ∨ ∃ i, r = f i) ∧ (∀ i ∈ L, f i ≤ r) ∧ ∀ j ∈ U, r ≤ f j := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rcases U.eq_empty_or_nonempty with rfl | hU
    · exact ⟨0,.inl rfl,by simp,by simp⟩
    · obtain ⟨j,hj,hmin⟩ := exists_min_image U f hU
      exact ⟨f j,.inr ⟨j,rfl⟩,by simp,hmin⟩
  · obtain ⟨i,hi,hmax⟩ := exists_max_image L f hL
    exact ⟨f i,.inr ⟨i,rfl⟩,hmax,h i hi⟩

lemma restore {V : Finset I} {i : I} {S : Finset (Form I)}
    (hi : i ∉ V) {x : I → ℚ} (h : valid V (project S i) (lift x)) :
    ∃ y : I → ℚ, valid (insert i V) S (lift y) ∧ ∀ j ∈ V, y j = x j := by
  have hh (l) (hl : l ∈ lower S i) (k) (hk : k ∈ upper S i) :
      cut V i (lift x) l ≤ cut V i (lift x) k := by
    exact (compatible V i (lift x) (mem_filter.mp hl).2 (mem_filter.mp hk).2).mp
      (h _ (mem_union_right _ (mem_image.mpr ⟨(l,k),mem_product.mpr ⟨hl,hk⟩,rfl⟩)))
  obtain ⟨r,hr,hL,hU⟩ := bracket _ _ _ hh
  obtain ⟨t,ht⟩ : ∃ t : ℚ, (t:ℝ) = r := by
    rcases hr with rfl | ⟨l,rfl⟩
    · exact ⟨0,by simp⟩
    · exact cut_rat _ _ _ _
  let y := Function.update x i t
  have hy (j) (hj : j ∈ V) : y j = x j :=
    Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
  refine ⟨y,?_,hy⟩
  intro l hl
  have he : read V (lift y) l = read V (lift x) l :=
    read_agree (fun j hj => by simp [lift,hy j hj]) _
  rw [read_insert V _ _ i hi,he,show lift y i = r by simp [lift,y,ht]]
  rcases lt_trichotomy 0 (l.a i) with hp | hz | hn
  · exact (lower_iff _ _ _ hp _).mpr (hL l (mem_filter.mpr ⟨hl,hp⟩))
  · have hh := h l (mem_union_left _ (mem_filter.mpr ⟨hl,hz.symm⟩))
    simpa [← hz] using hh
  · exact (upper_iff _ _ _ hn _).mpr (hU l (mem_filter.mpr ⟨hl,hn⟩))


lemma one_coord (k : I) (S : Finset (Form I)) {c : ℝ}
    (hn : ∃ x, valid {k} S x)
    (hb : ∀ x : I → ℚ, valid {k} S (lift x) → c ≤ lift x k) :
    ∃ x : I → ℚ, valid {k} S (lift x) ∧ ∀ y, valid {k} S y → lift x k ≤ y k := by
  obtain ⟨y,hy⟩ := hn
  let g := cut ∅ k (lift (fun _ => 0))
  have bound (z : I → ℝ) (hz : valid {k} S z) (l) (hl : l ∈ lower S k) : g l ≤ z k := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hl
    apply (lower_iff _ k _ h₂ _).mp
    simpa [read] using hz l h₁
  have feasible (a : ℚ) (ha : (a:ℝ) ≤ y k) (h : ∀ l ∈ lower S k, g l ≤ a) :
      valid {k} S (lift (fun _ => a)) := by
    intro l hl
    by_cases hp : 0 < l.a k
    · have h' := (lower_iff _ k _ hp _).mpr (h l (mem_filter.mpr ⟨hl,hp⟩))
      simpa [g,read,lift] using h'
    · have hh := hy l hl
      have hle : (l.a k : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
      simp only [read,sum_singleton,lift] at hh ⊢
      exact hh.trans (add_le_add_right (mul_le_mul_of_nonpos_left ha hle) _)
  have hne : (lower S k).Nonempty := by
    by_contra h
    obtain ⟨a,ha⟩ := exists_rat_lt (min c (y k))
    have hx := hb _ (feasible a (ha.trans_le (min_le_right _ _)).le
      (fun l hl => False.elim (h ⟨l,hl⟩)))
    exact (ha.trans_le (min_le_left _ _)).not_ge hx
  obtain ⟨l,hl,hmax⟩ := exists_max_image _ g hne
  obtain ⟨a,ha⟩ : ∃ a : ℚ, (a:ℝ) = g l := cut_rat _ _ _ _
  refine ⟨fun _ => a,feasible a (ha.le.trans (bound y hy l hl)) ?_,
    fun z hz => ha.le.trans (bound z hz l hl)⟩
  exact fun m hm => (hmax m hm).trans ha.ge

/-- Minimize a designated coordinate by eliminating the others. -/
theorem minimize (k : I) (V : Finset I) (hk : k ∉ V) (S : Finset (Form I)) {c : ℝ}
    (hn : ∃ x, valid (insert k V) S x)
    (hb : ∀ x : I → ℚ, valid (insert k V) S (lift x) → c ≤ lift x k) :
    ∃ x : I → ℚ, valid (insert k V) S (lift x) ∧
      ∀ y, valid (insert k V) S y → lift x k ≤ y k := by
  induction V using Finset.induction_on generalizing S with
  | empty => exact one_coord k S hn hb
  | @insert i V hi ih =>
    have hki : k ≠ i := fun e => hk (mem_insert.mpr (.inl e))
    have hV : k ∉ V := fun h => hk (mem_insert_of_mem h)
    have hi' : i ∉ insert k V := by simp [Ne.symm hki,hi]
    rw [insert_comm k i] at hn hb ⊢
    obtain ⟨z,hz⟩ := hn
    have hb' (x : I → ℚ) (h : valid (insert k V) (project S i) (lift x)) : c ≤ lift x k := by
      obtain ⟨y,hy,e⟩ := restore hi' h
      simpa only [lift,e _ (mem_insert_self k V)] using hb y hy
    obtain ⟨x,hx,hmin⟩ := ih hV _ ⟨z,combine_bounds hi' hz⟩ hb'
    obtain ⟨y,hy,he⟩ := restore hi' hx
    refine ⟨y,hy,fun t ht => ?_⟩
    simpa only [lift,he _ (mem_insert_self k V)] using hmin t (combine_bounds hi' ht)

end LP

end Virtual

end FiberBound
