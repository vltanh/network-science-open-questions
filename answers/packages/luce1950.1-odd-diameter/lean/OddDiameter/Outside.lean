module

public import OddDiameter.Rich

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

omit [Fintype V] in
lemma progress {d : ℕ} (h : Within G d) (v : V) (i : ℕ) : ∃ z, Walk G v z i := by
  induction i with
  | zero => exact ⟨_, .stop _⟩
  | succ i ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨u, hu⟩ := card_pos.mp (h.positive z)
    exact ⟨u, hz.snoc hu⟩

namespace Root

variable (R : Root T s t b w)

lemma zero_stay (hl : s+1 ≤ T.level v) (hv : R.score v = 0) (hp : Walk G v z i)
    (hi : T.level v + i ≤ 2*k+1) :
    z ∈ T.cone v ∧ T.level z = T.level v + i := by
  induction i generalizing v with
  | zero => rw [← hp.zero]; exact ⟨T.cone_self _, rfl⟩
  | succ i ih =>
    obtain ⟨u, hu, hw⟩ := hp.first
    rw [← all_children (R.zero_unused hl hv (by omega))] at hu
    have := next_level hu
    obtain ⟨hz, he⟩ := ih (v := u) (by omega) (R.zero_child hl hv hu) hw (by omega)
    exact ⟨cone_sub (cone_child hu) hz, by omega⟩

lemma zero_leaf (hl : s+1 ≤ T.level v) (hv : R.score v = 0) :
    ∃ z ∈ T.cone v, T.level z = 2*k+1 := by
  obtain ⟨z, hz⟩ := progress R.h.enlarge v (2*k+1-T.level v)
  have := T.bound v
  obtain ⟨hm, he⟩ := R.zero_stay hl hv hz (by omega)
  exact ⟨z, hm, by omega⟩

lemma back_shape (hl : s+1 ≤ T.level w) (hw : R.score w ≤ 2) :
    s+t ≤ T.level w ∧ (T.level w < 2*k+1 →
      T.unused w = 1 ∧ (∃ z, z ∈ T.children w) ∧
      ∀ z ∈ T.children w, R.score z = 0) := by
  obtain ⟨ha, hb⟩ := R.back_floor hl
  obtain ⟨hp, hu⟩ := hb ((R.fee_le hl).trans hw)
  refine ⟨hp, fun hh => ⟨hu hh, card_pos.mp ?_, ?_⟩⟩
  · have hd := T.slots w
    have := R.back.branch
    unfold Branch at this
    have := hu hh
    omega
  intro z hz
  have := R.child_le hl hz
  have := R.child_nonneg hl hz
  omega

lemma back_leaf (hl : s+1 ≤ T.level w) (hw : R.score w ≤ 2) :
    ∃ z ∈ T.cone w, T.level z = 2*k+1 := by
  by_cases he : T.level w = 2*k+1
  · exact ⟨w, T.cone_self _, he⟩
  obtain ⟨_, ⟨y, hy⟩, ha⟩ := (R.back_shape hl hw).2 (by have := T.bound w; omega)
  obtain ⟨z, hz, he⟩ := R.zero_leaf (by rw [next_level hy]; omega) (ha _ hy)
  exact ⟨z, cone_sub (cone_child hy) hz, he⟩

lemma outside_leaf :
    ∃ y ∈ R.free, ∃ z ∉ T.cone y, T.level z = 2*k+1 := by
  by_cases h₂ : 1 < R.free.card
  · obtain ⟨y, hy, v, hv, he⟩ := one_lt_card.mp h₂
    obtain ⟨hm, hn⟩ := R.mem_free.mp hv
    obtain ⟨z, hz, hd⟩ := R.zero_leaf (R.child_depth hm).ge hn
    exact ⟨y, hy, z, fun h => he (cone_only h hz (R.mem_free.mp hy).1 hm), hd⟩
  obtain ⟨y, hy⟩ := R.choose_free
  obtain ⟨hm, ho⟩ := R.mem_free.mp hy
  have hn : w ≠ b := by intro e; have := R.paid; rw [e] at this; have := R.count_free; omega
  obtain ⟨v, hv, hw⟩ := R.group R.back.branch hn
  have hl := R.child_depth hv
  have hp := R.paid_score hl.ge hw
  have he : y ≠ v := by intro e; rw [e] at ho; omega
  have ht := R.child_bound hv
  have hh := R.down hl.ge hw R.back.branch
  obtain ⟨z, hz, hd⟩ := R.back_leaf (hl.ge.trans (cone_le hw)) (by omega)
  exact ⟨y, hy, z, fun h => he (cone_only h (cone_sub hw hz) hm hv), hd⟩

lemma escape (hy : y ∈ R.free) (ha : a ∈ T.cone y) (hf : Fork G s a) (hd : T.level a = s+t)
    (hz : z ∉ T.cone y) (hm : T.level z = 2*k+1) :
    ∃ u ∈ G a, ∃ c, Run G u c s ∧ c ≠ b := by
  obtain ⟨he, ho⟩ := R.mem_free.mp hy
  have hv := R.zero_cone (R.child_depth he).ge ho ha
  obtain ⟨i, hi, hp⟩ := R.h.close a z
  have ht := R.ht
  have he := R.eq
  have hh : s < i := by
    by_contra! hx
    exact hz (cone_sub ha (R.zero_stay (by omega) hv hp (by omega)).1)
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨u, hu, hw⟩ := hp.first
    obtain ⟨c, hc⟩ := hf.1.2 _ hu
    refine ⟨u, hu, c, hc, ?_⟩
    intro e
    subst c
    have := T.best _ _ (R.run.walk.append (hc.remainder hw (by omega)))
    omega

include R in
lemma next_terminal :
    ∃ a u c, Fork G s a ∧ u ∈ G a ∧ Run G u c s ∧ c ≠ b := by
  obtain ⟨y, hy, z, hz, hm⟩ := R.outside_leaf
  obtain ⟨v, hv⟩ := card_pos.mp (R.h.positive y)
  obtain ⟨a, ha, _, hf, hd⟩ := R.free_path hy hv
  obtain ⟨u, hu, c, hc⟩ := R.escape hy ha hf hd hz hm
  exact ⟨a, u, c, hf, hu, hc⟩

end Root

end OddDiameter.Short
