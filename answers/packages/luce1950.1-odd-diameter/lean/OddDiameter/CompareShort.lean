module

public import OddDiameter.RichCost

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

lemma cone_parent (hz : c ∈ T.cone y) (he : c ≠ y) :
    T.parent c ∈ T.cone y ∧ c ∈ T.children (T.parent c) := by
  obtain ⟨i, hi, hei⟩ := mem_cone.mp hz
  cases i with
  | zero => exact False.elim (he hei)
  | succ i =>
    have hx : c ≠ x := by intro h; rw [h, T.start] at hi; omega
    have hp := T.earlier c hx
    rw [Function.iterate_succ_apply] at hei
    exact ⟨mem_cone.mpr ⟨i, by omega, hei⟩, child.mpr ⟨hx, rfl⟩⟩

namespace Root

variable (R : Root T s t b w)

lemma late_compare (D : Regular G k s t) (hc : Terminal G s c) (hn : c ≠ w)
    (hh : s+t < T.level c) (hy : y ∈ T.children b) (hm : c ∈ T.cone y) :
    2*(load G c : ℤ) < R.score y := by
  have ht := R.ht
  have hb := D.terminal_branch hc
  have h₁ := R.child_depth hy
  have h₂ := R.down h₁.ge hm hb
  have h₃ := R.fee_le (by omega : s+1 ≤ T.level c)
  have h₄ := (R.late_floor hh hn).1
  by_contra! h
  have he : T.level c = s+t+1 := by
    by_contra hn'
    have ha : 2 ≤ (T.level c : ℤ)-s-t := by omega
    have hu : 0 ≤ (T.unused c : ℤ) := by omega
    have hv : 0 ≤ 2*(k : ℤ)+1-T.level c := by have := T.bound c; omega
    have hd : 1 ≤ (load G c : ℤ) := by unfold load; unfold Branch at hb; omega
    have := R.late_plain hh hn
    nlinarith
  have hl : T.level c < 2*k+1 := by have := R.eq; have := D.hs₂; omega
  have hu : T.unused c = 0 := by have := (R.late_floor hh hn).2 hl; omega
  have hc' : c ≠ y := by intro h; subst y; omega
  obtain ⟨hp, hd⟩ := cone_parent hm hc'
  have h₅ : T.level (T.parent c) = s+t := by have := next_level hd; omega
  have h₆ : 3 ≤ T.units (T.parent c) :=
    (R.rich_many_units D hc hu).trans (units_le (cone_child hd))
  have h₇ := R.down_units h₁.ge hp (by omega)
  have h₈ := R.mid_floor (by omega) h₅.le
  have h₉ := R.child_le (by omega) hd
  omega

include R in
lemma compare (D : Regular G k s t) (hc : Terminal G s c) (hne : c ≠ b) (hn : c ≠ w) :
    richCount G s t c ≤ richCount G s t b ∧
      (richCount G s t b ≤ richCount G s t c → c ∈ G b ∧ b ∉ G c) := by
  have hb := D.terminal_branch hc
  obtain ⟨y, hy, hm⟩ := R.group hb hne
  have hl := R.child_depth hy
  have hv := hl.ge.trans (cone_le hm)
  have h₁ := R.child_bound hy
  have h₂ := R.free_le
  by_cases hh : s+t < T.level c
  · have := R.late_compare D hc hn hh hy hm
    have := D.fewer ⟨x, R.run⟩ hc hne
    unfold load at *
    omega
  have h₃ := R.down hl.ge hm hb
  obtain ⟨h₄, h₅⟩ := R.early_compare D hc hn hv (by omega)
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨he, hj⟩ := h₅ (by omega)
  have hh' := cone_unique (T.cone_self c) hm (he.trans hl.symm)
  exact ⟨hh'.symm ▸ T.subtree b hy, hj⟩

end Root

lemma Regular.pair (D : Regular G k s t) (hr : Run G x b s) (hw : x ∈ G w)
    (hf : Fork G s w) (hc : Terminal G s c) (hne : c ≠ b) :
    richCount G s t c ≤ richCount G s t b ∧
      (richCount G s t b ≤ richCount G s t c → c ∈ G b ∧ b ∉ G c) := by
  obtain ⟨T⟩ := search_exists D.h.close x
  have R : Root T s t b w := ⟨D.toCase, hr, hw, hf.1.1⟩
  exact R.compare D hc hne fun h => D.not_full hc (h.symm ▸ hf.1)

lemma binary_terminal (C : Case G k s t) (hb : Terminal G s b) :
    ∃ c, Terminal G s c ∧ Binary G c := by
  by_contra! he
  have D := C.regular hb he
  obtain ⟨x, hx⟩ := hb
  obtain ⟨T, w, R⟩ := C.root hx
  obtain ⟨a, u, c, ha, hu, hc, _⟩ := R.next_terminal
  obtain ⟨T', w', R'⟩ := C.root hc
  obtain ⟨a', u', c', ha', hu', hc', hn⟩ := R'.next_terminal
  obtain ⟨h, h₁⟩ := D.pair hc hu ha ⟨u', hc'⟩ hn
  obtain ⟨h', h₂⟩ := D.pair hc' hu' ha' ⟨u, hc⟩ hn.symm
  exact (h₁ h').2 (h₂ h).1

end OddDiameter.Short
