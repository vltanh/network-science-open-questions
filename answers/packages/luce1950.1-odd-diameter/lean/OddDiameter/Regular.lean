module

public import OddDiameter.Outside

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

structure Regular (G : V → Finset V) (k s t : ℕ) : Prop extends Case G k s t where
  hs₂ : 2 ≤ s
  ts : t ≤ s+1
  exclude : ∀ c, Terminal G s c → ¬ Binary G c

omit [Fintype V] in
lemma binary_fork (hs : 1 ≤ s) (hf : Fork G s a) : Binary G a := by
  refine ⟨hf.2, fun z hz hb => ?_⟩
  obtain ⟨c, hc⟩ := hf.1.2 _ hz
  have := run_distance hc hb (.stop z)
  omega

lemma Case.rich_exit (C : Case G k s t) (hb : Terminal G s b) :
    ∃ y ∈ G b, Rich G s t y := by
  obtain ⟨x, hx⟩ := hb
  obtain ⟨T, w, R⟩ := C.root hx
  obtain ⟨y, hy⟩ := R.choose_free
  exact ⟨y, T.subtree _ (R.mem_free.mp hy).1, R.rich hy⟩

lemma Case.regular (C : Case G k s t) (hb : Terminal G s b)
    (he : ∀ c, Terminal G s c → ¬ Binary G c) : Regular G k s t := by
  obtain ⟨y, _, hy⟩ := C.rich_exit hb
  obtain ⟨z, hz⟩ := card_pos.mp (C.h.positive y)
  obtain ⟨a, hr, hf⟩ := hy _ hz
  have := C.limit hr
  have hn : t-2 ≠ s := by
    intro h
    rw [h] at hr
    exact he a ⟨z, hr⟩ (binary_fork C.hs hf)
  have ht := C.ht
  exact ⟨C, by omega, by omega, he⟩

namespace Regular

variable (D : Regular G k s t)

include D

lemma terminal_branch (hb : Terminal G s b) : Branch G b := by
  obtain ⟨x, hx⟩ := hb
  exact hx.ends D.h.enlarge D.stop

lemma rich_chain (hy : Rich G s t y) (hn : ¬ Branch G y) :
    t ≤ s ∧ ∃ a, Run G y a (t-1) ∧ Fork G s a := by
  obtain ⟨z, hz⟩ := D.h.singleton hn
  obtain ⟨a, hr, hf⟩ := hy z (by simp [hz])
  have ht := D.ht
  have hu : Run G y a (t-1) := by
    rw [show t-1 = t-2+1 by omega]
    exact .step hz hr
  refine ⟨?_, a, hu, hf⟩
  have := D.ts
  by_contra! hh
  rw [show t-1 = s by omega] at hu
  exact D.exclude a ⟨y, hu⟩ (binary_fork D.hs hf)

lemma not_full (hb : Terminal G s b) : ¬ Full G s b := by
  intro hf
  obtain ⟨y, he, hy⟩ := D.rich_exit hb
  obtain ⟨a, ha⟩ := hf.2 _ he
  obtain ⟨hs, z, hr, hz⟩ := D.rich_chain hy (ha.first_nonbranch D.hs₂)
  have := run_distance ha hz.1.1 hr.walk
  have := D.hs₂
  omega

lemma not_rich (hb : Terminal G s b) : ¬ Rich G s t b := by
  intro h
  have := D.ht
  obtain ⟨y, he, hy⟩ := D.rich_exit hb
  obtain ⟨a, ha, hf⟩ := h _ he
  have hn : ¬ Branch G y := by intro h; have := run_distance ha h (.stop y); omega
  obtain ⟨_, z, hr, _⟩ := D.rich_chain hy hn
  have := run_distance hr hf.1.1 ha.walk
  omega

lemma rich_distance (hb : Terminal G s b) (hy : Rich G s t y) (hw : Walk G y b i) :
    s+t ≤ i := by
  have ht := D.ht
  have hbr := D.terminal_branch hb
  cases i with
  | zero => exact False.elim (D.not_rich hb (hw.zero ▸ hy))
  | succ i =>
    obtain ⟨z, hz, hp⟩ := hw.first
    obtain ⟨a, hr, hf⟩ := hy _ hz
    have hi := run_distance hr hbr hp
    have hn : a ≠ b := by intro e; subst a; exact D.not_full hb hf.1
    have := full_distance hf.1 hbr hn (hr.remainder hp hi)
    omega

lemma fewer (hb : Terminal G s b) (hc : Terminal G s c) (hne : c ≠ b) :
    richCount G s t c < (G c).card := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨i, hi, hw⟩ := D.h.close x b
  have ht := run_distance hx (D.terminal_branch hb) hw
  have hp := hx.remainder hw ht
  cases hj : i-s with
  | zero => rw [hj] at hp; exact False.elim (hne hp.zero)
  | succ j =>
    rw [hj] at hp
    obtain ⟨y, hy, ha⟩ := hp.first
    have hn : ¬ Rich G s t y := by
      intro hh
      have := D.rich_distance hb hh ha
      have := D.eq
      omega
    exact card_lt_card ⟨filter_subset _ _, fun h => hn (mem_filter.mp (h hy)).2⟩

end Regular

end OddDiameter.Short
