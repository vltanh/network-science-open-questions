module

public import OddDiameter.GroupsShort

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter.Short

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b y z u v w c a : V} {k s n t i j : ℕ}
  {T : Search G x (2*k+1)}

open Search

def Fork (G : V → Finset V) (s : ℕ) (v : V) := Full G s v ∧ (G v).card = 2

def Rich (G : V → Finset V) (s t : ℕ) (y : V) :=
  ∀ z ∈ G y, ∃ a, Run G z a (t-2) ∧ Fork G s a

noncomputable def richCount (G : V → Finset V) (s t : ℕ) (v : V) :=
  ((G v).filter (Rich G s t)).card

def Binary (G : V → Finset V) (b : V) :=
  (G b).card = 2 ∧ ∀ y ∈ G b, ¬ Branch G y

def Terminal (G : V → Finset V) (s : ℕ) (b : V) := ∃ x, Run G x b s

lemma exists_branch (hu : 2 ≤ T.units v) : ∃ z ∈ T.cone v, Branch G z := by
  by_contra! hh
  have hl : ∑ z ∈ T.cone v, load G z = 0 := by
    apply sum_eq_zero
    intro z hz
    have := hh _ hz
    unfold Branch at this
    unfold load
    omega
  unfold units at hu
  omega

namespace Root

variable (R : Root T s t b w)

lemma zero_cone (hl : s+1 ≤ T.level v) (hv : R.score v = 0) (hz : z ∈ T.cone v) :
    R.score z = 0 := by
  induction hv' : T.count v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    by_cases he : z = v
    · rwa [he]
    obtain ⟨y, hy, hm⟩ := cone_split hz he
    exact ih (T.count y) (by rw [← hv']; exact count_lt hy) (v := y)
      (by rw [next_level hy]; omega) (R.zero_child hl hv hy) hm rfl

lemma late_one (hl : s+t < T.level v) (hv : R.score v = 0) : T.units v = 1 := by
  have hh := R.ht
  have := T.units_pos v
  by_contra hn
  obtain ⟨z, hz, hb⟩ := exists_branch (T := T) (v := v) (by omega)
  exact R.zero_late (hl.trans_le (cone_le hz)) (R.zero_cone (by omega) hv hz) hb

lemma zero_run (hl : s+t < T.level v) (hv : R.score v = 0)
    (hn : T.level v + i ≤ 2*k+2) : ∃ z, Run G v z i := by
  induction i generalizing v with
  | zero => exact ⟨_, .stop _⟩
  | succ i ih =>
    obtain ⟨u, hu⟩ := R.h.singleton (R.zero_late hl hv)
    by_cases hi : i = 0
    · subst i; exact ⟨_, .step hu (.stop _)⟩
    have ht : s+1 ≤ T.level v := by have := R.ht; omega
    have hm : u ∈ T.children v := by
      rw [all_children (R.zero_unused ht hv (by omega)), hu]
      exact mem_singleton_self _
    have he := next_level hm
    obtain ⟨z, hz⟩ := ih (v := u) (by omega) (R.zero_child ht hv hm) (by omega)
    exact ⟨z, .step hu hz⟩

lemma zero_fork (hl : T.level v = s+t) (hv : R.score v = 0) : Fork G s v := by
  have ht := R.ht
  have hs := R.hs
  have he := R.eq
  have hu := R.zero_unused (by omega) hv (by omega)
  have hc := all_children hu
  have hm : (G v).card = 2 := by
    have ha := R.zero_mid (by omega) hl.le hv
    have hh : ∑ z ∈ T.children v, T.units z = (T.children v).card := by
      rw [card_eq_sum_ones]
      apply sum_congr rfl
      intro z hz
      exact R.late_one (by rw [next_level hz]; omega) (R.zero_child (by omega) hv hz)
    rw [units_recur R.h, hu, hh, hc, zero_add] at ha
    exact ha
  refine ⟨⟨hm.ge, ?_⟩, hm⟩
  intro z hz
  rw [← hc] at hz
  have := next_level hz
  exact R.zero_run (by omega) (R.zero_child (by omega) hv hz) (by omega)

lemma zero_forced (ha : s+2 ≤ T.level v) (hl : T.level v < s+t) (hv : R.score v = 0) :
    ∃ y ∈ T.children v, G v = {y} := by
  have he := R.eq
  have hs := R.hs
  have hu := R.zero_unused (by omega) hv (by omega)
  have hc := all_children hu
  have h₂ := R.zero_mid ha hl.le hv
  have hh : ∑ z ∈ T.children v, T.units z = 2*(T.children v).card := by
    rw [mul_comm 2 (T.children v).card]; apply sum_const_nat
    intro z hz
    have := next_level hz
    exact R.zero_mid (by omega) (by omega) (R.zero_child (by omega) hv hz)
  rw [units_recur R.h, hh, hc] at h₂
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (G v).card = 1 by omega)
  exact ⟨y, by simp [hc, hy], hy⟩

lemma zero_path (ha : s+2 ≤ T.level v) (hl : T.level v + i = s+t) (hv : R.score v = 0) :
    ∃ a ∈ T.cone v, Run G v a i ∧ Fork G s a ∧ T.level a = s+t := by
  induction i generalizing v with
  | zero => exact ⟨v, T.cone_self v, .stop v, R.zero_fork hl hv, hl⟩
  | succ i ih =>
    obtain ⟨y, hy, he⟩ := R.zero_forced ha (by omega) hv
    have := next_level hy
    obtain ⟨a, hm, hr, hf, ha⟩ := ih (v := y) (by omega) (by omega) (R.zero_child (by omega) hv hy)
    exact ⟨a, cone_sub (cone_child hy) hm, .step he hr, hf, ha⟩

lemma free_path (hy : y ∈ R.free) (hz : z ∈ G y) :
    ∃ a ∈ T.cone y, Run G z a (t-2) ∧ Fork G s a ∧ T.level a = s+t := by
  obtain ⟨he, hv⟩ := R.mem_free.mp hy
  have hl := R.child_depth he
  have ht := R.ht
  have hs := R.hs
  have hq := R.eq
  rw [← all_children (R.zero_unused hl.ge hv (by omega))] at hz
  have := next_level hz
  obtain ⟨a, hm, hr, hf, ha⟩ := R.zero_path (by omega) (i := t-2) (by omega)
    (R.zero_child hl.ge hv hz)
  exact ⟨a, cone_sub (cone_child hz) hm, hr, hf, ha⟩

lemma rich (hy : y ∈ R.free) : Rich G s t y := by
  intro z hz
  obtain ⟨a, _, hr, hf, _⟩ := R.free_path hy hz
  exact ⟨a, hr, hf⟩

lemma free_le : R.free.card ≤ richCount G s t b := by
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨T.subtree _ (R.mem_free.mp hy).1, R.rich hy⟩

end Root

end OddDiameter.Short
