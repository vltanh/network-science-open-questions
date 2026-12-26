module

public import PositiveDiameter.Defs

public section

open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {G : V → V → Prop} {n : ℕ} {x y : V}

lemma Walk.single (h : G x y) : Walk G x y 1 := .next (.stop x) h

lemma Walk.zero (h : Walk G x y 0) : x = y := by cases h; rfl

lemma Walk.last {t : ℕ} (h : Walk G x y (t + 1)) : ∃ z, Walk G x z t ∧ G z y := by
  cases h with
  | next w e => exact ⟨_, w, e⟩

lemma Profile.level_le_target (P : Profile V n) (v : V) : P.level v ≤ P.target v := by
  unfold target
  split
  · subst v
    by_cases h : P.terminal = P.root
    · simp [h, P.initial]
    · exact (P.finalLevel h).le
  · exact le_rfl

lemma Profile.terminal_target (P : Profile V n) : P.target P.terminal = n := by
  simp [target]

lemma Profile.progress {P : Profile V n} (hf : P.Fits G) {t : ℕ}
    (hw : Walk G P.root y t) : P.level y ≤ t := by
  induction hw with
  | stop => exact P.initial.le
  | next _ he ih =>
    exact (P.level_le_target _).trans ((hf _ _ he).2.trans (Nat.succ_le_succ ih))

theorem witness {P : Profile V n} (hf : P.Fits G) {t : ℕ}
    (ht : 0 < t) (hw : Walk G P.root P.terminal t) : n ≤ t := by
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨u, w, e⟩ := hw.last
    have hj := (hf _ _ e).2
    rw [P.terminal_target] at hj
    exact hj.trans (Nat.succ_le_succ (Profile.progress hf w))

private lemma distances (h : Within G n) (x : V) :
    ∃ d : V → ℕ, ∀ y, (0 < d y ∧ d y ≤ n ∧ Walk G x y (d y)) ∧
      ∀ t, 0 < t → Walk G x y t → d y ≤ t := by
  let d := fun y => Nat.find (h x y)
  refine ⟨d, fun y => ⟨Nat.find_spec (h x y), ?_⟩⟩
  intro t ht hw
  by_cases hl : t ≤ n
  · exact Nat.find_min' (h x y) ⟨ht, hl, hw⟩
  · exact (Nat.find_spec (h x y)).2.1.trans (le_of_not_ge hl)

private lemma intermediate {d : V → ℕ}
    (hd : ∀ y, (0 < d y ∧ d y ≤ n ∧ Walk G x y (d y)) ∧
      ∀ t, 0 < t → Walk G x y t → d y ≤ t)
    {v : V} {i t : ℕ} (h : d v = t) (hi : 0 < i) (ht : i < t) :
    ∃ u, u ≠ x ∧ d u = i := by
  induction t generalizing v with
  | zero => omega
  | succ t ih =>
    have hw := (hd v).1.2.2
    rw [h] at hw
    obtain ⟨u, w, e⟩ := hw.last
    have hux : u ≠ x := by
      intro he
      subst u
      have hh := (hd v).2 1 (by decide) (.single e)
      omega
    have hu : d u = t := by
      have h₁ := (hd u).2 t (by omega) w
      have h₂ := (hd v).2 (d u + 1) (by omega) (.next (hd u).1.2.2 e)
      omega
    rcases eq_or_lt_of_le (show i ≤ t by omega) with he|hl
    · exact ⟨u, hux, hu.trans he.symm⟩
    · exact ih hu hl

theorem profile_exists (hn : 2 ≤ n) (hl : Loopless G) (h : Exact G n) :
    ∃ P : Profile V n, P.Fits G := by
  obtain ⟨h, he⟩ := h
  unfold Within at he
  push Not at he
  obtain ⟨x, y, hxy⟩ := he
  obtain ⟨d, hd⟩ := distances h x
  have hy : d y = n := by
    obtain ⟨a, b, c⟩ := (hd y).1
    by_contra hh
    exact hxy (d y) a (by omega) c
  let l := fun v => if v = x then 0 else if v = y then n else min (d v) (n - 1)
  have hlo : ∀ v, v ≠ x → v ≠ y → 0 < l v ∧ l v < n := by
    intro v hx hv
    have hp := (hd v).1.1
    simp only [l, ite_eq_right hx, ite_eq_right hv]
    omega
  have hfill : ∀ i, 0 < i → i < n → ∃ v, l v = i := by
    intro i hi hj
    obtain ⟨u, hu, hd⟩ := intermediate hd hy hi hj
    have hne : u ≠ y := by intro hz; subst u; omega
    exact ⟨u, by simp only [l, ite_eq_right hu, ite_eq_right hne]; omega⟩
  let P : Profile V n := ⟨x, y, l, by simp [l], fun h => by simp [l, h], hlo, hfill⟩
  refine ⟨P, ?_⟩
  intro u v e
  refine ⟨fun heq => hl v (heq ▸ e), ?_⟩
  have ht : P.target v ≤ d v := by
    change (if v = y then n else l v) ≤ d v
    by_cases h₁ : v = y
    · simp [h₁, hy]
    · by_cases h₂ : v = x
      · simp only [ite_eq_right h₁, l, ite_eq_left h₂]
        omega
      · simp [l, h₁, h₂]
  change P.target v ≤ l u + 1
  by_cases hu : u = x
  · subst u
    exact ht.trans ((hd v).2 1 (by decide) (.single e) |>.trans (by simp [l]))
  have hh := (hd v).2 (d u + 1) (by omega) (.next (hd u).1.2.2 e)
  have hv := (hd v).1.2.1
  simp only [l, ite_eq_right hu]
  split <;> omega

theorem exact_iff (hn : 2 ≤ n) (hl : Loopless G) :
    Exact G n ↔ Within G n ∧ ∃ P : Profile V n, P.Fits G := by
  refine ⟨fun h => ⟨h.1, profile_exists hn hl h⟩, ?_⟩
  rintro ⟨h, P, hf⟩
  refine ⟨h, ?_⟩
  intro h'
  obtain ⟨t, ht, hl, hw⟩ := h' P.root P.terminal
  have := witness hf ht hw
  omega

end PositiveDiameter
