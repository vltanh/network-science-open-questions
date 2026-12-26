module

public import OddDiameter.Search

public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b : V} {n k : ℕ}

namespace Search

private lemma fiber (T : Search G x n) (v : V) :
    ((univ.erase x).filter fun w => T.parent w = v) = T.children v := by
  ext
  simp [children]

private lemma sum_children (T : Search G x n) :
    (∑ v, (n - T.level v) * (T.children v).card) + (n+1) =
      (∑ v, (n - T.level v)) + Fintype.card V := by
  let f := fun v => n - T.level v + 1
  have ht : ∀ v, (∑ w ∈ T.children v, f w) = (n - T.level v) * (T.children v).card := by
    intro v
    rw [Nat.mul_comm]
    apply sum_const_nat
    intro w hw
    have hb := T.bound w
    have he := next_level hw
    unfold f
    omega
  have hs := sum_fiberwise (univ.erase x) T.parent f
  simp_rw [fiber, ht] at hs
  have hh := sum_erase_add univ f (mem_univ x)
  rw [← hs, show f x = n + 1 by simp [f, T.start]] at hh
  rw [hh]
  unfold f
  rw [sum_add_distrib, ← card_eq_sum_ones, card_univ]

theorem balance (T : Search G x n) {m : ℕ} (h : Within G m) :
    Fintype.card V + (∑ v, (n - T.level v) * T.unused v) =
      (n+1) + ∑ v, (n - T.level v) * load G v := by
  have ht := T.sum_children
  have hs : ∀ v, (n - T.level v) * T.unused v +
      (n - T.level v) * (T.children v).card =
      (n - T.level v) * load G v + (n - T.level v) := by
    intro v
    rw [← Nat.mul_add, T.slots, ← h.load_add, Nat.mul_add, Nat.mul_one]
  have hh := sum_congr (s₁ := (univ : Finset V)) rfl fun v _ => hs v
  rw [sum_add_distrib, sum_add_distrib] at hh
  omega

theorem parity_balance (T : Search G x (2*k+1)) (h : Budget G (2*k+1)) :
    Fintype.card V + (∑ v, T.charge k v) =
      k * excess G + 2*k+2 + ∑ v, (k+1 - T.level v) * load G v := by
  have ht := T.balance h.enlarge
  have hs : ∀ v, (2*k+1 - T.level v) * load G v + (T.level v - (k+1)) * load G v =
      k * load G v + (k+1 - T.level v) * load G v := by
    intro v
    have hb := T.bound v
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  have hh := sum_congr (s₁ := (univ : Finset V)) rfl fun v _ => hs v
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at hh
  unfold charge excess
  rw [sum_add_distrib]
  omega

lemma return_edge (T : Search G x n) (h : Within G n) :
    ∃ w, x ∈ G w ∧ T.level w < n := by
  obtain ⟨t, ht, hn, hw⟩ := h x x
  cases t with
  | zero => omega
  | succ s =>
    obtain ⟨w, he, hs⟩ := hw.last
    exact ⟨w, he, lt_of_le_of_lt (T.best _ _ hs) (by omega)⟩

lemma to_root {T : Search G x n} {w : V} (hw : x ∈ G w) : 0 < T.unused w :=
  unused_pos hw fun h => (child.mp h).1 rfl

lemma branch_exists (T : Search G x n) (h : Within G n) (hm : n < Fintype.card V) :
    ∃ b, Branch G b := by
  by_contra! hs
  obtain ⟨w, hw, hl⟩ := T.return_edge h
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt hl) (to_root (T := T) hw)
  have hu := single_le_sum (s := univ) (f := fun v => (n-T.level v)*T.unused v)
    (fun _ _ => Nat.zero_le _) (mem_univ w)
  have he : (∑ v, (n - T.level v) * load G v) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    obtain ⟨u, hu⟩ := h.singleton (hs v)
    simp [load, hu]
  have ht := T.balance h
  omega

lemma return_charge {T : Search G x (2*k+1)} {w : V}
    (hb : Branch G w) (hw : x ∈ G w) : k ≤ T.charge k w := by
  have hs := to_root (T := T) hw
  have hp : 1 ≤ load G w := by unfold Branch at hb; unfold load; omega
  have h₁ := Nat.mul_le_mul_left (T.level w - (k+1)) hp
  have h₂ := Nat.mul_le_mul_left (2*k+1 - T.level w) hs
  rw [Nat.mul_one] at h₁ h₂
  unfold charge
  omega

end Search

omit [Fintype V] in
lemma prepend_branch {v : V} {s : ℕ} (h : Within G n) (hv : Branch G v)
    (hw : Walk G v x s) (hr : Run G x b k) :
    ∃ u w, Branch G w ∧ u ∈ G w ∧ ∃ c, Run G u c k := by
  induction s generalizing x b with
  | zero =>
    obtain ⟨y, hy⟩ := card_pos.mp (h.positive v)
    cases k with
    | zero => exact ⟨y, v, hv, hy, _, .stop _⟩
    | succ k =>
      have := hr.before (Walk.stop x) (by omega)
      rw [hw.zero] at hv
      unfold Branch at hv
      omega
  | succ s ih =>
    obtain ⟨w, he, hs⟩ := hw.last
    by_cases hb : Branch G w
    · exact ⟨x, w, hb, he, b, hr⟩
    obtain ⟨u, hu⟩ := h.singleton hb
    rw [hu, mem_singleton] at he
    subst u
    have pref : ∀ {a c t}, Run G a c (t+1) → ∃ d, Run G a d t := by
      intro a c t
      induction t generalizing a with
      | zero => exact fun _ => ⟨_, .stop _⟩
      | succ t ih =>
        intro hrun
        cases hrun with
        | step e r =>
          obtain ⟨d, hd⟩ := ih r
          exact ⟨d, .step e hd⟩
    obtain ⟨d, hd⟩ := pref (Run.step hu hr)
    exact ih hs hd

lemma Budget.branch_exists (h : Budget G n) (hm : n < Fintype.card V) (x : V) :
    ∃ v, Branch G v := by
  rcases h with h|⟨hn, h⟩
  · obtain ⟨T⟩ := search_exists (Budget.close (.inl h)) x
    exact T.branch_exists h hm
  · have hs := Budget.enlarge (G := G) (n := n) (.inr ⟨hn, h⟩)
    obtain ⟨T⟩ := search_exists (Budget.close (.inl hs)) x
    exact T.branch_exists hs hn

theorem run_bound (h : Budget G n) (hm : n < Fintype.card V) (hr : HasRun G k) :
    Fintype.card V ≤ (n-k) * excess G + k+1 := by
  obtain ⟨x, b, hb⟩ := hr
  obtain ⟨v, hv⟩ := h.branch_exists hm x
  obtain ⟨s, _, hw⟩ := h.close v x
  obtain ⟨u, w, hw, hwu, c, hc⟩ := prepend_branch h.enlarge hv hw hb
  obtain ⟨T⟩ := search_exists h.close u
  have ha : ∀ z, (n-T.level z)*load G z + (T.level z-k)*load G z =
      (n-k)*load G z := by
    intro z
    by_cases hz : Branch G z
    · have := T.bound z
      have := T.branch_depth hc hz
      rw [← Nat.add_mul, show n-T.level z+(T.level z-k) = n-k by omega]
    · obtain ⟨y, hy⟩ := h.singleton hz
      simp [load, hy]
  let f := fun z => T.level z-k
  let g := fun z => n-T.level z
  have hs := sum_congr (s₁ := (univ : Finset V)) rfl fun z _ => ha z
  rw [sum_add_distrib, ← mul_sum] at hs
  have ht := T.balance h.enlarge
  have h₁ := single_le_sum (f := fun z => f z * load G z) (fun _ _ => Nat.zero_le _)
    (mem_univ w)
  have h₂ := single_le_sum (f := fun z => g z * T.unused z) (fun _ _ => Nat.zero_le _)
    (mem_univ w)
  have h₃ := Nat.mul_le_mul_left (f w)
    (show 1 ≤ load G w by unfold load; unfold Branch at hw; omega)
  have h₄ := Nat.mul_le_mul_left (g w) (Search.to_root (T := T) hwu)
  rw [Nat.mul_one] at h₃ h₄
  unfold f at h₁ h₃
  unfold g at h₂ h₄
  have := T.bound w
  have := T.branch_depth hc hw
  unfold excess
  omega

theorem longer (h : Budget G (2*k+1)) (hm : 2*k+1 < Fintype.card V)
    (hr : HasRun G (k+1)) :
    Fintype.card V ≤ k * excess G + k+2 := by
  have ht := run_bound h hm hr
  rw [show 2*k+1-(k+1) = k by omega] at ht
  omega

lemma search_shortfall (h : Budget G (2*k+1)) (hr : Run G x b k)
    (hs : ¬ HasRun G (k+1)) (T : Search G x (2*k+1))
    (hbad : k * excess G + k+2 < Fintype.card V) :
    (∑ v, T.charge k v) + 1 < (G b).card + k := by
  have hb := T.terminal_depth hr (hr.ends h.enlarge hs)
  have he : (∑ v, (k+1 - T.level v) * load G v) = load G b := by
    rw [sum_eq_single b]
    · simp [hb]
    · intro v _ hv
      by_cases hc : Branch G v
      · rw [Nat.sub_eq_zero_of_le (T.later hr hc hv), zero_mul]
      · unfold Branch at hc
        rw [show load G v = 0 by unfold load; omega, mul_zero]
    · simp
  have ht := T.parity_balance h
  have hh := h.load_add b
  omega

end OddDiameter
