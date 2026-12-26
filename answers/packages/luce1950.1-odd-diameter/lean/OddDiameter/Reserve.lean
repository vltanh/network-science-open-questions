module

public import OddDiameter.Free

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*} [Fintype V] {G : V → Finset V} {x b c : V} {k : ℕ}

noncomputable def fullCount (G : V → Finset V) (k : ℕ) (c : V) : ℕ :=
  ((G c).filter (Full G k)).card

namespace Search

variable {T : Search G x (2*k+1)} {w y v : V}

/-- A branching predecessor of the root pays the return charge. -/
structure Reserve (T : Search G x (2*k+1)) (w : V) : Prop where
  edge : x ∈ G w
  branch : Branch G w

lemma reserve_exists (h : Budget G (2*k+1)) (hr : Run G x b k) (hs : ¬ HasRun G (k+1))
    (T : Search G x (2*k+1)) : ∃ w, T.Reserve w := by
  obtain ⟨t, ht, _, hp⟩ := h.enlarge x x
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨w, hw, _⟩ := hp.last
    refine ⟨w, hw, ?_⟩
    by_contra he
    obtain ⟨u, hu⟩ := h.singleton he
    rw [hu, mem_singleton] at hw
    exact hs ⟨w, b, .step (by rw [hu, hw]) hr⟩

noncomputable def net (T : Search G x (2*k+1)) (w v : V) :=
  T.charge k v - if v = w then k-1 else 0

noncomputable def groupNet (T : Search G x (2*k+1)) (w y : V) :=
  ∑ v ∈ T.group y, T.net w v

lemma net_le (hv : T.owner v = y) : T.net w v ≤ T.groupNet w y :=
  single_le_sum (f := T.net w) (fun _ _ => Nat.zero_le _) (mem_group.mpr hv)

lemma Reserve.large (hw : T.Reserve w) : k ≤ T.charge k w := return_charge hw.branch hw.edge

lemma credit (hw : T.Reserve w) (hk : 2 ≤ k)
    (h : (∑ v, T.charge k v) + 1 < (G b).card + k) :
    (∑ v, T.groupNet w v) < (G b).card := by
  have he : ∀ v, T.charge k v = T.net w v + (if v = w then k-1 else 0) := by
    intro v
    unfold net
    by_cases e : v = w
    · subst v
      simp only [ite_true]
      have := hw.large
      omega
    · simp [e]
  have ht : (∑ v, T.groupNet w v) = ∑ v, T.net w v :=
    sum_fiberwise univ T.owner (T.net w)
  simp_rw [he] at h
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)] at h
  omega

lemma positive_paid (hw : T.Reserve w) (hk : 2 ≤ k) (hy : T.cost y ≠ 0) :
    1 ≤ T.groupNet w y := by
  by_cases he : T.owner w = y
  · apply le_trans _ (net_le he)
    have := hw.large
    simp only [net, ite_true]
    omega
  · have hf : T.groupNet w y = T.cost y := by
      apply sum_congr rfl
      intro v hv
      have hn : v ≠ w := by intro e; subst v; exact he (mem_group.mp hv)
      simp [net, hn]
    omega

lemma central (hw : T.Reserve w) (hk : 2 ≤ k) (hb : T.level b = k) :
    T.unused b + (if b = w then 1 else 0) ≤ T.groupNet w b := by
  apply le_trans _ (net_le (T := T) (v := b) (owner_self (by omega)))
  unfold net charge
  rw [hb, show 2*k+1-k = k+1 by omega, Nat.add_mul, one_mul]
  split
  · next he =>
      subst b
      have hm := to_root (T := T) hw.edge
      have hp := Nat.mul_le_mul_left k hm
      rw [Nat.mul_one] at hp
      omega
  · omega

noncomputable def paid (T : Search G x (2*k+1)) (b : V) := T.children b \ T.free b

lemma partition (T : Search G x (2*k+1)) (b : V) :
    T.unused b + (T.paid b).card + (T.free b).card = (G b).card := by
  have hh : (T.paid b).card + (T.free b).card = (T.children b).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have ht := T.slots b
  omega

lemma paid_cost {S : Finset V} (hw : T.Reserve w) (hk : 2 ≤ k) (hs : S ⊆ T.paid b) :
    T.groupNet w b + S.card ≤ ∑ v ∈ insert b S, T.groupNet w v := by
  have hne : b ∉ S := by
    intro he
    have := next_level (mem_sdiff.mp (hs he)).1
    omega
  rw [sum_insert hne, card_eq_sum_ones]
  refine Nat.add_le_add (le_refl _) (sum_le_sum fun v hv => ?_)
  obtain ⟨hm, hn⟩ := mem_sdiff.mp (hs hv)
  exact positive_paid hw hk fun h => hn (mem_free.mpr ⟨hm, h⟩)

lemma free_count (hw : T.Reserve w) (hk : 2 ≤ k) (hb : T.level b = k)
    (h : (∑ v, T.groupNet w v) < (G b).card) :
    1 + (if b = w then 1 else 0) ≤ (T.free b).card := by
  have ht := (paid_cost hw hk (Subset.refl (T.paid b))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _)
  have hp := T.partition b
  have hc := central hw hk hb
  omega

lemma group_bound (hw : T.Reserve w) (hk : 2 ≤ k) (hb : T.level b = k)
    (h : (∑ v, T.groupNet w v) < (G b).card) (hy : y ≠ b) :
    T.groupNet w y ≤ (T.free b).card := by
  have hn : y ∉ insert b ((T.paid b).erase y) := by simp [hy]
  have ht := sum_le_sum_of_subset_of_nonneg (f := T.groupNet w)
    (subset_univ (insert y (insert b ((T.paid b).erase y)))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hn] at ht
  have h₁ := paid_cost hw hk (erase_subset y (T.paid b))
  have h₂ := central hw hk hb
  have h₃ := T.partition b
  by_cases he : y ∈ T.paid b
  · rw [card_erase_of_mem he] at h₁
    omega
  · rw [erase_eq_of_notMem he] at h₁ ht
    omega

end Search

end OddDiameter
