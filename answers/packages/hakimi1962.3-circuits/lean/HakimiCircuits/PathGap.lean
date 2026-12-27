module

public import HakimiCircuits.Peak
public import HakimiCircuits.Reverse

@[expose] public section

open Finset
open scoped Classical

namespace HakimiCircuits

variable {A B : Adj} {V U : Finset ℕ} {s t v i j x y k m : ℕ}

theorem paths_mass_step (hg : Undirected A) (hs : s ∈ V) (hst : s ≠ t)
    (ih : ∀ i ∈ V.erase s, paths A (V.erase s) i t ≤ peak (mass A (V.erase s))) :
    paths A V s t ≤ row A V s * peak (mass A (V.erase s)) := by
  rw [paths_step A hs hst,← hg.own hs]
  unfold row
  rw [sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (ih _ hi)

theorem paths_peak (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V) :
    paths A V s t ≤ peak (mass A V) := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hst : s=t
    · rw [hst,paths_refl]; exact peak_positive _
    have ht' : t ∈ V.erase s := mem_erase.mpr ⟨Ne.symm hst,ht⟩
    have hb := paths_mass_step (t:=t) hg hs hst
      (fun i hi => ih _ (erase_ssubset hs) hi ht')
    exact le_trans hb ((peak_step _ _).1.trans_eq (congrArg peak (hg.cost hs)))

theorem paths_two (hg : Undirected A) (hs : s ∈ V) (hx : x ∈ V) (hy : y ∈ V)
    (hxy : x ≠ y) (hm : mass A V ≠ 1) :
    2*(paths A V s x + paths A V s y) ≤ 3*peak (mass A V) := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    have hp2 (h : 2 ≤ mass A V) : 2 ≤ peak (mass A V) := le_trans h (peak_ge _)
    by_cases he : mass A V = 0
    · have h0 : row A V s = 0 := by have := hg.cost hs; omega
      rw [he,show peak 0 = 1 by rfl]
      by_cases hsx : s=x
      · subst s; rw [paths_refl,paths_zero hx hxy h0]; decide
      rw [paths_zero hs hsx h0]
      have hb := paths_peak hg hs hy
      rw [he,show peak 0 = 1 by rfl] at hb
      omega
    have h2 := hp2 (by omega)
    by_cases hsx : s=x
    · subst s
      rw [paths_refl]
      have := paths_peak hg hx hy
      omega
    by_cases hsy : s=y
    · subst s
      rw [paths_refl]
      have := paths_peak hg hy hx
      omega
    have hx' : x ∈ V.erase s := mem_erase.mpr ⟨Ne.symm hsx,hx⟩
    have hy' : y ∈ V.erase s := mem_erase.mpr ⟨Ne.symm hsy,hy⟩
    by_cases hb : mass A (V.erase s) = 1
    · have hp (t : ℕ) (ht : t ∈ V.erase s) (hne : s ≠ t) :
          paths A V s t ≤ row A V s := by
        have hc := paths_mass_step hg hs hne
          (fun i hi => paths_peak hg hi ht)
        rwa [hb, show peak 1=1 by rfl,mul_one] at hc
      have hr := hg.cost hs
      rw [hb] at hr
      have h1 := two_peak (row A V s)
      rw [hr] at h1
      have h3 := hp _ hx' hsx
      have h4 := hp _ hy' hsy
      omega
    rw [paths_step A hs hsx,paths_step A hs hsy,← sum_add_distrib,mul_sum]
    have pp := (peak_step _ _).1.trans_eq (congrArg peak (hg.cost hs))
    refine le_trans ?_ (Nat.mul_le_mul_left 3 pp)
    rw [← hg.own hs]
    unfold row
    rw [sum_mul,mul_sum]
    apply sum_le_sum
    intro i hi
    have h := Nat.mul_le_mul_left (A s i)
      (ih _ (erase_ssubset hs) hi hx' hy' hb)
    nlinarith

theorem two_losses {u w : ℕ → ℕ}
    (hi : i ∈ V) (hj : j ∈ V) (hne : j ≠ i)
    (hpi : 1 ≤ w i) (hpj : 1 ≤ w j)
    (hp : ∀ a ∈ V, u a ≤ m) :
    (∑ a ∈ V, w a * u a) + 2*m ≤ V.sum w * m + (u i + u j) := by
  have hj' : j ∈ V.erase i := mem_erase.mpr ⟨hne,hj⟩
  have hua := hp _ hi
  have hub := hp _ hj
  have hp₁ : w i * u i + m ≤ w i * m + u i := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hpi
    rw [ha]; nlinarith
  have hp₂ : w j * u j + m ≤ w j * m + u j := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hpj
    rw [ha]; nlinarith
  have htail : (∑ a ∈ (V.erase i).erase j, w a * u a) ≤
      ∑ a ∈ (V.erase i).erase j, w a * m := by
    apply sum_le_sum
    exact fun a ha => Nat.mul_le_mul_left _ (hp _ (mem_of_mem_erase (mem_of_mem_erase ha)))
  rw [sum_mul,← sum_erase_add V (fun a => w a * u a) hi,
      ← sum_erase_add V (fun a => w a * m) hi,
      ← sum_erase_add _ (fun a => w a * u a) hj',
      ← sum_erase_add _ (fun a => w a * m) hj']
  omega

theorem no_branch (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hst : s ≠ t) (high : 8*paths A V s t > 7*peak (mass A V))
    (hi : i ∈ V.erase s) (hj : j ∈ V.erase s) (hpi : 1 ≤ A s i) (hpj : 1 ≤ A s j) :
    j = i := by
  by_contra hne
  have ht' : t ∈ V.erase s := mem_erase.mpr ⟨hst.symm,ht⟩
  have hp (a) (ha : a ∈ V.erase s) := paths_peak hg ha ht'
  have hb := paths_mass_step hg hs hst hp
  have cost := hg.cost hs
  rw [← cost] at high
  obtain ⟨heq,h4,h1,_⟩ := top_step _ _
    (show 8*(row A V s * peak (mass A (V.erase s))) >
      7 * peak (row A V s + mass A (V.erase s)) by omega)
  have hh := paths_two hg ht' hj hi hne h1
  rw [paths_reverse hg ht' hj,paths_reverse hg ht' hi] at hh
  have hsum := two_losses hi hj hne hpi hpj hp
  rw [← paths_step A hs hst,show (V.erase s).sum (A s) = row A V s from hg.own hs] at hsum
  have hmul := Nat.mul_le_mul_right (peak (mass A (V.erase s))) h4
  omega

/-- A recursion describing a graph consisting of one bundled path and isolates. -/
inductive Chain (A : Adj) : Finset ℕ → ℕ → ℕ → Prop where
  | last {V : Finset ℕ} {t : ℕ} (ht : t ∈ V) (h : mass A V = 0) : Chain A V t t
  | more {V : Finset ℕ} {s t i : ℕ} (hs : s ∈ V) (hst : s ≠ t) (hi : i ∈ V.erase s)
      (he : A s i = row A V s) (hl : 2 ≤ A s i) (hu : A s i ≤ 4)
      (sub : Chain A (V.erase s) i t) : Chain A V s t

theorem path_band_aux (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : mass A V ≠ 1)
    (high : 8 * paths A V s t > 7 * peak (mass A V)) :
    Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
      9 * paths A V s t = 8 * peak (mass A V)) := by
  induction V using Finset.strongInductionOn generalizing s with
  | _ V ih =>
    by_cases hst : s=t
    · subst s
      rw [paths_refl] at high
      have := peak_ge (mass A V)
      have hz : mass A V=0 := by omega
      exact ⟨Chain.last ht hz,Or.inl (by rw [paths_refl,hz];rfl)⟩
    have ht' : t ∈ V.erase s := mem_erase.mpr ⟨Ne.symm hst,ht⟩
    obtain ⟨i,hi,hpi,_⟩ := paths_next hs hst (show 0 < paths A V s t by omega)
    have he : A s i = row A V s := by
      rw [← hg.own hs]
      exact (sum_eq_single_of_mem _ hi (f:=A s) (by
        intro j hj hne
        by_contra h
        exact hne (no_branch hg hs ht hst high hi hj hpi (Nat.one_le_iff_ne_zero.mpr h)))).symm
    rw [paths_single hs hst hi he]
    rw [paths_single hs hst hi he] at high
    have hc := hg.cost hs
    rw [← he] at hc
    have child := paths_peak hg hi ht'
    have hp := Nat.mul_le_mul_left (A s i) child
    rw [← hc] at high
    have prod := (peak_step (A s i) (mass A (V.erase s))).1
    obtain ⟨heq,h4,h1,h2⟩ := top_step (A s i) (mass A (V.erase s)) (by omega)
    have ht₁ : 8 * paths A (V.erase s) i t > 7 * peak (mass A (V.erase s)) := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left (A s i) h
      rw [mul_left_comm (A s i) 8,mul_left_comm (A s i) 7] at hmul
      omega
    obtain ⟨sub,heq'⟩ := ih _ (erase_ssubset hs) hi ht' h1 ht₁
    refine ⟨Chain.more hs hst hi he (h2 (by omega)) h4 sub,?_⟩
    rw [← hc]
    rcases heq' with e | e
    · rw [e]; exact heq
    have hmp := congrArg ((A s i) * ·) e
    rw [mul_left_comm (A s i) 9,mul_left_comm (A s i) 8] at hmp
    omega

theorem path_band (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 2 ≤ mass A V) :
    8 * paths A V s t ≤ 7 * peak (mass A V) ∨
      (Chain A V s t ∧ (paths A V s t = peak (mass A V) ∨
        9 * paths A V s t = 8 * peak (mass A V))) := by
  exact or_iff_not_imp_left.mpr fun h => path_band_aux hg hs ht (by omega) (by omega)

theorem path_gap (hg : Undirected A) (hs : s ∈ V) (ht : t ∈ V)
    (hm : 2 ≤ mass A V) :
    9 * paths A V s t ≤ 8 * peak (mass A V) ∨
      (Chain A V s t ∧ paths A V s t = peak (mass A V)) := by
  rcases path_band hg hs ht hm with h | ⟨h,e|e⟩
  · left; omega
  · exact Or.inr ⟨h,e⟩
  · exact Or.inl e.le

end HakimiCircuits
