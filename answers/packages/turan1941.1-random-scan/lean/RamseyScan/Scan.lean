module

public import RamseyScan.Defs

public section

namespace RamseyScan

open Finset

variable {α : Type} (H : Family α) (x : α → Bool) (τ : α → ℕ)

@[simp] theorem scan_zero : scan H x τ 0 = x := rfl

open scoped Classical in
theorem scan_step (P : ℕ) (v : α) :
    scan H x τ (P+1) v =
      if τ v = P ∧ Active H (scan H x τ P) (x v) v ∧ ¬ Blocked H (scan H x τ P) (x v) v
      then !x v else scan H x τ P v := by
  rfl

theorem before_visit {P : ℕ} {v : α} (h : P ≤ τ v) :
    scan H x τ P v = x v := by
  induction P with
  | zero => rfl
  | succ P ih =>
    rw [scan_step, ite_eq_right (fun he => by omega)]
    exact ih (by omega)

theorem fixed_after {P t : ℕ} {v : α} (ht : τ v < t) (hp : t ≤ P) :
    scan H x τ P v = scan H x τ t v := by
  induction P, hp using Nat.le_induction with
  | base => rfl
  | succ P h ih =>
    rw [scan_step, ite_eq_right (fun he => by omega)]
    exact ih

theorem scan_atTime {t P : ℕ} (ht : t ≤ P) :
    atTime x τ (scan H x τ P) t = scan H x τ t := by
  funext v
  by_cases hv : τ v < t
  · exact (ite_eq_left hv).trans (fixed_after H x τ hv ht)
  · exact (ite_eq_right hv).trans (before_visit H x τ (Nat.le_of_not_lt hv)).symm

theorem change_iff {v : α} {P : ℕ} (hv : τ v < P) :
    scan H x τ P v ≠ x v ↔
      Active H (scan H x τ (τ v)) (x v) v ∧
      ¬ Blocked H (scan H x τ (τ v)) (x v) v := by
  rw [fixed_after H x τ (Nat.lt_succ_self _) hv, scan_step,
    before_visit H x τ (le_refl (τ v))]
  split <;> simp_all

theorem scan_rule (P : ℕ) : Run H x τ P (scan H x τ P) := by
  intro v
  by_cases hv : τ v < P
  · rw [change_iff H x τ hv, scan_atTime H x τ hv.le]
    exact (and_iff_right hv).symm
  · simp [hv, before_visit H x τ (Nat.le_of_not_lt hv)]

theorem no_birth (P : ℕ)
    (hτ : Function.Injective τ) (c : Bool) (F : Finset α)
    (hF : F ∈ H c) (hm : Mono (scan H x τ P) c F) :
    Mono x c F ∧ ∀ t ≤ P, Mono (scan H x τ t) c F := by
  have all : ∀ t ≤ P, Mono (scan H x τ t) c F := by
    induction P with
    | zero =>
      intro t ht
      simpa [show t = 0 by omega] using hm
    | succ P ih =>
      have prev : Mono (scan H x τ P) c F := by
        intro v hv
        by_contra hvc
        have hflip : scan H x τ (P+1) v ≠ scan H x τ P v := by rw [hm v hv]; exact Ne.symm hvc
        rw [scan_step] at hflip
        split at hflip
        next hh =>
          obtain ⟨ht, -, nb⟩ := hh
          rw [before_visit H x τ ht.ge] at hvc
          have hcol : c = !x v := Bool.eq_not_of_ne (Ne.symm hvc)
          apply nb
          unfold Blocked
          rw [← hcol]
          refine ⟨F,hF,hv,?_⟩
          intro w hw hne
          have hwt : τ w ≠ P := fun he => hne (hτ (he.trans ht.symm))
          have he := hm w hw
          rw [scan_step, ite_eq_right (fun hh => hwt hh.1)] at he
          exact he
        next => exact hflip rfl
      intro t ht
      rcases Nat.eq_or_lt_of_le ht with rfl|hlt
      · exact hm
      · exact ih prev t (by omega)
  exact ⟨all 0 (Nat.zero_le _),all⟩

end RamseyScan
