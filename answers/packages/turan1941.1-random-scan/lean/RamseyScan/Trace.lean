module

public import RamseyScan.Scan
public import RamseyScan.Truncate

@[expose] public section

namespace RamseyScan

open Finset Relation

variable {α : Type}

/-- At a label of the surviving colour the final colour distinguishes a
blocked visit from a change. The distinguished root is a monochromatic set. -/
def Blue (d : α → Bool) (c : Bool) (q : Option α) : Prop :=
  q.elim False fun u => d u = c

def Live (H : Family α) (x : α → Bool) (τ : α → ℕ) (T P : ℕ) (c : Bool)
    (q : Option α) : Prop :=
  q.elim True fun u =>
    T ≤ τ u ∧ τ u < P ∧ x u = c ∧
    (scan H x τ P u = c →
      Blocked H (scan H x τ (τ u)) c u ∧ ¬ Blocked H (scan H x τ T) c u)

def Fits (H : Family α) (x : α → Bool) (τ : α → ℕ) (P : ℕ) (c : Bool)
    (q : Option α) (F : Finset α) : Prop :=
  (∀ v, q = some v → v ∈ F) ∧
  (Blue (scan H x τ P) c q →
    F ∈ H (!c) ∧ ∀ v ∈ F, q ≠ some v → scan H x τ (cutoff τ P q) v = !c) ∧
  (¬ Blue (scan H x τ P) c q →
    F ∈ H c ∧ Mono (scan H x τ (cutoff τ P q)) c F)

theorem find_cells (H : Family α) (x : α → Bool) (τ : α → ℕ) (T P : ℕ) (c : Bool)
    (bad : ∃ F ∈ H c, Mono (scan H x τ P) c F) :
    ∃ F : Option α → Finset α,
      ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q) := by
  suffices ∀ q, ∃ F, Live H x τ T P c q → Fits H x τ P c q F from
    Classical.axiomOfChoice this
  rintro (_|u)
  · obtain ⟨F,hf,hm⟩ := bad
    exact ⟨F, fun _ => ⟨by simp, fun h => False.elim h, fun _ => ⟨hf, hm⟩⟩⟩
  by_cases hv : Live H x τ T P c (some u)
  · obtain ⟨-,ht,hx,hb⟩ := hv
    by_cases h : scan H x τ P u = c
    · obtain ⟨F,hF,hu,other⟩ := (hb h).1
      refine ⟨F, fun _ => ⟨?_, fun _ => ⟨hF,?_⟩,fun hn => (hn h).elim⟩⟩
      · rintro v he
        exact (Option.some.inj he) ▸ hu
      · exact fun v hv hn => other v hv (fun he => hn (congrArg some he.symm))
    · have hn := (change_iff H x τ ht).mp (fun he => h (he.trans hx))
      rw [hx] at hn
      obtain ⟨F,hF,hu,hm⟩ := hn.1
      refine ⟨F, fun _ => ⟨?_,fun hh => (h hh).elim,fun _ => ⟨hF,hm⟩⟩⟩
      exact fun v he => (Option.some.inj he) ▸ hu
  · exact ⟨∅, fun hh => (hv hh).elim⟩

/-- The full graph of allowable dependencies. Every arc uses a shared
label and strictly decreases the visit time. -/
def Link (H : Family α) (x : α → Bool) (τ : α → ℕ) (T P : ℕ) (c : Bool)
    (F : Option α → Finset α) (p q : Option α) : Prop :=
  Live H x τ T P c q ∧ cutoff τ P q < cutoff τ P p ∧
  (Blue (scan H x τ P) c q ↔ ¬ Blue (scan H x τ P) c p) ∧
  ∃ v ∈ F p, q = some v

variable {H : Family α} {x : α → Bool} {τ : α → ℕ} {T P : ℕ}
    {c : Bool} {F : Option α → Finset α}

theorem Live.bounds {q : Option α} (hq : Live H x τ T P c q) (ht : T ≤ P) :
    T ≤ cutoff τ P q ∧ cutoff τ P q ≤ P := by
  cases q with
  | none => exact ⟨ht,le_rfl⟩
  | some v => exact ⟨hq.1,hq.2.1.le⟩

theorem Live.red_early {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hτ : Function.Injective τ) (ht : T ≤ P)
    (red : ¬ Blue (scan H x τ P) c q) :
    F q ∈ H c ∧ Mono x c (F q) ∧ Mono (scan H x τ T) c (F q) := by
  obtain ⟨hf,hm⟩ := (fit _ hq).2.2 red
  have nb := no_birth H x τ _ hτ c (F q) hf hm
  exact ⟨hf,nb.1,nb.2 T (hq.bounds ht).1⟩

theorem Live.earlier_red {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hτ : Function.Injective τ) (ht : T ≤ P)
    (red : ¬ Blue (scan H x τ P) c q)
    {v : α} (hv : v ∈ F q) (he : τ v < cutoff τ P q) :
    scan H x τ P v = c ∧ Blocked H (scan H x τ (τ v)) c v := by
  obtain ⟨hf,hm⟩ := (fit _ hq).2.2 red
  have nb := no_birth H x τ _ hτ c (F q) hf hm
  have hd := (fixed_after H x τ he (hq.bounds ht).2).trans (hm _ hv)
  refine ⟨hd,?_⟩
  by_contra h
  have hvP := he.trans_le (hq.bounds ht).2
  have hbad := (change_iff H x τ hvP).not.mp (not_not.mpr (hd.trans (nb.1 _ hv).symm))
  rw [nb.1 _ hv] at hbad
  exact hbad ⟨⟨F q,hf,hv,nb.2 _ he.le⟩,h⟩

theorem Live.red_link {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hτ : Function.Injective τ) (ht : T ≤ P)
    (red : ¬ Blue (scan H x τ P) c q)
    {v : α} (hv : v ∈ F q) (he : τ v < cutoff τ P q)
    (hn : ¬ Blocked H (atTime x τ (scan H x τ T) (min T (τ v))) c v) :
    Link H x τ T P c F q (some v) := by
  obtain ⟨hd,hb⟩ := hq.earlier_red fit hτ ht red hv he
  rw [scan_atTime H x τ (min_le_left _ _)] at hn
  have hvT : T ≤ τ v := le_of_not_gt fun hh => hn (by rw [min_eq_right hh.le]; exact hb)
  rw [min_eq_left hvT] at hn
  exact ⟨⟨hvT,he.trans_le (hq.bounds ht).2,(hq.red_early fit hτ ht red).2.1 v hv,
    fun _ => ⟨hb,hn⟩⟩,he,iff_of_true hd red,v,hv,rfl⟩

theorem Live.blue_link {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hb : Blue (scan H x τ P) c q)
    {v : α} (hv : v ∈ F q) (hne : q ≠ some v)
    (hc : scan H x τ T v = c) :
    Link H x τ T P c F q (some v) := by
  cases q with
  | none => exact False.elim hb
  | some u =>
    have hv' : scan H x τ (τ u) v = !c := ((fit _ hq).2.1 hb).2 v hv hne
    have het : T ≤ τ v := by
      by_contra! he
      rw [fixed_after H x τ he hq.1,hc] at hv'
      simp at hv'
    have he : τ v < τ u := by
      by_contra! h
      rw [before_visit H x τ h] at hv'
      rw [before_visit H x τ het,hv'] at hc
      simp at hc
    have hn : scan H x τ P v ≠ c := by
      rw [fixed_after H x τ he hq.2.1.le,hv']
      simp
    rw [before_visit H x τ het] at hc
    exact ⟨⟨het,he.trans hq.2.1,hc,fun h => (hn h).elim⟩,
      he,iff_of_false hn (not_not.mpr hb),v,hv,rfl⟩

theorem Live.blue_child {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hb : Blue (scan H x τ P) c q) :
    ∃ v ∈ F q, Link H x τ T P c F q (some v) := by
  cases q with
  | none => exact False.elim hb
  | some u =>
    by_contra! hn
    apply (hq.2.2.2 hb).2
    refine ⟨F (some u),((fit _ hq).2.1 hb).1,(fit _ hq).1 u rfl,?_⟩
    intro v hv hne
    exact Bool.eq_not_of_ne fun he =>
      hn v hv (hq.blue_link fit hb hv (fun h => hne (Option.some.inj h).symm) he)

theorem Live.blue_only {u : α} (hq : Live H x τ T P c (some u))
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hb : Blue (scan H x τ P) c (some u))
    {v : α} (hv : v ∈ F (some u)) (hx : x v = c) (hd : scan H x τ P v = c) :
    v = u := by
  by_contra hn
  have hcol : scan H x τ (τ u) v = !c :=
    ((fit _ hq).2.1 hb).2 v hv (fun he => hn (Option.some.inj he).symm)
  rw [← scan_atTime H x τ hq.2.1.le] at hcol
  simp [atTime,hx,hd] at hcol

theorem Live.same_type {u v : α} (hu : Live H x τ T P c (some u))
    (hv : Live H x τ T P c (some v))
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hτ : Function.Injective τ) (ht : T ≤ P)
    (hmem : v ∈ F (some u))
    (same : Blue (scan H x τ P) c (some v) ↔ Blue (scan H x τ P) c (some u)) :
    τ u ≤ τ v := by
  by_cases hb : Blue (scan H x τ P) c (some u)
  · rw [hu.blue_only fit hb hmem hv.2.2.1 (same.mpr hb)]
  · by_contra! he
    exact hb (same.mp (hu.earlier_red fit hτ ht hb hmem he).1)

theorem Live.permanent_blue {q : Option α} (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hb : Blue (scan H x τ P) c q)
    {v : α} (hv : v ∈ F q) (ht : P ≤ τ v) :
    x v = !c := by
  cases q with
  | none => exact False.elim hb
  | some u =>
    have ht' : τ u < τ v := hq.2.1.trans_le ht
    have hcol : scan H x τ (τ u) v = !c :=
      ((fit _ hq).2.1 hb).2 v hv (fun he => ht'.ne (congrArg τ (Option.some.inj he)))
    rwa [before_visit H x τ ht'.le] at hcol

theorem Live.unique {p q : Option α} (hp : Live H x τ T P c p)
    (hq : Live H x τ T P c q)
    (fit : ∀ q, Live H x τ T P c q → Fits H x τ P c q (F q))
    (hτ : Function.Injective τ) (ht : T ≤ P) (per : Permanent H τ P)
    (he : F p = F q) : p = q := by
  have separate : ∀ {r s}, Live H x τ T P c r → Live H x τ T P c s →
      F r = F s → Blue (scan H x τ P) c r → Blue (scan H x τ P) c s := by
    intro r s hr hs eh hb
    by_contra hn
    obtain ⟨v,hv,hp⟩ := per _ _ ((fit _ hr).2.1 hb).1
    have hx := hr.permanent_blue fit hb hv hp
    rw [(hs.red_early fit hτ ht hn).2.1 v (eh ▸ hv)] at hx
    simp at hx
  have same := Iff.intro (separate hp hq he) (separate hq hp he.symm)
  have nr : ∀ {v}, Live H x τ T P c (some v) →
      (Blue (scan H x τ P) c (some v) ↔ Blue (scan H x τ P) c none) →
      F (some v) = F none → False := by
    intro v hv heq hf
    have hmem := (fit _ hv).1 v rfl
    rw [hf] at hmem
    exact heq.mp (((fit none trivial).2.2 id).2 v hmem)
  cases p <;> cases q
  · rfl
  · exact (nr hq same.symm he.symm).elim
  · exact (nr hp same he).elim
  · apply congrArg some
    apply hτ
    apply le_antisymm
    · exact hp.same_type hq fit hτ ht (he.symm ▸ (fit _ hq).1 _ rfl) same.symm
    · exact hq.same_type hp fit hτ ht (he ▸ (fit _ hp).1 _ rfl) same


end RamseyScan
