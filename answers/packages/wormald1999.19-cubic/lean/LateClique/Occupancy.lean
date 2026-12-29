module

public import LateClique.Slot

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

def countAt (ω : Drawing n L) (t : ℕ) (v : Fin n) :=
  #((earlier L t).filter fun p => ω p = v)

def withinCap (d : ℕ) (ω : Drawing n L) (t : ℕ) := ∀ v, countAt ω t v ≤ d

def available (d : ℕ) (ω : Drawing n L) (t : ℕ) :=
  univ.filter fun v => countAt ω t v < d

@[simp] lemma in_available : v ∈ available d ω t ↔ countAt ω t v < d := by simp [available]

@[simp] lemma count_zero (ω : Drawing n L) (v) : countAt ω 0 v = 0 := by simp [countAt]
@[simp] lemma cap_zero (d : ℕ) (ω : Drawing n L) : withinCap d ω 0 := by simp [withinCap]

lemma count_mono (ω : Drawing n L) (v) (h : i ≤ j) : countAt ω i v ≤ countAt ω j v :=
  card_le_card (filter_subset_filter _ (earlier_mono _ h))

lemma available_mono (d : ℕ) (ω : Drawing n L) (h : i ≤ j) :
    available d ω j ⊆ available d ω i :=
  fun _ hv => in_available.mpr (lt_of_le_of_lt (count_mono _ _ h) (in_available.mp hv))

lemma cap_mono (h : withinCap d ω j) (hij : i ≤ j) : withinCap d ω i :=
  fun v => (count_mono _ _ hij).trans (h v)

lemma count_succ (ω : Drawing n L) (hp : position p = t) (v : Fin n) :
    countAt ω (t+1) v = countAt ω t v + if ω p = v then 1 else 0 := by
  unfold countAt
  rw [earlier_succ hp,filter_insert]
  by_cases h : ω p = v
  · simp [h,card_insert_of_notMem, hp]
  simp [h]

lemma cap_succ (hp : position p = t) (ω : Drawing n L) (d : ℕ) :
    withinCap d ω (t+1) ↔ withinCap d ω t ∧ ω p ∈ available d ω t := by
  constructor
  · intro h
    refine ⟨cap_mono h (Nat.le_succ _),?_⟩
    simpa [count_succ _ hp] using h (ω p)
  rintro ⟨h,ha⟩ v
  rw [count_succ _ hp]
  split
  · rename_i he
    subst v
    exact in_available.mp ha
  simpa using h v

lemma count_sum (ω : Drawing n L) (ht : t ≤ 2*L) : ∑ v, countAt ω t v = t := by
  simp only [countAt,card_filter]
  rw [sum_comm]
  simp [earlier_card ht]

lemma available_bound (d : ℕ) (ω : Drawing n L) (ht : t ≤ 2*L) :
    d*n ≤ t + d * #(available d ω t) := by
  have hh (v) : d ≤ countAt ω t v + (if v ∈ available d ω t then d else 0) := by
    split
    · omega
    rename_i h
    rw [in_available] at h
    omega
  have h := sum_le_sum (s := univ) fun v _ => hh v
  rw [sum_add_distrib,count_sum _ ht,sum_ite_mem,univ_inter,sum_const,sum_const,
    card_univ,Fintype.card_fin] at h
  simpa [mul_comm] using h

lemma available_drop (hp : position p = t) (d : ℕ) (ω : Drawing n L) :
    #(available d ω t) ≤ #(available d ω (t+1))+1 := by
  have hh : available d ω t ⊆ insert (ω p) (available d ω (t+1)) := by
    intro v hv
    by_cases he : ω p = v
    · exact mem_insert.mpr (Or.inl he.symm)
    exact mem_insert_of_mem (in_available.mpr (by
      rw [count_succ _ hp,ite_eq_right he,add_zero]
      exact in_available.mp hv))
  exact (card_le_card hh).trans (card_insert_le _ _)

lemma available_progress (d : ℕ) (ω : Drawing n L) (h : i ≤ t) (ht : t ≤ 2*L) :
    #(available d ω i) + t ≤ #(available d ω t) + t + (t-i) := by
  induction t,h using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    obtain ⟨p,hp⟩ := pos_exists ht
    have h1 := ih (by omega)
    have h2 := available_drop hp d ω
    omega

def agree (ω ω' : Drawing n L) (t : ℕ) := ∀ p, position p < t → ω p = ω' p

lemma agree.mono {ω' : Drawing n L} (h : agree ω ω' t) (hj : j ≤ t) :
    agree ω ω' j := fun p hp => h p (hp.trans_le hj)

lemma agree.count {ω' : Drawing n L} (h : agree ω ω' t) (v : Fin n) :
    countAt ω t v = countAt ω' t v := by
  unfold countAt
  congr 1
  exact filter_congr fun p hp => by rw [h p (mem_earlier.mp hp)]

lemma agree.available {ω' : Drawing n L} (h : agree ω ω' t) (d : ℕ) :
    available d ω t = available d ω' t := by ext v; simp [h.count]

lemma agree.cap {ω' : Drawing n L} (h : agree ω ω' t) (d : ℕ) :
    withinCap d ω t ↔ withinCap d ω' t := by simp [withinCap,h.count]

end LateClique
