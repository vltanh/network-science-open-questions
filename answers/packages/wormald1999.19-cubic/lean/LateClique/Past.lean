module

public import LateClique.BlockMass
public import LateClique.Sectors

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}


def pastGraph (ω : Drawing n L) (i : ℕ) : Graph (Fin n) := fun v w =>
  ∃ a : Fin L, a.val < i ∧
    ((v = ω (a,false) ∧ w = ω (a,true)) ∨ (v = ω (a,true) ∧ w = ω (a,false)))

def validPrefix (d : ℕ) (ω : Drawing n L) (i : ℕ) : Prop :=
  ∀ a : Fin L, a.val < i → (ω (a,false),ω (a,true)) ∈ options d univ (pastGraph ω a.val)

@[simp] lemma past_zero (ω : Drawing n L) : pastGraph ω 0 = emptyGraph := by
  funext x y
  simp [pastGraph,emptyGraph]

@[simp] lemma validPrefix_zero (d : ℕ) (ω : Drawing n L) : validPrefix d ω 0 := by
  simp [validPrefix]

lemma past_next (ω : Drawing n L) (a : Fin L) :
    pastGraph ω (a.val+1) = link (pastGraph ω a.val) (ω (a,false)) (ω (a,true)) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨c, hc, he⟩
    rcases (Nat.lt_succ_iff.mp hc).eq_or_lt with h|h
    · obtain rfl : c = a := Fin.ext h
      exact Or.inr he
    exact Or.inl ⟨c,h,he⟩
  rintro (⟨c,h,he⟩|he)
  · exact ⟨c,by omega,he⟩
  exact ⟨a,by omega,he⟩

lemma validPrefix_succ (d : ℕ) (ω : Drawing n L) (a : Fin L) :
    validPrefix d ω (a.val+1) ↔ validPrefix d ω a.val ∧
      (ω (a,false),ω (a,true)) ∈ options d univ (pastGraph ω a.val) := by
  constructor
  · exact fun h => ⟨fun c hc => h c (by omega),h _ (by omega)⟩
  rintro ⟨h,h'⟩ c hc
  rcases (Nat.lt_succ_iff.mp hc).eq_or_lt with he|he
  · obtain rfl : c = a := Fin.ext he
    exact h'
  exact h _ he

lemma agree.past {ω' : Drawing n L} (h : agree ω ω' (2*i)) :
    pastGraph ω i = pastGraph ω' i := by
  funext x y
  unfold pastGraph
  congr 1
  funext a
  apply propext
  apply and_congr_right
  intro ha
  rw [h (a,false) (by simp; omega),h (a,true) (by simp; omega)]

lemma agree.valid {ω' : Drawing n L} (h : agree ω ω' (2*i)) (d : ℕ) :
    validPrefix d ω i ↔ validPrefix d ω' i := by
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ha
  rw [h (a,false) (by simp; omega),h (a,true) (by simp; omega),
    (h.mono (show 2*a.val ≤ 2*i by omega)).past]

lemma pair_count (ω : Drawing n L) (a : Fin L) (v : Fin n) :
    countAt ω (2*(a.val+1)) v = countAt ω (2*a.val) v +
      (if ω (a,false) = v then 1 else 0) + (if ω (a,true) = v then 1 else 0) := by
  rw [show 2*(a.val+1)=2*a.val+1+1 by omega,count_succ _ (pos_right a),count_succ _ (pos_left a)]

lemma validPrefix.structure (h : validPrefix d ω i) (hi : i ≤ L) :
    Valid d univ (pastGraph ω i) ∧ deficit d univ (pastGraph ω i) + 2*i = d*n ∧
    ∀ v, deg (pastGraph ω i) v = countAt ω (2*i) v := by
  induction i with
  | zero => simp [empty_valid]
  | succ i ih =>
    let a : Fin L := ⟨i,hi⟩
    obtain ⟨hp,he⟩ := (validPrefix_succ d ω a).mp h
    obtain ⟨hv,hdef,hdeg⟩ := ih hp (by omega)
    change Valid d univ (pastGraph ω (a.val+1)) ∧
      deficit d univ (pastGraph ω (a.val+1)) + 2*(a.val+1) = d*n ∧
      ∀ v, deg (pastGraph ω (a.val+1)) v = countAt ω (2*(a.val+1)) v
    rw [past_next]
    refine ⟨hv.link he,?_,?_⟩
    · have h₁ := deficit_link hv.simple he
      change deficit d univ (pastGraph ω a.val) + 2*a.val = d*n at hdef
      rw [show 2*(a.val+1)=2+2*a.val by ring,← Nat.add_assoc,h₁]
      exact hdef
    intro v
    have h₁ : deg (pastGraph ω a.val) v = countAt ω (2*a.val) v := hdeg v
    obtain ⟨_,_,hne,hm⟩ := mem_options.mp he
    rw [pair_count,← h₁]
    by_cases hx : v = ω (a,false)
    · subst v
      simp [deg_link hne hm,hne.symm]
    by_cases hy : v = ω (a,true)
    · subst v
      have hh := (mem_options.mp (flip_option hv.simple he)).2.2.2
      rw [link_comm,deg_link hne.symm hh]
      rw [ite_eq_right hne,ite_eq_left rfl,Nat.add_zero]
    rw [deg_link_other _ hx hy,ite_eq_right (Ne.symm hx),ite_eq_right (Ne.symm hy),Nat.add_zero]

lemma validPrefix.active_eq (h : validPrefix d ω i) (hi : i ≤ L) :
    active d univ (pastGraph ω i) = available d ω (2*i) := by
  ext v
  simp [(h.structure hi).2.2]

lemma validPrefix.cap (h : validPrefix d ω i) (hi : i ≤ L) : withinCap d ω (2*i) := by
  intro v
  rw [← (h.structure hi).2.2 v]
  exact (h.structure hi).1.bound v

end LateClique
