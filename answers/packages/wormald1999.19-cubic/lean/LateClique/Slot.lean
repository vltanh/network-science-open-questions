module

public import LateClique.DisconnectionDefs
public import LateClique.ExactStage

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

abbrev Slot (L : ℕ) := Fin L × Bool
abbrev Drawing (n L : ℕ) := Slot L → Fin n

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}


/-- Position of an endpoint in a word of ordered pairs, starting at zero. -/
def position (p : Slot L) : ℕ := 2*p.1.val + p.2.toNat

@[simp] lemma pos_left (a : Fin L) : position (a,false) = 2*a.val := by simp [position]
@[simp] lemma pos_right (a : Fin L) : position (a,true) = 2*a.val+1 := by simp [position]

lemma pos_lt (p : Slot L) : position p < 2*L := by
  obtain ⟨a,_|_⟩ := p <;> simp; omega

lemma pos_inj {p q : Slot L} (h : position p = position q) : p = q := by
  obtain ⟨a,_|_⟩ := p <;> obtain ⟨b,_|_⟩ := q <;> simp at h ⊢ <;> omega

lemma pos_exists (h : t < 2*L) : ∃ p : Slot L, position p = t := by
  let j : Fin L := ⟨t/2,by omega⟩
  by_cases h : t%2 = 0
  · exact ⟨(j,false),by rw [pos_left]; unfold j; simp; omega⟩
  exact ⟨(j,true),by rw [pos_right]; unfold j; simp; omega⟩

def earlier (L t : ℕ) := univ.filter fun p : Slot L => position p < t

@[simp] lemma mem_earlier : p ∈ earlier L t ↔ position p < t := by simp [earlier]

lemma earlier_mono (L : ℕ) (h : i ≤ j) : earlier L i ⊆ earlier L j :=
  fun _ hp => mem_earlier.mpr ((mem_earlier.mp hp).trans_le h)

@[simp] lemma earlier_zero (L : ℕ) : earlier L 0 = ∅ := by ext; simp
@[simp] lemma earlier_all (L : ℕ) : earlier L (2*L) = univ := by ext; simp [pos_lt]

lemma earlier_succ (hp : position p = t) :
    earlier L (t+1) = insert p (earlier L t) := by
  ext q
  rw [mem_insert,mem_earlier,mem_earlier]
  exact ⟨fun h => (Nat.lt_succ_iff.mp h).eq_or_lt.imp
      (fun h => pos_inj (h.trans hp.symm)) id,
    fun h => h.elim (by rintro rfl; omega) (fun h => by omega)⟩

lemma earlier_card (h : t ≤ 2*L) : #(earlier L t) = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨p,hp⟩ := pos_exists h
    rw [earlier_succ hp,card_insert_of_notMem (by simp [hp]),ih (by omega)]

abbrev Block (b L : ℕ) := Fin (L/b+1)

def block (b : ℕ) (p : Slot L) : Block b L :=
  ⟨p.1.val/b,Nat.lt_succ_of_le (Nat.div_le_div_right p.1.isLt.le)⟩

def start (b t : ℕ) : ℕ := 2*(b*((t/2)/b))

lemma start_le (b t : ℕ) : start b t ≤ t := by
  have h := Nat.mul_div_le (t/2) b
  unfold start
  omega

lemma start_gap (hb : 0 < b) (t : ℕ) : t < start b t + 2*b := by
  have h1 := Nat.div_add_mod (t/2) b
  have h2 := Nat.mod_lt (t/2) hb
  unfold start
  omega

lemma start_position (b : ℕ) (p : Slot L) :
    start b (position p) = 2*(b*(block b p).val) := by
  obtain ⟨a,_|_⟩ := p <;> simp only [pos_left,pos_right,block,start] <;>
    rw [show _ / 2 = a.val by omega]

lemma before_block (hb : 0 < b) (p q : Slot L) :
    position q < start b (position p) ↔ (block b q).val < (block b p).val := by
  rw [start_position]
  change _ ↔ q.1.val/b < (block b p).val
  rw [Nat.div_lt_iff_lt_mul hb]
  obtain ⟨x,_|_⟩ := q <;> simp only [pos_left,pos_right]
  all_goals rw [Nat.mul_comm b]; omega

lemma block_bound (hb : 0 < b) (r : Block b L) : #(univ.filter
    fun p : Slot L => block b p = r) ≤ 2*b := by
  let f (p : Slot L) := position p - 2*(b*r.val)
  have h (p : Slot L) (hp : block b p = r) :
      2*(b*r.val) ≤ position p ∧ position p < 2*(b*r.val)+2*b := by
    rw [← hp,← start_position]
    exact ⟨start_le _ _,start_gap hb _⟩
  have hg := card_le_card_of_injOn f (t:=range (2*b)) (s:=univ.filter
      fun p : Slot L => block b p = r) (by
    intro p hp
    obtain ⟨hl,hu⟩ := h p (mem_filter.mp hp).2
    rw [mem_coe,mem_range]
    unfold f
    omega) (by
    intro p hp q hq he
    have h1 := (h p (mem_filter.mp hp).2).1
    have h2 := (h q (mem_filter.mp hq).2).1
    apply pos_inj
    unfold f at he
    omega)
  simpa using hg

end LateClique
