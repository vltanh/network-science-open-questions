module

public import SparseColours.RootPairs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {V : Type} [Fintype V]

namespace Frame

variable (p : Frame V)
variable {x : Graph V} {u i k : V} {e : Pair V}

/-- Vertices equal to u in every minimum-cost colouring. -/
def block (x : Graph V) (u : V) := univ.filter (tied p.q x u)

@[simp] lemma mem_block : i ∈ p.block x u ↔ tied p.q x u i := by simp [block]

@[simp] lemma self_mem (x : Graph V) (u : V) : u ∈ p.block x u :=
  p.mem_block.mpr (fun _ _ => rfl)

lemma size1 (x : Graph V) (u : V) : 1 ≤ (p.block x u).card :=
  card_pos.mpr ⟨_, p.self_mem x u⟩

lemma block_mono (u : V) {y : Graph V} (hxy : x ≤ y) (h : opt p.q y = opt p.q x) :
    p.block x u ⊆ p.block y u := by
  intro v hv
  refine p.mem_block.mpr (fun c hc => (p.mem_block.mp hv) c ?_)
  exact le_antisymm ((cost_mono p.q hxy c).trans (hc.trans h).le) (opt_le _ _ _)

/-- A branch neighbour v of i agrees with the root whenever i does not. -/
def alternatives (x : Graph V) (u i : V) : Finset V :=
  univ.filter fun v =>
    i ∉ p.block x u ∧ v ∉ p.block x u ∧ branch p.q x u i v

lemma mem_alt : k ∈ p.alternatives x u i ↔
    i ∉ p.block x u ∧ k ∉ p.block x u ∧ branch p.q x u i k := by
  simp only [alternatives,mem_filter,mem_univ,true_and]

lemma alt_symm (x : Graph V) (u i k : V) :
    k ∈ p.alternatives x u i ↔ i ∈ p.alternatives x u k := by
  rw [p.mem_alt,p.mem_alt]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,fun v hv => (c v hv).symm⟩,
    fun ⟨a,b,c⟩ => ⟨b,a,fun v hv => (c v hv).symm⟩⟩

lemma alt_nil (h : i ∈ p.block x u) : p.alternatives x u i = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun v hv => (p.mem_alt.mp hv).1 h

lemma disjoint_alt (x : Graph V) (u i : V) :
    Disjoint (p.block x u) (p.alternatives x u i) :=
  disjoint_left.mpr fun _ h h' => (p.mem_alt.mp h').2.1 h

lemma fatal_alt (e : Pair V) (u : V) (h : incident u e = true) :
    fatal p.q x e ↔ other u e ∈ p.block x u := by
  rw [fatal_iff,p.mem_block]
  unfold tied
  rcases can_choose u e h with ⟨hu,ho⟩|⟨hu,ho⟩
  · rw [ho,hu]
  · rw [ho,hu]
    exact ⟨fun H c h => (H c h).symm,fun H c h => (H c h).symm⟩

lemma larger (h : opt p.q (e ::ₘ x) = opt p.q x)
    (A : Finset V) (ha : Disjoint (p.block x u) A)
    (hb : ∀ v ∈ A, branch p.q x u e.val.1 v ∧ branch p.q x u e.val.2 v) :
    (p.block x u).card + A.card ≤ (p.block (e ::ₘ x) u).card := by
  rw [← card_union_of_disjoint ha]
  apply card_le_card
  exact union_subset (p.block_mono u (Multiset.le_cons_self _ _) h)
    (fun v hv => p.mem_block.mpr (class_common p.q x e u v h (hb v hv).1 (hb v hv).2))

lemma grows_one (h : opt p.q (e ::ₘ x) = opt p.q x) (hi : e.val.1 ∈ p.block x u) :
    (p.block x u).card + (p.alternatives x u e.val.2).card ≤ (p.block (e ::ₘ x) u).card :=
  p.larger h _ (p.disjoint_alt _ _ _) fun _ hv =>
    ⟨fun c hc => Or.inl (p.mem_block.mp hi c hc), (p.mem_alt.mp hv).2.2⟩

lemma grows_two (h : opt p.q (e ::ₘ x) = opt p.q x) (u : V) :
    (p.block x u).card + (p.alternatives x u e.val.1 ∩ p.alternatives x u e.val.2).card ≤
      (p.block (e ::ₘ x) u).card :=
  p.larger h _ ((p.disjoint_alt x u e.val.1).mono_right inter_subset_left)
    fun _ hv => ⟨(p.mem_alt.mp (mem_inter.mp hv).1).2.2, (p.mem_alt.mp (mem_inter.mp hv).2).2.2⟩

lemma root_growth (h : opt p.q (e ::ₘ x) = opt p.q x) (he : incident u e = true) :
    (p.block (e ::ₘ x) u).card ≤
      (p.block x u).card + (p.alternatives x u (other u e)).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro v hv
  apply mem_union.mpr
  by_cases h' : v ∈ p.block x u
  · exact Or.inl h'
  refine Or.inr (p.mem_alt.mpr ⟨?_,h',?_⟩)
  · intro hi
    have := (p.fatal_alt e u he).mpr hi
    exact (ne_of_lt this) h.symm
  · intro c hc
    by_cases heq : c e.val.1 = c e.val.2
    · left
      rcases can_choose u e he with ⟨hu,ho⟩|⟨hu,ho⟩
      · rw [ho,hu,heq]
      · rw [ho,hu,heq]
    · exact Or.inr (p.mem_block.mp hv c ((survives p.q h c).mpr ⟨hc,heq⟩))

/-- Conditional chance that a uniform incident edge raises the minimum cost. -/
def risk (u : V) (x : Graph V) : ℝ :=
  ((p.block x u).card - 1 : ℝ) / (Fintype.card V - 1 : ℝ)

def hazard (r : ℕ) (u : V) (x : Graph V) : ℝ :=
  if opt p.q x = r then p.risk u x else 0

def live (r : ℕ) (u : V) (x : Graph V) : ℝ :=
  if opt p.q x = r ∧ u ∈ active p.q x then 1 else 0

lemma live_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.live r u x := by
  unfold live
  split <;> norm_num

lemma live_avg (r : ℕ) (x : Graph V) :
    avg (fun u => p.live r u x) = activity p.q r x := by
  by_cases h : opt p.q x = r
  · simp [active_at,h,live,avg,fraction,div_eq_mul_inv,mul_comm]
  · simp [active_at,h,live]

include p in
lemma nsub : 0 < (Fintype.card V:ℝ) - 1 := by linarith only [p.n2]

lemma risk_nn (u : V) (x : Graph V) : 0 ≤ p.risk u x :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast p.size1 x u)) p.nsub.le

lemma hazard_nn (r : ℕ) (u : V) (x : Graph V) : 0 ≤ p.hazard r u x := by
  unfold hazard
  split
  · exact p.risk_nn u x
  · exact le_rfl

lemma risk_le (u : V) (x : Graph V) : p.risk u x ≤ 1 :=
  div_le_one_of_le₀ (sub_le_sub (by exact_mod_cast (p.block x u).card_le_univ) le_rfl)
    p.nsub.le

lemma hazard_le (r : ℕ) (u : V) (x : Graph V) : p.hazard r u x ≤ 1 := by
  unfold hazard
  split
  · exact p.risk_le u x
  · exact zero_le_one

lemma incident_fatal (u : V) (x : Graph V) :
    avg (fun e => flag (incident u) e * (if fatal p.q x e then 1 else 0)) =
      (2 / Fintype.card V) * p.risk u x := by
  have h (e : Pair V) :
      flag (incident u) e * (if fatal p.q x e then (1:ℝ) else 0) =
      flag (incident u) e * (if other u e ∈ p.block x u then 1 else 0) := by
    by_cases he : incident u e = true
    · simp only [p.fatal_alt e u he]
    · simp [flag,he]
  simp only [h]
  rw [other_avg u (fun i => if i ∈ p.block x u then 1 else 0)]
  have he : (∑ i, if u ≠ i then if i ∈ p.block x u then (1:ℝ) else 0 else 0) =
      ((p.block x u).card : ℝ) - 1 := by
    have hh (i : V) : (if u ≠ i then if i ∈ p.block x u then (1:ℝ) else 0 else 0) =
        if i ∈ (p.block x u).erase u then 1 else 0 := by simp [mem_erase,ite_and,ne_comm]
    simp only [hh,sum_boole,filter_mem_eq_inter,univ_inter,
      card_erase_of_mem (p.self_mem x u),Nat.cast_sub (p.size1 _ _),Nat.cast_one]
  rw [he,risk]

lemma incident_hazard (r : ℕ) (u : V) (x : Graph V) :
    avg (fun e => flag (incident u) e * charged p.q r x e) =
      (2 / Fintype.card V) * p.hazard r u x := by
  by_cases h : opt p.q x = r
  · simpa only [charged,hazard,h,ite_true,true_and] using p.incident_fatal u x
  · simp [charged,hazard,h]

lemma zero_risk (h : u ∉ active p.q x) : p.risk u x = 0 := by
  have he : ∀ e, flag (incident u) e * (if fatal p.q x e then (1:ℝ) else 0) = 0 := by
    intro e
    by_cases hi : incident u e = true
    · have hf : ¬fatal p.q x e :=
        fun he => h (mem_filter.mpr ⟨mem_univ _,e,hi,he⟩)
      simp [hf]
    · simp [flag,hi]
  have h₀ := p.incident_fatal u x
  simp only [he,avg_zero] at h₀
  exact (mul_eq_zero.mp h₀.symm).resolve_left (div_pos (by norm_num) p.npos).ne'

lemma no_incidence (h : degree (incident u) x = 0) : u ∉ active p.q x := by
  intro hu
  apply identify_fails p.q p.hq x u hu
  obtain ⟨c,hc⟩ := exists_opt p.q x
  refine ⟨c,0,?_,fun e he hi => (degree_miss h e he hi).elim⟩
  exact (cost_mono p.q (rest_le (incident u) x) c).trans hc.le

end Frame

end SparseColours.Occ
