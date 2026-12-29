module

public import RangeTail.FastCover
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RangeTail

namespace Fast

variable {n : ℕ} [NeZero n]

/-- Either cyclic orientation, with a specified initial state. -/
def tour (a : ZMod n × Bool) (i : Fin n) : ZMod n :=
  if a.2 then a.1 + i.val else a.1 - i.val

def adjacent (v w : ZMod n) : Prop := w = v + 1 ∨ w = v - 1

omit [NeZero n] in
lemma distinct (hn : 3 ≤ n) (v : ZMod n) : v + 1 ≠ v - 1 := by
  intro h
  have hh : ((2:ℕ) : ZMod n) = 0 := by
    have hs := (eq_sub_iff_add_eq.mp h)
    rw [add_assoc] at hs
    have : (1:ZMod n) + 1 = 0 := add_left_cancel (hs.trans (add_zero _).symm)
    simpa [one_add_one_eq_two] using this
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hn ((ZMod.natCast_eq_zero_iff 2 n).mp hh)

omit [NeZero n] in
lemma adjacent_symm (v w : ZMod n) (h : adjacent v w) : adjacent w v := by
  rcases h with rfl | rfl
  · exact Or.inr (add_sub_cancel_right _ _).symm
  · exact Or.inl (sub_add_cancel _ _).symm

lemma walk_probability (hn : 3 ≤ n) (v w : ZMod n) :
    simpleWalk adjacent v w = if adjacent v w then 1/2 else 0 := by
  have hf : univ.filter (adjacent v) = {v+1,v-1} := by
    ext y
    simp [adjacent]
  have hd : (univ.filter (adjacent v)).card = 2 := by
    rw [hf,card_pair (distinct hn v)]
  simp [simpleWalk, hd]

omit [NeZero n] in
lemma tour_injective (hn : 3 ≤ n) :
    Function.Injective (tour (n := n)) := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  have h0 := congrFun h ⟨0,by omega⟩
  have hv : v = w := by simpa [tour] using h0
  subst w
  have h1 := congrFun h ⟨1,by omega⟩
  cases b <;> cases c <;> simp_all [tour, distinct hn,Ne.symm (distinct hn v)]

lemma tour_new (a : ZMod n × Bool) :
    discovered (coord (ZMod n) n) n (tour a) = n := by
  let : DecidableEq (ZMod n) := Classical.typeDecidableEq _
  have he : (range n).image (fun i => coord (ZMod n) n i (tour a)) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨u,b⟩ := a
    cases b
    · refine mem_image.mpr ⟨(u-v).val,mem_range.mpr (ZMod.val_lt _),?_⟩
      simp [coord, ZMod.val_lt, tour]
    · refine mem_image.mpr ⟨(v-u).val,mem_range.mpr (ZMod.val_lt _),?_⟩
      simp [coord, ZMod.val_lt, tour]
  have hh := congrArg Finset.card he
  rw [card_univ,ZMod.card] at hh
  exact hh


omit [NeZero n] in
lemma tour_step (a : ZMod n × Bool) {i : ℕ} (hi : i+1 < n) :
    adjacent (coord (ZMod n) n i (tour a)) (coord (ZMod n) n (i+1) (tour a)) := by
  have ht : i < n := by omega
  obtain ⟨u,b⟩ := a
  cases b
  · right
    simp [coord,ht,hi,tour,sub_add_eq_sub_sub]
  · left
    simp [coord,ht,hi,tour,add_assoc]

lemma tour_mass (hn : 3 ≤ n) (a : ZMod n × Bool) :
    wordMass (fun _ => 1 / (n:ℝ)) (simpleWalk adjacent) (fun _ => False) n (tour a) =
      (1/2 : ℝ)^(n-1) * (1/(n:ℝ)) := by
  let f (i : ℕ) := trans (fun _ => 1/(n:ℝ)) (simpleWalk adjacent) (fun _ => False) i
    (coord (ZMod n) n (i-1) (tour a)) (coord (ZMod n) n i (tour a))
  change (∏ i ∈ range n, f i) = _
  have hh (i : ℕ) (hi : i ∈ range (n-1)) : f (i+1) = 1/2 := by
    have hstep := tour_step a (i := i) (by have := mem_range.mp hi; omega)
    simp [f,trans,walk_probability hn,hstep]
  calc
    _ = (∏ i ∈ range (n-1), f (i+1)) * f 0 := by
      rw [← prod_range_succ', show n-1+1=n by omega]
    _ = _ := by rw [prod_congr rfl hh,prod_const,card_range]; simp [f,trans]

end Fast

open Fast

/-- The simple cycle attains the upper bound from stationarity. See `prop:cycle`. -/
theorem cycleCover (n : ℕ) (hn : 3 ≤ n) [NeZero n] :
    let E : ZMod n → ZMod n → Prop := fun v w => w = v + 1 ∨ w = v - 1
    let π : ZMod n → ℝ := fun _ => 1 / (n:ℝ)
    Law π ∧ (∀ v, Law (simpleWalk E v)) ∧ (∀ v w, simpleWalk E v w = simpleWalk E w v) ∧
      prob (wordMass π (simpleWalk E) (fun _ => False) n)
        (fun ω => discovered (coord (ZMod n) n) n ω = n) = (1/2:ℝ)^(n-2) := by
  let π : ZMod n → ℝ := fun _ => 1/(n:ℝ)
  let P : ZMod n → ZMod n → ℝ := simpleWalk adjacent
  let μ := wordMass π P (fun _ => False) n
  have hπ : Law π := by simpa [π,ZMod.card] using uniform_law (ZMod n)
  have hp : ∀ v, Law (P v) := simple_law _
  have hs : ∀ v w, P v w = P w v := by
    intro v w
    unfold P
    rw [walk_probability hn,walk_probability hn]
    exact if_congr ⟨adjacent_symm v w,adjacent_symm w v⟩ rfl rfl
  have hw := wordWalk (ZMod n) n π P (fun _ => False) hπ hp
    (fun v w => by rw [hs v w])
  refine ⟨hπ,hp,hs,le_antisymm ?_ ?_⟩
  · have hU := fullTarget hw (by omega) (ZMod.card n).le 0 le_rfl zero_le_one
    simp only [ZMod.card,Nat.sub_self,pow_zero,mul_one,add_zero] at hU
    exact hU
  · rw [prob]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := μ)
      (s := univ.image (tour (n := n))) ?_ (fun ω _ _ => hw.nonneg ω))
    case refine_2 =>
      intro ω hω
      obtain ⟨a,_,rfl⟩ := mem_image.mp hω
      exact (@mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨mem_univ _,tour_new a⟩
    rw [sum_image (tour_injective hn).injOn]
    have hu (a : ZMod n × Bool) : μ (tour a) = (1/2 : ℝ)^(n-1) * (1/(n:ℝ)) := tour_mass hn a
    simp only [hu,sum_const,card_univ,Fintype.card_prod,ZMod.card,Fintype.card_bool,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [show n-1=n-2+1 by omega,pow_succ]
    have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact le_of_eq (by field_simp)

end RangeTail
