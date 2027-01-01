module

public import CliqueSubdivisions.ShortRun
public import CliqueSubdivisions.ShortLink

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Short

variable {Ω I V α : Type} [DecidableEq I] [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {F : α → Finset I} {a : α} {i j : I}
variable {D A N K b T J c t k d h : ℕ} {lam τ ρ : ℝ}

open Arms (mass child rest mass_le)
variable [Fintype α] [DecidableEq α] {Y : Finset α} {E : Ω → Prop}
  {C : ℝ} {W X : ℕ}

omit [DecidableEq α] in
lemma finish (hb : Budget D A N K b T J lam τ ρ) (ha : Fintype.card α = A)
    (hr : Ready D T f root P H R U L F) (st : Stage D A N K b t c f R U F)
    (hc : c ≤ b) (hf : ∀ a, 2*b ≤ (F a).card) :
    mass H (fun ω => ¬ Connected T J f root (P ω)) ≤ H.card * (A*A*miss N b J) := by
  let X := clean f U
  have hx : X ⊆ U := filter_subset _ _
  have he (i) (hi : i ∈ X) :
      Arms.through f i ∈ X ∧ Arms.through f (Arms.through f i) = i ∧ Arms.through f i ≠ i := by
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have hv := Arms.through_same (f := f) i
    refine ⟨mem_filter.mpr ⟨hr.full _ hi (Arms.mem_fibre.mpr hv),?_⟩,
      (Arms.through_seam f).back _,fun h => (Arms.through_eq _).mp h hc⟩
    rw [hv,hc]
  have hl : (R.card-X.card)*J ≤ N := by
    have hp := (st.free hc ha).1
    have hq := st.upper
    rw [big,card_sdiff_of_subset hx] at hq
    exact (Nat.mul_le_mul_right J (show R.card-X.card ≤ K + loss D A b by omega)).trans hb.links
  let E (p : α × α) (ω : Ω) := p.1 ≠ p.2 ∧ ¬ ∃ i ∈ F p.1, ∃ j ∈ F p.2,
    Link (P ω) (Arms.through f) X i j (J+1)
  have hmiss (p : α × α) :
      mass H (E p) ≤ H.card * miss N b J := by
    by_cases h : p.1 = p.2
    · rw [Arms.mass_zero (fun ω _ (h' : E p ω) => h'.1 h)]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact (Arms.mass_mono fun _ _ hm => hm.2).trans
      (link_bound hr.law (hx.trans hr.sub) he (hr.live _) (hr.live _) (hr.distinct _ _ h)
        (Disjoint.mono_right hx (hr.apart _)) (Disjoint.mono_right hx (hr.apart _))
        hb.positive hb.bridge (hf _) (by have := hf p.2; omega)
        (by have := st.remaining; omega) hl)
  refine (Arms.mass_mono ?_).trans ((Arms.mass_union H E).trans
    ((sum_le_sum fun p _ => hmiss p).trans_eq ?_))
  · intro ω hω hn
    by_contra h
    apply hn
    refine ⟨U,L,hr.full,hr.blank,hr.fresh,hr.clear,?_⟩
    intro a b hab
    have ha : ¬ E (a,b) ω := fun he => h ⟨_,he⟩
    obtain ⟨i,hi,j,hj,hij⟩ := not_not.mp fun hh => ha ⟨hab,hh⟩
    exact ⟨i,j,disjoint_left.mp (hr.apart _) hi,disjoint_left.mp (hr.apart _) hj,
      hr.reached ω hω _ _ hi,hr.reached ω hω _ _ hj,hij⟩
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ha,Nat.cast_mul]
  ring

def armPrice (b T : ℕ) (lam τ ρ : ℝ) :=
  delay b T lam τ + (T*2:ℕ)*ρ + (T*(4*b):ℕ)*(2*ρ/b)

lemma schedule (hb : Budget D A N K b T J lam τ ρ) (ha : Fintype.card α = A)
    (Y : Finset α)
    (hr : Ready D T f root P H R U L F) (st : Stage D A N K b t c f R U F)
    (ht : t + Y.card * (T*(4*b)) ≤ trials A b T)
    (hp : ∀ x, Waiting b c root Y F x) :
    mass H (fun ω => ¬ Connected T J f root (P ω)) ≤
      H.card * (A*A*miss N b J + Y.card*armPrice b T lam τ ρ + c/(b:ℝ)) := by
  have hx := hb.positive
  have hm : 0 ≤ miss N b J := (Real.exp_pos _).le
  have he := delay_nonneg hb
  have hρ := hb.nonneg
  have hc : 0 ≤ armPrice b T lam τ ρ := by unfold armPrice; positivity
  induction Y using Finset.induction_on generalizing H R U L F t c with
  | empty =>
    by_cases h : b ≤ c
    · exact (mass_le _ _).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (le_add_of_nonneg_of_le (by positivity)
        ((one_le_div (by positivity)).mpr (Nat.cast_le.mpr h))))
    refine (finish hb ha hr st (by omega) ?_).trans
      (mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
        (le_add_of_nonneg_right (by positivity)) (by positivity)) (Nat.cast_nonneg _))
    intro x
    have hh := hp x
    simp only [Waiting,notMem_empty,ite_false] at hh
    omega
  | @insert a Y haY ih =>
    rw [card_insert_of_notMem haY] at ht ⊢
    rw [Nat.succ_mul] at ht
    let u := t + T*(4*b)
    let C := A*A*miss N b J + Y.card*armPrice b T lam τ ρ
    have hC : 0 ≤ C := by unfold C; positivity
    have hcont : Continue D A N K b T u C (fun ω => ¬ Connected T J f root (P ω))
        f root P Y := by
      intro H R U L F t' c hr' st' ht' hp'
      exact ih hr' st' (by unfold u at ht'; omega) hp'
    have hstart : F a = {root a} := by simpa only [Waiting,mem_insert_self,ite_true] using hp a
    have hk : (F a).card = 1 := by rw [hstart,card_singleton]
    have hl : Layer f root P H L F a 0 0 := by
      refine ⟨F a,Subset.rfl,rfl,?_,?_⟩ <;> intro ω _ i hi <;>
        rw [hstart,mem_singleton] at hi <;> subst i
      · exact .start
      exact .wait .start
    have hs (x : α) (h : x ≠ a) : Waiting b c root Y F x := by
      simpa only [Waiting,mem_insert,h,false_or] using hp x
    refine (run hb ha hC haY hr st hl (by omega) (by omega) hs
      (hk.symm ▸ fuel_initial T (4*b)) (hk.symm ▸ fuel_initial T 2)
      (le_refl u) (by unfold u; omega) hcont _ le_rfl).trans_eq ?_
    rw [hk,potential_initial,Nat.cast_succ]
    unfold reserve C armPrice
    ring

end Short
end CliqueSubdivisions
