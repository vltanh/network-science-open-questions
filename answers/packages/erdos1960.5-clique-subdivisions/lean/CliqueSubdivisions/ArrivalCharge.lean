module

public import CliqueSubdivisions.ArrivalContact

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace Arrival

variable {m n : ℕ} {D : Fin (m+1) → ℕ} {t : Fin (m+1) → ℝ}
  {Ω : Type} [Fintype Ω] {w : ℕ → Ω → ℝ} {cut : Fin (m+1) → Ω → Prop}
  {j i : Fin (m+1)}

def constantStar (n : ℕ) (w : Ω → ℝ) (cut : Fin (m+1) → Ω → Prop) : Finset (Fin n) → ℝ :=
  incidentWeight (prob w (cut 0)) (prob w (cut (Fin.last m)))

def charge (D : Fin (m+1) → ℕ) (j : Fin (m+1)) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (w : ℕ → Ω → ℝ)
    (cut : Fin (m+1) → Ω → Prop) (n : ℕ) (i : Fin (m+1)) :=
  ∑ x : Tags Ω n, if prior D j b E i (counts D (seen cut x)) then
    tagWeight (w (n+1)) x *
      prob (constantStar n (w (n+1)) cut) (track D (seen cut x) j i) else 0

lemma track_disjoint_bound (h : Schedule D t) (hj : Last D j) (b : ℕ)
    (E : (Fin (m+1) → ℕ) → Prop) (S : Fin (m+1) → EdgeSet n)
    (p : Finset (Fin n) → ℝ) (hp : ∀ A, 0 ≤ p A) :
    (∑ i ∈ group D j, if prior D j b E i (counts D S) then prob p (track D S j i) else 0) ≤
    prob p (fun A => marked n D j b E (fun k => attachVertex (S k) A)) := by
  unfold prob
  have eq (i) :
      (if prior D j b E i (counts D S) then (∑ A, if track D S j i A then p A else 0)
        else 0) =
      ∑ A, if prior D j b E i (counts D S) ∧ track D S j i A then p A else 0 := by
    by_cases e : prior D j b E i (counts D S) <;> simp [e]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun A _ => ?_
  by_cases ex : ∃ i ∈ group D j, prior D j b E i (counts D S) ∧ track D S j i A
  · obtain ⟨i,hi,he,ha⟩ := ex
    rw [sum_eq_single_of_mem i hi]
    · simp [he,ha,mark_of_track h hj hi ha he]
    · intro k _ hk
      have hh : ¬track D S j k A := fun e => hk (track_unique e ha)
      simp [hh]
  rw [sum_eq_zero]
  · exact ite_nonneg (hp _) le_rfl
  exact fun i hi => ite_eq_right (fun h => ex ⟨i,hi,h⟩)

namespace Experiment

variable (h : Experiment D t w cut)
include h

lemma star_nonneg (k : ℕ) (A : Finset (Fin n)) : 0 ≤ constantStar n (w k) cut A := by
  unfold constantStar incidentWeight
  exact mul_nonneg (pow_nonneg (prob_nonneg (h.nn k) _) _)
    (pow_nonneg (sub_nonneg.mpr (prob_one (h.nn k) (h.mass k) _)) _)

lemma mark_bound (hj : Last D j) (b : ℕ) (E : (Fin (m+1) → ℕ) → Prop) (n : ℕ) :
    ∑ i ∈ group D j, (n+1:ℝ) * charge D j b E w cut n i ≤
      (b+1:ℝ) * prob (tagWeight (w (n+1))) (fun x : Tags Ω (n+1) =>
        counts D (seen cut x) j = b+1 ∧ E (truncate D (D j) (counts D (seen cut x)))) := by
  have hm := tag_mark (w (n+1)) cut n D j (b+1) (fun z => E (truncate D (D j) z))
  rw [Nat.cast_add,Nat.cast_one] at hm
  rw [← mul_sum,hm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (tag_static _ cut (h.mass _) (h.nn _) h.nested (marked n D j b E))
  unfold charge
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have hb := mul_le_mul_of_nonneg_left (track_disjoint_bound h.toSchedule hj b E
    (seen cut x) _ (h.star_nonneg (n+1))) (h.nonneg (n+1) x)
  simp only [mul_sum,mul_ite,mul_zero] at hb
  exact hb

lemma track_estimate (hj : Last D j) (hi : i ∈ group D j) (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Tags Ω n,
      Regular D t j ε (seen cut x) →
      increments D t i - δ ≤ (n+1:ℝ) *
        prob (constantStar n (w (n+1)) cut) (track D (seen cut x) j i) := by
  let p (k : Fin (m+1)) (n : ℕ) := prob (w (n+1)) (cut k)
  have hp (k) : Tendsto (fun n : ℕ => (n:ℝ)*p k n) atTop (𝓝 1) :=
    Window.np (h.valid k) (Window.shift (h.valid k) (h.window k))
  have hle : ∀ᶠ n in atTop, p 0 n ≤ p (Fin.last m) n :=
    Eventually.of_forall fun _ => prob_mono (h.nn _) (h.nested _ _ (Fin.zero_le _))
  obtain ⟨ε,he,hr⟩ := insertion_lower (D j) (h.valid j) i (level D t j) _ _
    (hp 0) (hp (Fin.last m)) hle δ hd
  refine ⟨ε,he,?_⟩
  filter_upwards [hr] with n hn
  intro x hx
  obtain ⟨hu,hb,hc⟩ := regular_bounds hx
  have hs : ∀ l a b, clash (seen cut x) j l a b → clash (seen cut x) j l b a :=
    fun _ _ _ he => Cyclic.mem_cluster.mpr (Cyclic.mem_cluster.mp he).symm
  have ha : Monotone (active (seen cut x) j) :=
    fun _ _ hl => Cyclic.cyc_mono (h.monotone x (min_le_min_right j hl))
  have h₁ := hn _ _ _ ha hs hu hb hc
  rw [h.toSchedule.rate hj, ite_eq_left (mem_filter.mp hi).2] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (prob_nonneg (h.star_nonneg _) _))

end Experiment

end Arrival
end CliqueSubdivisions
