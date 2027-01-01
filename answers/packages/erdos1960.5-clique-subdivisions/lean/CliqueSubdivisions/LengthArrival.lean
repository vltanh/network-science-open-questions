module

public import CliqueSubdivisions.LengthEstimate

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
noncomputable section

namespace CliqueSubdivisions
namespace GrowingPivot.Length


open Bare GrowingPivot.Bracket Pivot

variable {n D R b : ℕ} {α β δ ε : ℝ} {m : Fin (n.choose 2)} {S : EdgeSet n}

def BoundsAt (D : ℕ) (α δ : ℝ) (π : Ordering n) :=
  ∀ m ∈ steps n D (start D α n) (finish D α n),
    let z := stepZ n (m.val+1)
    let S := reveal π (m.val+1)
    Regular z (δ/100) S ∧ ¬ hubs (D+1) 1 S ∧ supply (host S) D ≤ roots n z δ ∧
      targets α n ≤ roots n z δ ∧ targets α n ≤ supply (host S) (D-1)

def Linked (D : ℕ) (α δ : ℝ) (π : Ordering n) :=
  ∀ b : ℕ, 0 < b → b ≤ targets α n → ∃ m ∈ steps n D (start D α n) (finish D α n),
    let z := stepZ n (m.val+1)
    let S := reveal π (m.val+1)
    arrives (hubs D b) π (m.val+1) ∧ supply (host S) D ≤ roots n z δ ∧
      targets α n ≤ roots n z δ ∧ targets α n ≤ supply (host S) (D-1) ∧ Service z δ S

lemma union (D : ℕ) (α δ : ℝ) (n : ℕ) :
    prob uniformOrder (AllSteps (n := n) D α) ≤
      prob uniformOrder (Linked (n := n) D α δ) +
        ∑ i ∈ sites D α n, prob uniformOrder (fail D i.1 δ i.2) +
        (1-prob uniformOrder (BoundsAt (n := n) D α δ)) := by
  rw [← prob_not (uniform_sum _)]
  let E (π : Ordering n) := AllSteps D α π ∧ BoundsAt D α δ π
  refine (prob_add uniform_nonneg (B := E) ?_).trans (add_le_add ?_ le_rfl)
  · intro π h₀ he h
    exact he ⟨h₀,h⟩
  refine prob_union (A := E) (B := Linked D α δ) uniform_nonneg (sites D α n)
    (fun i => fail D i.1 δ i.2) ?_
  rintro π ⟨hc,hr⟩ he
  by_contra h
  apply he
  intro b hb ht
  obtain ⟨m,hm,hf⟩ := hc b hb ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr m hm
  refine ⟨m,hm,hf,h₃,h₄,h₅,?_⟩
  by_contra hn
  refine h ⟨(b,m),mem_product.mpr ⟨mem_Icc.mpr ⟨hb,ht⟩,hm⟩,arrives_step hf,?_⟩
  simp only [← reveal_step]
  exact ⟨h₁,h₂,hn⟩

lemma linked (h : Bounds D α) (h₀ : 0 < δ) (hδ : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    Tendsto (fun n => prob uniformOrder (Linked (n := n) D α δ)) atTop (𝓝 1) := by
  have hr : Tendsto (fun n => prob uniformOrder (BoundsAt (n := n) D α δ))
      atTop (𝓝 1) := regular_window h h₀ hδ hα
  have he := (pow_infty h.pos).const_div_atTop (fee D)
  have hl := ((capture h).sub he).sub (hr.const_sub 1)
  rw [sub_zero,sub_self,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [fees h h₀ hδ hα] with n hn
    linarith only [union D α δ n,hn]
  exact Eventually.of_forall fun _ => prob_one uniform_nonneg (uniform_sum _) _

lemma sufficient (H : SimpleGraph (Fin R)) (h : R ≤ supply (host S) (D-1))
    (hd : ∀ i, deg H i ≤ D) (hh : hubs D (demand H D) S) :
    ∀ d, demand H d ≤ supply (host S) d := by
  intro d
  rcases lt_trichotomy d D with hlt|rfl|hgt
  · have he : demand H d ≤ R := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact he.trans (h.trans (supply_antitone _ (by omega)))
  · exact hh
  have he : demand H d = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      (not_le.mpr hgt) ((mem_filter.mp hi).2.trans (hd i))
  rw [he]
  exact Nat.zero_le _

/-- Bounded paths can be chosen at the shared first step. The lower bound applies
to all models and orientations of a top-degree edge. See `ext:grow`. -/
theorem first_lengths (D : ℕ) (hD : 4 ≤ D) (α δ : ℝ) (hp : 0 < α)
    (hd : 0 < δ) (hd' : δ ≤ 1/16) (h₁ : α * (2*((D:ℝ)+1)) ≤ 1)
    (h₂ : α*32*(D:ℝ) ≤ (D-3)*δ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ R : ℕ, R ≤ ⌊(n:ℝ)^α⌋₊ → ∀ H : SimpleGraph (Fin R), (∀ i, 2 ≤ deg H i) →
      (∀ i, deg H i ≤ D) → 0 < demand H D →
      ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m ∧
        let z := stepZ n m
        let G := host (reveal π m)
        0 < z ∧ (∃ L : ℕ, (L:ℝ) ≤ (1+12*δ)*reach n z ∧ Contains H G L) ∧
        ∀ L, ∀ P : Model H G L, ∀ i j, ∀ e : H.Adj i j, deg H i = D → deg H j = D →
          (1-8*δ)*reach n z < (P.path i j e).len)) atTop (𝓝 1) := by
  have hD' : (4:ℝ) ≤ D := by exact_mod_cast hD
  have h : Bounds D α := by
    refine ⟨hD,hp,le_min ((le_div_iff₀ (by positivity)).mpr h₁)
      ((le_div_iff₀ (by positivity)).mpr ?_)⟩
    linarith only [h₂,mul_le_mul_of_nonneg_left hd' (show (0:ℝ) ≤ D-3 by linarith)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (linked h hd hd' h₂)
    tendsto_const_nhds ?_ (Eventually.of_forall fun _ => prob_one uniform_nonneg
      (uniform_sum _) _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply prob_mono uniform_nonneg
  intro π hl R hR H hH ht hh
  have hb : demand H D ≤ R := (card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨m,hm,hf,h₀,hb',ha,⟨L,hL,⟨Q⟩⟩,hs⟩ := hl _ hh (hb.trans hR)
  have hg := sufficient H (hR.trans ha) ht hf.1
  have hr := any_order H (hR.trans hb') Q hg
  have he : arrives (occurs H) π (m.val+1) := by
    refine ⟨⟨L,hr⟩,?_⟩
    rintro t hl ⟨M,hp⟩
    exact hf.2 _ hl (necessary H _ M hH hp D)
  refine ⟨m.val+1,hf,he,(saddle_pos hn _ _).trans (stepZ_range hn hm).1,⟨L,hL,hr⟩,?_⟩
  intro M P i j e hi hj
  exact lt_of_lt_of_le (Nat.lt_floor_add_one _)
    (by exact_mod_cast separated hs (by omega : 3 ≤ D) h₀ hH P e hi.ge hj.ge)

end GrowingPivot.Length
end CliqueSubdivisions
