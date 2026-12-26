module

public import FactorObstructions.FractionalCover
public import FactorObstructions.Interpolation

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

noncomputable def miss (G : Graph V E) (M : Finset E) :=
  (univ.filter fun v => (M ∩ G.star v).card = 0).card

noncomputable def deficit (G : Graph V E) (d : ℝ) :=
  ∑ v : V, (d - ((G.star v).card : ℝ))

def RegularOn (G : Graph V E) (M : Finset E) (k : ℕ) : Prop :=
  ∀ v, (M ∩ G.star v).card = k

def TwoFactor (G : Graph V E) (M : Finset E) := G.RegularOn M 2

lemma volume (gl : G.Loopless) (M : Finset E) :
    (∑ v, (M ∩ G.star v).card) = 2 * M.card := by
  have hc : G.cut univ = ∅ := by ext; simp [mem_cut,crosses]
  rw [degree_sum gl]
  simp [hc]

lemma Packing.size (p : G.Packing M) (gl : G.Loopless) :
    M.card + G.miss M = Fintype.card V := by
  have hs : (∑ v, (M ∩ G.star v).card) + 2 * G.miss M = ∑ _ : V, (2 : ℕ) := by
    unfold miss
    rw [← Nat.cast_id (univ.filter _).card,← sum_boole,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rcases p v with hv|hv <;> simp [hv]
  rw [volume gl] at hs
  simp only [sum_const, card_univ, smul_eq_mul] at hs
  omega

lemma Packing.factor (p : G.Packing M) (h : G.miss M < 1) : G.TwoFactor M := by
  intro v
  rcases p v with hv|hv
  · unfold miss at h
    have hp := card_pos.mpr (show (univ.filter fun v => (M ∩ G.star v).card = 0).Nonempty
      from ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
    omega
  exact hv

lemma deficit_eq (gl : G.Loopless) (d : ℝ) :
    G.deficit d = d * Fintype.card V - 2 * Fintype.card E := by
  have he := volume gl univ
  simp only [univ_inter,card_univ] at he
  have h : (∑ v, ((G.star v).card : ℝ)) = 2 * Fintype.card E := by exact_mod_cast he
  rw [deficit,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_comm,h]

variable {d : ℝ} {k h : ℕ}

/-- Packing loss on a piece of a regular graph after deletion of all bridges. -/
theorem loss (gl : G.Loopless) (hg : G.Bridgeless) (hd : G.DegreeCap d) (h₄ : 4 ≤ d) :
    ∃ M, G.Packing M ∧ d * G.miss M ≤ G.deficit d := by
  obtain ⟨M,hm,hs⟩ := baseline gl hg hd h₄ (fun _ => 1)
  refine ⟨M,hm,?_⟩
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  rw [deficit_eq gl]
  have he : (M.card : ℝ) + G.miss M = Fintype.card V := by exact_mod_cast hm.size gl
  rw [← he]
  linarith

/-- Stability from cut size and the independent set deficiency. -/
theorem loss_large_cuts (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap k) :
    ∃ M, G.Packing M ∧ (d + h - 2) * G.miss M ≤ G.deficit d + ((h : ℝ) - 2) * k := by
  have h₃ : (3 : ℝ) ≤ h := by exact_mod_cast hl
  have p : Params d 2 (2 * ((h : ℝ) - 2)) h :=
    ⟨by linarith,by norm_num,by linarith,le_rfl,by linarith⟩
  obtain ⟨M,hm,hs⟩ := interpolation gl (hc.bridgeless hl) hd p (fun _ => 1)
  obtain ⟨y,hy,ht⟩ := hk.relax hc
  refine ⟨M,hm,?_⟩
  have hb := hs y hy
  simp only [weight,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at hb
  have he : (M.card : ℝ) + G.miss M = Fintype.card V := by exact_mod_cast hm.size gl
  have hn := mul_le_mul_of_nonneg_left ht p.lower
  rw [deficit_eq gl]
  rw [← he] at hn ⊢
  linarith

theorem factor_threshold (gl : G.Loopless) (hc : G.LargeCuts h) (hd : G.DegreeCap d)
    (hl : 3 ≤ h) (hu : (h : ℝ) + 2 ≤ d) (hk : G.DeficiencyCap 0)
    (hs : G.deficit d < d + h - 2) : ∃ M, G.TwoFactor M := by
  obtain ⟨M,hm,he⟩ := loss_large_cuts gl hc hd hl hu hk
  refine ⟨M,hm.factor ?_⟩
  have h₃ : (3 : ℝ) ≤ h := by exact_mod_cast hl
  have h₀ : 0 < d + h - 2 := by linarith
  have ht : (G.miss M : ℝ) < 1 := by
    apply lt_of_mul_lt_mul_left _ h₀.le
    simp only [Nat.cast_zero,mul_zero,add_zero] at he
    linarith
  exact_mod_cast ht

end FactorObstructions.Graph
