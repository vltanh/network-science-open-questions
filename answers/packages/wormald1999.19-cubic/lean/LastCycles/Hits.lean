module

public import LastCycles.Average

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {A V : Type} [Fintype A] [Fintype V]
  {d n k M i t : ℕ} {x h S : ℝ}
  {E H : Finset (A × A)} {q : A → ℕ} {f : A ↪ V} {G J : Graph V}
  {a b : A} {u v : V} {e : A × A} {R : Profile A}
variable {m η c C : ℝ}

variable {T : Finset V} {j : ℕ}

def member (T : Finset V) (v : V) : ℝ := if v ∈ T then 1 else 0

def dual (d : ℕ) (G : Graph V) (T : Finset V) :=
  rate d G * ∑ p ∈ options d univ G, (member T p.1 + member T p.2)

def strike (d : ℕ) (G : Graph V) (T : Finset V) :=
  rate d G * ∑ p ∈ options d univ G, if p.1 ∈ T ∨ p.2 ∈ T then (1:ℝ) else 0

lemma dual_identity (s : Stage d i G) (hT : T ⊆ active d univ G) :
    dual d G T = ∑ v ∈ T, 2 * rate d G * #(partners d univ G v) := by
  rw [dual,endpoint_weight s]
  have he : ∑ v ∈ active d univ G, (#(partners d univ G v):ℝ) * member T v =
      ∑ v ∈ T, (#(partners d univ G v):ℝ) := by
    rw [← sum_subset hT (f:=fun v => (#(partners d univ G v):ℝ) * member T v)
      (fun v _ hv => by simp [member,hv])]
    exact sum_congr rfl fun v hv => by simp [member,hv]
  rw [he,← mul_sum]
  ring

lemma dual_error (s : Bulk d i m G) (hT : T ⊆ active d univ G) :
    0 ≤ (#T:ℝ)-dual d G T ∧ (#T:ℝ)-dual d G T ≤
      (4 + m*d) * stepSize d G * #T := by
  rw [dual_identity s.toStage hT]
  let R := 2 * rate d G
  have hR : 0 ≤ R := mul_nonneg (by norm_num) s.posRate.le
  have h₁ (v : V) (_ : v ∈ T) : R * #(partners d univ G v) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (show (#(partners d univ G v):ℝ) ≤ avail d G by
      unfold avail; exact_mod_cast (card_filter_le _ _)) hR).trans (rate_le s.toStage)
  have h₂ (v : V) (hv : v ∈ T) :
      1 - (4+m*d) * stepSize d G ≤ R * #(partners d univ G v) := by
    have hx : avail d G ≤ #(partners d univ G v) + (d:ℝ) := by
      unfold avail; exact_mod_cast card_partners (hT hv)
    unfold R at *
    linarith [rate_ge s.toStage,mul_le_mul_of_nonneg_left hx hR,
      mul_le_mul_of_nonneg_right s.rare_step (Nat.cast_nonneg d)]
  have hh := sum_le_sum h₁
  have he := sum_le_sum h₂
  simp only [sum_const,nsmul_eq_mul,mul_one,R] at hh he
  constructor <;> linarith

lemma strike_error (s : Bulk d i m G) (hT : T ⊆ active d univ G) :
    0 ≤ (#T:ℝ)-strike d G T ∧ (#T:ℝ)-strike d G T ≤
      ((4 + m*d) * #T + m*(#T:ℝ)^2) * stepSize d G := by
  have hh := dual_error s hT
  have hp := s.posRate
  have he : dual d G T - strike d G T =
      rate d G * ∑ p ∈ options d univ G, member (T ×ˢ T) p := by
    rw [dual,strike,← mul_sub,← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    rintro ⟨u,v⟩ _
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [member,hu,hv]
  have hg : (∑ p ∈ options d univ G, member (T ×ˢ T) p) ≤ (#T:ℝ)^2 := by
    refine le_trans (sum_le_sum (g:=fun p => if p ∈ T ×ˢ T then (1:ℝ) else 0) ?_) ?_
    · intro p _; by_cases h : p ∈ T ×ˢ T <;> simp [member,h]
    rw [← sum_filter (· ∈ T ×ˢ T) (fun _ => (1:ℝ)),sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card (show (options d univ G).filter (· ∈ T ×ˢ T) ⊆ T ×ˢ T from
      fun _ hh => (mem_filter.mp hh).2)).trans_eq (by rw [card_product,sq])
  have hz : 0 ≤ ∑ p ∈ options d univ G, member (T ×ˢ T) p :=
    sum_nonneg fun _ _ => by unfold member; split <;> norm_num
  constructor
  · linarith [mul_nonneg hp.le hz]
  linarith [mul_le_mul_of_nonneg_left hg hp.le,
    mul_le_mul_of_nonneg_right (show rate d G ≤ m*stepSize d G by linarith [s.rare_step])
      (sq_nonneg (#T:ℝ))]

end LastCycles
