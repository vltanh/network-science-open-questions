module

public import LateClique.SparseWindow

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {n L t b d i j W : ℕ} {ω : Drawing n L} {p : Slot L} {v : Fin n}

variable {χ ψ : Pattern L}
variable {r J : ℕ} {z ρ α : ℝ} {x : Fin n} {c : Bool}

variable {η : ℝ}

lemma enough_active (hd : 2 ≤ d) (hρ : 1 ≤ ρ) (hη : 8*(d:ℝ) ≤ η*ρ)
    (hL : 2*L ≤ d*n) (hJ : J ≤ 2*L) (hgap : η*n ≤ 8*((2*L-J:ℕ):ℝ)) (b : ℕ) :
    plenty n L d b J ρ := by
  intro ω t ht
  let A := #(available d ω (start b t))
  have h₁ : 2*L-J ≤ d*A := by
    have h₂ := start_le b t
    have h₃ : d*n ≤ start b t+d*A := available_bound d ω (by omega)
    omega
  have h₂ : η*n ≤ 8*((d:ℝ)*A) :=
    hgap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) (by norm_num))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 8*d)
  change 8*(d:ℝ)*n ≤ 8*d*(ρ*A)
  linarith only [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ ρ),
    mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ (n:ℝ))]

lemma mixing_window (hd : 2 ≤ d) (hρ : 1 ≤ ρ) (hη : 0 < η) (hu : η ≤ 1)
    (hh : 8*(d:ℝ) ≤ η*ρ) (ha : 0 < α) (hm : α ≤ η/4)
    (hc : 4*α*ρ ≤ exp (-2*ρ*d))
    (hn : 2*ρ ≤ n) (h₁ : 8 ≤ η*n) (h₂ : 2 ≤ α*n)
    (hL : 2*L ≤ d*n) (hl : n ≤ 2*L) (b : ℕ) :
    ∃ r J, MixingWindow n L d b r J ρ α η := by
  let r := ⌊α*n⌋₊
  let q := ⌊η*n/4⌋₊
  have hr : (r:ℝ) ≤ α*n := Nat.floor_le (by positivity)
  have hq : (q:ℝ) ≤ η*n/4 := Nat.floor_le (by positivity)
  have hr' : α*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have hq' : η*n/4 < (q:ℝ)+1 := Nat.lt_floor_add_one _
  have hg : (r:ℝ)+q ≤ η*n/2 := by
    linarith only [hr,hq,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (n:ℝ))]
  have hrq : r+q ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith
  have he : 2*L-(2*L-q) = q := by omega
  refine ⟨r,2*L-q,hd,hρ,hn,ha,hη,by omega,by omega,hL,?_,?_,by linarith,?_⟩
  · refine enough_active hd hρ hh hL (by omega) ?_ _
    rw [he]
    linarith
  · linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (n:ℝ)),
      mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ ρ)]
  rw [he]
  exact hg

lemma mixing_parameters (hd : 2 ≤ d) (hη : 0 < η) (hu : η ≤ 1) :
    ∃ ρ α : ℝ, 1 ≤ ρ ∧ 8*(d:ℝ) ≤ η*ρ ∧ 0 < α ∧ α ≤ η/4 ∧
      4*α*ρ ≤ exp (-2*ρ*d) := by
  let x : ℝ := 8*d/η
  have hx : 0 < x := by unfold x; positivity
  have hh : 1 ≤ x := by
    unfold x
    rw [le_div_iff₀ hη]
    linarith [show (2:ℝ) ≤ d by exact_mod_cast hd]
  refine ⟨x,min (η/4) (exp (-2*x*d)/(4*x)),hh,?_,by positivity,min_le_left _ _,?_⟩
  · unfold x
    rw [mul_div_cancel₀ _ hη.ne']
  have h₁ := min_le_right (η/4) (exp (-2*x*d)/(4*x))
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 4*x)] at h₁
  nlinarith

end LateClique
