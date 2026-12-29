module

public import LastCycles.Bulk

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

variable {p g : Graph V → ℝ}

/-- Conditional mean after the next link at a live state. -/
def mean (d : ℕ) (G : Graph V) (p : Graph V → ℝ) : ℝ :=
  (∑ e ∈ options d univ G, p (link G e.1 e.2)) / #(options d univ G)

def drift (d : ℕ) (G : Graph V) (p : Graph V → ℝ) : ℝ :=
  rate d G * ∑ e ∈ options d univ G, (p (link G e.1 e.2) - p G)

lemma mean_const (s : Stage d i G) (c : ℝ) : mean d G (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ s.card_pos.ne']

lemma mean_scale (d : ℕ) (G : Graph V) (c : ℝ) (p : Graph V → ℝ) :
    mean d G (fun J => c * p J) = c * mean d G p := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

lemma mean_plus (d : ℕ) (G : Graph V) (p g : Graph V → ℝ) :
    mean d G (fun J => p J + g J) = mean d G p + mean d G g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

lemma mean_sub (d : ℕ) (G : Graph V) (p g : Graph V → ℝ) :
    mean d G (fun J => p J - g J) = mean d G p - mean d G g := by
  rw [mean,mean,mean,sum_sub_distrib,sub_div]

lemma mean_sum {U : Type} (d : ℕ) (G : Graph V) (L : Finset U)
    (p : U → Graph V → ℝ) :
    mean d G (fun J => ∑ u ∈ L, p u J) = ∑ u ∈ L, mean d G (p u) := by
  simp only [mean]
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

lemma mean_le (h : ∀ v w, (v,w) ∈ options d univ G →
    p (link G v w) ≤ g (link G v w)) : mean d G p ≤ mean d G g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ hp => h _ _ hp) (by positivity)

lemma mean_eq (h : ∀ v w, (v,w) ∈ options d univ G →
    p (link G v w) = g (link G v w)) : mean d G p = mean d G g :=
  le_antisymm (mean_le (fun _ _ hp => (h _ _ hp).le))
    (mean_le (fun _ _ hp => (h _ _ hp).ge))

lemma mean_abs (d : ℕ) (G : Graph V) (p : Graph V → ℝ) :
    |mean d G p| ≤ mean d G (fun J => |p J|) := by
  rw [mean,mean,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

lemma mean_drift (s : Stage d i G) (p : Graph V → ℝ) :
    mean d G p = p G + stepSize d G * drift d G p := by
  have hp := s.card_pos
  have ht := bulk_step_pos s
  rw [mean,drift,rate,sum_sub_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

lemma drift_scale (d : ℕ) (G : Graph V) (c : ℝ) (p : Graph V → ℝ) :
    drift d G (fun J => c * p J) = c * drift d G p := by
  unfold drift
  simp only [← mul_sub,← mul_sum]
  ring

lemma drift_sub_const (d : ℕ) (G : Graph V) (p : Graph V → ℝ) (c : ℝ) :
    drift d G (fun J => p J - c) = drift d G p := by
  unfold drift
  simp

lemma drift_eq (d : ℕ) (G : Graph V) (p : Graph V → ℝ)
    {k : V × V → ℝ} (h : ∀ v w, (v,w) ∈ options d univ G →
      p (link G v w) - p G = k (v,w)) :
    drift d G p = rate d G * ∑ e ∈ options d univ G, k e := by
  rw [drift]
  exact congrArg _ (sum_congr rfl fun _ hp => h _ _ hp)

lemma mean_bounded (s : Stage d i G) {b : ℝ}
    (h : ∀ v w, (v,w) ∈ options d univ G → p (link G v w) ≤ b) :
    mean d G p ≤ b := (mean_le (g:=fun _ => b) h).trans_eq (mean_const s b)

end LastCycles
