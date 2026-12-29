module

public import LateClique.HistoryDefs
public import LateClique.ExactStage
public import LateClique.Stopped

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type} [Fintype V] {t j d : ℕ} {G : Graph V}
  {f g : Graph V → EdgeHistory V → ℝ}

lemma history_mono (d t : ℕ) (G : Graph V) (h : ∀ H w, f H w ≤ g H w) :
    history d t G f ≤ history d t G g := by
  induction t generalizing G f g with
  | zero => exact h G []
  | succ t ih =>
    rw [history,history]
    split
    · exact div_le_div_of_nonneg_right (sum_le_sum fun p _ =>
        ih _ (fun H w => h H _)) (by positivity)
    exact ih _ h

lemma history_graph (d t : ℕ) (G : Graph V) (a : Graph V → ℝ) :
    history d t G (fun H _ => a H) = run d a t G := by
  induction t generalizing G with
  | zero => rfl
  | succ t ih =>
    rw [history,run]
    split <;> simp only [ih]

lemma history_const (d t : ℕ) (G : Graph V) (a : ℝ) :
    history d t G (fun _ _ => a) = a := by rw [history_graph,run_const]

lemma history_nonneg (d t : ℕ) (G : Graph V) (h : ∀ H w, 0 ≤ f H w) :
    0 ≤ history d t G f := by
  simpa only [history_const] using history_mono d t G h

lemma history_bounds (d t : ℕ) (G : Graph V) (h : ∀ H w, 0 ≤ f H w ∧ f H w ≤ 1) :
    0 ≤ history d t G f ∧ history d t G f ≤ 1 := by
  refine ⟨history_nonneg d t G (fun H w => (h H w).1),?_⟩
  simpa only [history_const] using history_mono d t G (fun H w => (h H w).2)

lemma history_sum {I : Type} (d t : ℕ) (G : Graph V) (s : Finset I)
    (f : I → Graph V → EdgeHistory V → ℝ) :
    history d t G (fun H w => ∑ i ∈ s, f i H w) = ∑ i ∈ s, history d t G (f i) := by
  induction t generalizing G f with
  | zero => rfl
  | succ t ih =>
    simp only [history]
    split
    · have hp (p : V × V) := ih (link G p.1 p.2)
        (fun i H w => f i H ({p.1,p.2} :: w))
      simp only [hp,div_eq_mul_inv,← sum_mul]
      rw [sum_comm]
    exact ih G f

lemma history_scale (d t : ℕ) (G : Graph V) (c : ℝ) (f : Graph V → EdgeHistory V → ℝ) :
    history d t G (fun H w => c * f H w) = c * history d t G f := by
  induction t generalizing G f with
  | zero => rfl
  | succ t ih =>
    rw [history,history]
    split
    · simp only [ih,← mul_sum,mul_div_assoc]
    exact ih _ _

lemma history_plus (d t : ℕ) (G : Graph V) (f g : Graph V → EdgeHistory V → ℝ) :
    history d t G (fun H w => f H w + g H w) = history d t G f + history d t G g := by
  induction t generalizing G f g with
  | zero => rfl
  | succ t ih =>
    rw [history,history,history]
    split
    · simp only [ih,sum_add_distrib,add_div]
    exact ih _ _ _

lemma history_sub (d t : ℕ) (G : Graph V) (f g : Graph V → EdgeHistory V → ℝ) :
    history d t G (fun H w => f H w - g H w) = history d t G f - history d t G g := by
  have h := history_plus d t G f (fun H w => (-1) * g H w)
  rw [history_scale] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

lemma history_div (d t : ℕ) (G : Graph V) (c : ℝ) (f : Graph V → EdgeHistory V → ℝ) :
    history d t G (fun H w => f H w / c) = history d t G f / c := by
  simp only [div_eq_inv_mul,history_scale]

lemma history_ready (s : ExactStage d j G) (h : ready d G)
    (hf : ∀ H (w : EdgeHistory V), w.length = j → f H w = g H w) :
    history d j G f = history d j G g := by
  induction j generalizing G f g with
  | zero => exact hf G [] rfl
  | succ j ih =>
    rw [history,history,ite_eq_left (ready_options s h),ite_eq_left (ready_options s h)]
    congr 1
    apply sum_congr rfl
    intro p hp
    apply ih (s.next hp) (ready_link h hp)
    intro H w hw
    exact hf H _ (by simp [hw])

lemma history_stopped (hn : ¬(options d univ G).Nonempty) (t : ℕ)
    (f : Graph V → EdgeHistory V → ℝ) : history d t G f = f G [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [history,ite_eq_right hn,ih]

lemma history_terminal_mono (h : ∀ H, stopped d H → ∀ w, f H w ≤ g H w)
    (hg : Valid d univ G) (hr : deficit d univ G < 2*(t+1)) :
    history d t G f ≤ history d t G g := by
  induction t generalizing G f g with
  | zero =>
    exact h G ⟨hg,by
      rintro ⟨⟨x,y⟩,he⟩
      have := deficit_link hg.simple he
      omega⟩ []
  | succ t ih =>
    rw [history,history]
    split
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      rintro ⟨x,y⟩ hp
      apply ih (fun H hH w => h H hH _) (hg.link hp)
      have := deficit_link hg.simple hp
      omega
    rename_i hn
    rw [history_stopped hn,history_stopped hn]
    exact h G ⟨hg,hn⟩ []

lemma history_final_mono (h : ∀ H, stopped d H → ∀ w, f H w ≤ g H w) :
    historyMean d f ≤ historyMean d g := by
  apply history_terminal_mono h (empty_valid _ _)
  rw [deficit_empty,card_univ]
  omega

end LateClique
