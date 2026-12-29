module

public import LateClique.DisconnectionDefs
public import LateClique.Population

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {V U : Type} [Fintype V] [Fintype U] {d k n m j i : ℕ}
    {S T : Finset V} {G : Graph V} {f g : Graph V → ℝ}

def stopped (d : ℕ) (G : Graph V) :=
  Valid d univ G ∧ ¬(options d univ G).Nonempty

def finalMean (d : ℕ) (f : Graph V → ℝ) :=
  run d f (d * Fintype.card V / 2) emptyGraph

lemma run_terminal_mono (h : ∀ G, stopped d G → f G ≤ g G)
    (hg : Valid d univ G) (hr : deficit d univ G < 2*(m+1)) :
    run d f m G ≤ run d g m G := by
  induction m generalizing G with
  | zero =>
    exact h G ⟨hg,by
      rintro ⟨⟨x,y⟩,he⟩
      have := deficit_link hg.simple he
      omega⟩
  | succ m ih =>
    by_cases ho : (options d univ G).Nonempty
    · rw [run,run,ite_eq_left ho,ite_eq_left ho]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply sum_le_sum
      rintro ⟨x,y⟩ he
      apply ih (hg.link he)
      have := deficit_link hg.simple he
      omega
    rw [no_steps ho,no_steps ho]
    exact h G ⟨hg,ho⟩

lemma final_mono (h : ∀ G, stopped d G → f G ≤ g G) : finalMean d f ≤ finalMean d g := by
  apply run_terminal_mono h (empty_valid _ _)
  rw [deficit_empty,card_univ]
  omega

lemma process_equal {E F : Graph V → Prop} (h : ∀ G, stopped d G → (E G ↔ F G)) :
    process d E = process d F := by
  have hh (G) (hg : stopped d G) : indicator E G = indicator F G := by
    simp [indicator,h G hg]
  exact le_antisymm (final_mono fun G hg => (hh G hg).le)
    (final_mono fun G hg => (hh G hg).ge)

lemma final_plus (d : ℕ) (f g : Graph V → ℝ) :
    finalMean d (fun J => f J + g J) = finalMean d f + finalMean d g :=
  run_plus _ _ _ _ _

lemma final_scale (d : ℕ) (c : ℝ) (f : Graph V → ℝ) :
    finalMean d (fun J => c * f J) = c * finalMean d f := run_scale _ _ _ _ _

lemma final_sum {I : Type} (d : ℕ) (f : I → Graph V → ℝ) (S : Finset I) :
    finalMean d (fun J => ∑ i ∈ S, f i J) = ∑ i ∈ S, finalMean d (f i) :=
  run_sum _ _ _ _ _

lemma final_nonneg (d : ℕ) (f : Graph V → ℝ) (h : ∀ G, 0 ≤ f G) :
    0 ≤ finalMean d f := by
  simpa [finalMean,run_const] using
    (final_mono (d:=d) (f:=fun _ : Graph V => 0) (g:=f) fun G _ => h G)

end LateClique
