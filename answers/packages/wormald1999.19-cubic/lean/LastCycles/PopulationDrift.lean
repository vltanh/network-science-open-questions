module

public import LastCycles.Hits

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
variable {j : ℕ}

def band (j : ℕ) (G : Graph V) : Finset V := active j univ G \ active (j-1) univ G

def freq (j : ℕ) (G : Graph V) := (sizeR V)⁻¹ * avail j G

lemma band_iff (j : ℕ) (G : Graph V) (u : V) :
    u ∈ band j G ↔ deg G u + 1 = j := by
  simp [band]; omega

lemma band_sub (hj : j ≤ d) (G : Graph V) : band j G ⊆ active d univ G :=
  fun _ h => mem_active.mpr ⟨mem_univ _, ((mem_active.mp (mem_sdiff.mp h).1).2.trans_le hj)⟩

lemma band_eq (j : ℕ) (G : Graph V) :
    (#(band j G):ℝ) = avail j G - avail (j-1) G := by
  have hh : active (j-1) univ G ⊆ active j univ G :=
    fun v hv => mem_active.mpr ⟨mem_univ _,by have := (mem_active.mp hv).2; omega⟩
  rw [eq_sub_iff_add_eq,avail,avail,band]
  exact_mod_cast card_sdiff_add_card_eq_card hh

lemma avail_sum (j : ℕ) (G : Graph V) :
    avail j G = ∑ u, if deg G u < j then (1:ℝ) else 0 := by
  rw [avail,active,← sum_filter (fun u => deg G u < j) (fun _ => (1:ℝ)),
    sum_const,nsmul_eq_mul,mul_one]

lemma avail_change (hG : Simple G) (hp : (u,v) ∈ options d univ G) (j : ℕ) :
    avail j (link G u v) - avail j G = -(member (band j G) u + member (band j G) v) := by
  obtain ⟨hu,hv,hne,hg⟩ := mem_options.mp hp
  have hh : ¬ G v u := fun he => hg (hG.2 _ _ he)
  let a (v : V) := if deg G v < j then (1:ℝ) else 0
  have hc (w : V) : (if deg G w + 1 < j then (1:ℝ) else 0) - a w =
      -member (band j G) w := by
    simp only [a,member,band_iff]
    split_ifs <;> first | omega | norm_num
  rw [avail_sum,avail_sum,endpoint_sum _ a hu.1 hv.1 hne
    (fun w h1 h2 => by rw [deg_link_other _ h1 h2]),
    endpoint_sum a a hu.1 hv.1 hne (fun _ _ _ => rfl),deg_link hne hg,link_comm,
    deg_link hne.symm hh]
  linarith [hc u,hc v]

lemma freq_bounds (j : ℕ) (G : Graph V) :
    0 ≤ freq j G ∧ freq j G ≤ 1 := by
  have hs : 0 ≤ (sizeR V)⁻¹ := by unfold sizeR; positivity
  refine ⟨mul_nonneg hs (by unfold avail; positivity),
    (mul_le_mul_of_nonneg_left (avail_le j G) hs).trans ?_⟩
  rcases eq_or_ne (sizeR V) 0 with h|h
  · simp [h]
  rw [inv_mul_cancel₀ h]

lemma freq_change (s : Bulk d i m G) (hp : (u,v) ∈ options d univ G) (j : ℕ) :
    |freq j (link G u v) - freq j G| ≤ 2 * stepSize d G := by
  rw [freq,freq,← mul_sub,avail_change s.valid.simple hp,abs_mul,abs_neg,
    abs_of_pos (inv_pos.mpr s.size)]
  refine le_trans (b:=(sizeR V)⁻¹*2) (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr s.size).le) ?_
  · unfold member
    split_ifs <;> norm_num
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_iff_one_le_mul₀ s.size).mpr s.lower) (by norm_num)

lemma freq_drift (s : Bulk d i m G) (hj : j ≤ d) :
    |drift d G (freq j) - (freq (j-1) G - freq j G)| ≤ (4+m*d) * stepSize d G := by
  have he : drift d G (avail j) = -dual d G (band j G) := by
    rw [drift_eq d G _ (k:=fun p => -(member (band j G) p.1 + member (band j G) p.2))
      (fun _ _ hp => avail_change s.valid.simple hp j),sum_neg_distrib,mul_neg,dual]
  have hh := dual_error s (band_sub hj G)
  have hp := s.posM
  have hs := s.size
  have ht := s.step
  unfold freq
  rw [drift_scale,he,← mul_sub,← mul_sub,
      show -dual d G (band j G)-(avail (j-1) G-avail j G) =
        #(band j G)-dual d G (band j G) by rw [band_eq]; ring,
      abs_mul,abs_of_pos (inv_pos.mpr hs),abs_of_nonneg hh.1]
  rw [← div_eq_inv_mul,div_le_iff₀ hs]
  exact hh.2.trans (mul_le_mul_of_nonneg_left
    (by unfold sizeR; exact_mod_cast card_le_univ (band j G)) (by positivity))

end LastCycles
