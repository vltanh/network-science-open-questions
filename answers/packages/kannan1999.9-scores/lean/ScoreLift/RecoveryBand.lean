module

public import ScoreLift.RecoverySizes

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {m k p n : ℕ} {s : List ℕ} {E F α ε : ℝ}

lemma promised_mono (h : promised m s E) (hef : E ≤ F) : promised m s F := by
  obtain ⟨hf,hb,⟨L,H,hd,hl,he,hc,hs⟩,hr⟩ := h
  exact ⟨hf,fun i => (hb i).trans hef,⟨L,H,hd,hl,he,hc.trans hef,hs⟩,hr⟩

lemma cube_bound (hα : 0 < α) (he : ((k:ℝ)+1)*α ≥ 3) (hp : 2 < p) (hn : p^(k+1) ≤ n) :
    (p:ℝ)^3 ≤ (n:ℝ)^α := by
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast show 1 ≤ p by omega
  have he' : ((3 : ℕ) : ℝ) ≤ ((k+1 : ℕ):ℝ)*α := by simpa using he
  have hn' : (p:ℝ)^(k+1) ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ = (p:ℝ)^((3:ℕ):ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (p:ℝ)^(((k+1 : ℕ):ℝ)*α) := Real.rpow_le_rpow_of_exponent_le hp₁ he'
    _ = ((p:ℝ)^(k+1))^α := Real.rpow_natCast_mul (by positivity) _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hn' hα.le

lemma scaled (hα : 0 < α) (he : ((k:ℝ)+1)*α ≥ 3) (hp : 2 < p) (hn : p^(k+1) ≤ n)
    (hε : 0 < ε) (hle : 2 ≤ (p:ℝ)*ε) : 2*(p:ℝ)^2 ≤ ε*(n:ℝ)^α := by
  calc
    _ ≤ ((p:ℝ)*ε)*(p:ℝ)^2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = ε*(p:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (cube_bound hα he hp hn) hε.le

lemma uniform (hk : 3 ≤ k) (hα : 0 < α) (he : ((k:ℝ)+1)*α ≥ 3)
    (r c : List ℕ) (s : List ℕ) (hs : s ∈ batch k r c) :
    promised r.length s ((s.length:ℝ)^α) := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hlen,hq,_⟩ := one_query hk hp
  have h := (chosen_info hp).2.1
  have hle : 2 ≤ (p:ℝ)*1 := by rw [mul_one];exact_mod_cast show 2 ≤ p by omega
  apply promised_mono hq
  simpa only [one_mul] using scaled hα he (by omega : 2 < p)
    ((Nat.le_add_left _ r.length).trans_eq hlen.symm) zero_lt_one hle

lemma negligible (hk : 3 ≤ k) (hα : 0 < α) (he : ((k:ℝ)+1)*α ≥ 3)
    (hε : 0 < ε) : ∃ M : ℕ, ∀ r c, ∀ s ∈ batch k r c, M ≤ s.length →
      promised r.length s (ε*(s.length:ℝ)^α) := by
  let t := ⌈2/ε⌉₊
  refine ⟨t+t^(k+1),?_⟩
  intro r c s hs hM
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hlen,hq,_⟩ := one_query hk hp
  have h := (chosen_info hp).2.1
  have ht : t ≤ p := by
    by_contra! h'
    have := Nat.pow_le_pow_left h'.le (k+1)
    omega
  have hle : 2 ≤ (p:ℝ)*ε :=
    (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
  exact promised_mono hq (scaled hα he (by omega : 2 < p)
    ((Nat.le_add_left _ r.length).trans_eq hlen.symm) hε hle)

end

end ScoreLift.Recovery
