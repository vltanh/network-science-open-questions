module

public import CliqueSubdivisions.SeparationMass

@[expose] public section

namespace CliqueSubdivisions.Separation

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Arms Simplicity

variable {s m : ℕ} {v : Word s m}

lemma avg_eq (E : Shuffle m → Prop) :
    avg (fun π => bit (E π)) = mass univ E / (univ : Finset (Shuffle m)).card := by
  unfold avg bit mass
  rw [sum_boole E,card_univ]

lemma denom_pos {J : ℕ} (hJ : 2*J+1 < 2*m) :
    0 < 2*(m:ℝ) - 2*J - 1 := by
  have h : 2*(J:ℝ)+1 < 2*m := by exact_mod_cast hJ
  linarith only [h]

lemma start_mass {J D : ℕ} {x y : Fin s} (hd : ∀ a, 2 ≤ freq v a)
    (hx : freq v x ≤ D) (hy : freq v y ≤ D) (hJ : 2*J+1 < 2*m) {t : ℕ} (ht : t ∈ range J) :
    mass univ (fun π => ∃ i ∈ univ.filter (fun i => v i = x), follow v π y t univ i) ≤
      ((univ : Finset (Shuffle m)).card:ℝ) *
        ((D:ℝ)^2 / (2*(m:ℝ) - 2*J - 1) *
          (1 + excess v / (2*(m:ℝ) - 2*J - 1))^t) := by
  let L := 2*(m:ℝ)-2*J-1
  have hl : 0 < L := denom_pos hJ
  have hR : L + 2*t ≤ ((univ : Finset (Slot m)).card:ℝ)-1 := by
    rw [card_univ]
    change L + 2*t ≤ slots m - 1
    rw [slots_eq]
    unfold L
    linarith only [(Nat.cast_lt.mpr (mem_range.mp ht) : (t:ℝ) < J)]
  let F i π := follow v π y t univ i
  let T := univ.filter fun i => v i = x
  let C := ((univ : Finset (Shuffle m)).card:ℝ) * ((D:ℝ)/L * (1 + excess v / L)^t)
  have hC : 0 ≤ C := by
    have he := excess_nonneg hd
    unfold C
    positivity
  refine (cover_mass _ T _ F (fun _ _ h => h)).trans ?_
  calc
    _ ≤ ∑ _ ∈ T, C := sum_le_sum fun i _ =>
      follow_mass hd hy hl t (law_shuffle m) (mem_univ _) hR
    _ = (freq v x:ℝ) * C := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ D * C := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) hC
    _ = _ := by unfold C L; ring

theorem far_sharp (v : Word s m) (x y : Fin s) (D J : ℕ) (hd : ∀ a, 2 ≤ freq v a)
    (hx : freq v x ≤ D) (hy : freq v y ≤ D) (hJ : 2*J+1 < 2*m) :
    avg (fun π => bit (short v π x y J)) ≤
      (D:ℝ)^2 / (2*(m:ℝ) - 2*J - 1) *
        ∑ j ∈ range J, (1 + excess v / (2*(m:ℝ) - 2*J - 1))^j := by
  let F t π := ∃ i ∈ univ.filter (fun i => v i = x), follow v π y t univ i
  have h : 0 < ((univ : Finset (Shuffle m)).card:ℝ) := by
    rw [card_univ]
    exact Nat.cast_pos.mpr (Fintype.card_pos (α := Shuffle m))
  rw [avg_eq,div_le_iff₀ h,mul_comm _ ((univ : Finset (Shuffle m)).card:ℝ),
    mul_sum, mul_sum]
  exact (cover_mass _ (range J) _ F (fun _ _ => short_follow)).trans
    (sum_le_sum fun _ ht => start_mass hd hx hy hJ ht)

theorem far_pairs (v : Word s m) (T : Finset (Fin s × Fin s)) (D J : ℕ)
    (hd : ∀ a, 2 ≤ freq v a) (ht : ∀ p ∈ T, freq v p.1 ≤ D ∧ freq v p.2 ≤ D)
    (hJ : 2*J+1 < 2*m) :
    avg (fun π => bit (∃ p ∈ T, p.1 ≠ p.2 ∧ short v π p.1 p.2 J)) ≤
      (T.card:ℝ) * ((D:ℝ)^2 / (2*(m:ℝ) - 2*J - 1) *
        ∑ j ∈ range J, (1 + excess v / (2*(m:ℝ) - 2*J - 1))^j) := by
  let E (p : Fin s × Fin s) (π : Shuffle m) := short v π p.1 p.2 J
  let H : Finset (Shuffle m) := univ
  have he := cover_mass H T (fun π => ∃ p ∈ T, p.1 ≠ p.2 ∧ short v π p.1 p.2 J) E (by
    rintro π _ ⟨p,hp,_,h⟩
    exact ⟨p,hp,h⟩)
  rw [avg_eq]
  refine (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)).trans ?_
  rw [div_eq_mul_inv, sum_mul,← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  have hh := far_sharp v p.1 p.2 D J hd (ht p hp).1 (ht p hp).2 hJ
  rw [avg_eq,div_eq_mul_inv] at hh
  exact hh

theorem far (v : Word s m) (x y : Fin s) (D J : ℕ) (hd : ∀ a, 2 ≤ freq v a)
    (hxy : x ≠ y) (hx : freq v x ≤ D) (hy : freq v y ≤ D) (hJ : 2*J+1 < 2*m) :
    avg (fun π => bit (short v π x y J)) ≤
      (D:ℝ)^2 / (2*(m:ℝ) - 2*J - 1) *
        ∑ j ∈ range J, (1 + (excess v + 1) / (2*(m:ℝ) - 2*J - 1))^j := by
  have h₀ := denom_pos hJ
  have hp := excess_nonneg hd
  have h := far_pairs v {(x,y)} D J hd (by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact ⟨hx,hy⟩) hJ
  rw [card_singleton,Nat.cast_one,one_mul] at h
  have h' := avg_mono (f := fun π => bit (short v π x y J))
    (g := fun π => bit (∃ p ∈ ({(x,y)} : Finset (Fin s × Fin s)),
      p.1 ≠ p.2 ∧ short v π p.1 p.2 J))
    (fun _ => bit_mono (fun hs => ⟨(x,y),mem_singleton_self _,hxy,hs⟩))
  exact (h'.trans h).trans (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
    pow_le_pow_left₀ (by positivity) (add_le_add_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) h₀.le) _) _) (by positivity))

end

end CliqueSubdivisions.Separation
