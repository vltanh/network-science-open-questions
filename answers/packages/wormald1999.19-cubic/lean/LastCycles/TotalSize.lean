module

public import LastCycles.TupleCount
public import LastCycles.Intensities

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {L : List ℕ} {S : ℝ} {p : Fin l ↪ V}
open Filter Topology

variable {K : ℝ}

def totalSize (G : Graph V) : List ℕ → ℝ
  | [] => 1
  | l::L => 1 + cycles l G + totalSize G L

lemma total_cons (l : ℕ) (L : List ℕ) (G : Graph V) :
    totalSize G (l::L) = 1 + cycles l G + totalSize G L := rfl

lemma total_one (G : Graph V) (L : List ℕ) :
    1 + (L.length:ℝ) ≤ totalSize G L := by
  induction L with
  | nil => simp [totalSize]
  | cons l L ih =>
    rw [total_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [cycles_nonneg l G]

lemma total_pos (G : Graph V) (L : List ℕ) : 0 < totalSize G L :=
  lt_of_lt_of_le (by positivity) (total_one G L)

lemma total_tail (G : Graph V) (l : ℕ) (L : List ℕ) :
    totalSize G L ≤ totalSize G (l::L) :=
  le_add_of_nonneg_left (add_nonneg zero_le_one (cycles_nonneg _ _))

lemma total_pref (G : Graph V) (l : ℕ) (L : List ℕ) :
    cycles l G ≤ totalSize G (l::L) :=
  (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (total_pos _ _).le)

lemma total_mono (L : List ℕ) : increasing (fun G : Graph V => totalSize G L) := by
  induction L with
  | nil => exact fun _ _ _ => le_rfl
  | cons l L ih =>
    exact fun G J h => add_le_add (add_le_add le_rfl (cycles_mono l h)) (ih G J h)

lemma size_inc (L : List ℕ) (r : ℕ) :
    increasing (fun G : Graph V => totalSize G L ^ r) :=
  fun G J h => pow_le_pow_left₀ (total_pos _ _).le (total_mono L G J h) r

lemma factor_abs (l : ℕ) (L : List ℕ) (G : Graph V) :
    |cycles l G - (L.count l:ℝ)| ≤ totalSize G (l::L) := by
  have h : (L.count l:ℝ) ≤ L.length := by exact_mod_cast (show L.count l ≤ L.length from List.count_le_length)
  rw [abs_le,total_cons]
  constructor <;> linarith [total_one G L,Nat.cast_nonneg (L.count l) (α:=ℝ),
    cycles_nonneg l G]

lemma factorial_abs (G : Graph V) (L : List ℕ) :
    |factorialProduct G L| ≤ totalSize G L ^ L.length := by
  induction L with
  | nil => simp [factorialProduct]
  | cons l L ih =>
    rw [factorialProduct,List.length_cons,pow_succ',abs_mul]
    exact mul_le_mul (factor_abs _ _ _)
      (ih.trans (pow_le_pow_left₀ (total_pos G L).le (total_tail G l L) _))
      (abs_nonneg _) (total_pos _ _).le

lemma plant_abs (G : Graph V) (hl : validList L) :
    |plant L G| ≤ totalSize G L ^ L.length := by
  rw [abs_of_nonneg (plant_nonneg L G)]
  refine (plant_upper hl G).trans ?_
  clear hl
  induction L with
  | nil => simp
  | cons l L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (cycles_nonneg _ _)).trans
      (mul_le_mul (total_pref _ _ _) (pow_le_pow_left₀ (total_pos _ _).le (total_tail _ _ _) _)
        (pow_nonneg (total_pos _ _).le _) (total_pos _ _).le)

def sizeMoment (d n r : ℕ) (L : List ℕ) :=
  run d (fun G : Graph (Fin n) => totalSize G L ^ r) (d*n/2) emptyGraph

lemma total_bound (hd : 2 ≤ d) (hl : validList L) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, sizeMoment d n r L ≤ C := by
  induction L with
  | nil =>
    refine ⟨1,zero_lt_one,fun n => ?_⟩
    simp [sizeMoment,totalSize,run_const]
  | cons l L ih =>
    obtain ⟨h₁,h₂⟩ := valid_cons.mp hl
    obtain ⟨B,hB,hB'⟩ := ih h₂
    obtain ⟨C,hC,hC'⟩ := boundedMoments d l r hd h₁
    refine ⟨2^r * (2^r * (1^r + C)+B),by positivity,fun n => ?_⟩
    have h (G : Graph (Fin n)) :
        totalSize G (l::L)^r ≤ 2^r * (2^r * (1^r + cycles l G ^ r) + totalSize G L ^ r) := by
      rw [total_cons]
      exact (power_split r (add_nonneg zero_le_one (cycles_nonneg _ _)) (total_pos _ _).le).trans
        (mul_le_mul_of_nonneg_left (add_le_add
          (power_split r zero_le_one (cycles_nonneg _ _)) le_rfl) (by positivity))
    refine (run_mono h d (d*n/2) emptyGraph).trans ?_
    simp only [run_scale,run_plus,run_const]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hC' n)) (by positivity)) (hB' n))
      (by positivity)

lemma factorial_local (h : ∀ a b, G a b → J a b) (hK : 0 < K)
    (hj : totalSize J L ≤ K) :
    |factorialProduct J L - factorialProduct G L| ≤
      (K+1)^L.length * (totalSize J L-totalSize G L) := by
  induction L with
  | nil => simp [factorialProduct,totalSize]
  | cons l L ih =>
    have hg := total_mono L G J h
    have hi := cycles_mono l h
    have h₂ := (total_tail J l L).trans hj
    have hx := factorial_abs G L
    have hh : totalSize J L-totalSize G L ≤
        totalSize J (l::L)-totalSize G (l::L) := by rw [total_cons,total_cons]; linarith
    have hy : cycles l J-cycles l G ≤ totalSize J (l::L)-totalSize G (l::L) := by
      rw [total_cons,total_cons]; linarith
    let B := (K+1)^L.length
    let D := totalSize J (l::L)-totalSize G (l::L)
    have hb : 0 ≤ B := by unfold B; positivity
    have hd : 0 ≤ D := sub_nonneg.mpr (total_mono _ _ _ h)
    have ha : |factorialProduct G L| ≤ B := hx.trans
      (pow_le_pow_left₀ (total_pos G L).le (by linarith) _)
    have h₁ := mul_le_mul ((factor_abs l L J).trans hj)
      ((ih h₂).trans (mul_le_mul_of_nonneg_left hh hb)) (abs_nonneg _) hK.le
    have h₂' := mul_le_mul (show |cycles l J-cycles l G| ≤ D by
      rw [abs_of_nonneg (sub_nonneg.mpr hi)]; exact hy) ha (abs_nonneg _) hd
    rw [← abs_mul] at h₁ h₂'
    have hh' := (abs_add_le _ _).trans (add_le_add h₁ h₂')
    rw [factorialProduct,factorialProduct,List.length_cons,pow_succ']
    refine le_trans ?_ (hh'.trans ?_)
    · exact le_of_eq (by congr 1; ring)
    unfold B D
    exact le_of_eq (by ring)

lemma factorial_difference (L : List ℕ) (h : ∀ a b, G a b → J a b) (hK : 0 < K) :
    |factorialProduct J L - factorialProduct G L| ≤
      (K+1)^L.length * (totalSize J L-totalSize G L) +
        (2/K) * totalSize J L ^ (L.length+1) := by
  have hu := total_pos J L
  rcases le_total (totalSize J L) K with ht|ht
  · exact (factorial_local h hK ht).trans (le_add_of_nonneg_right (by positivity))
  have hh := (factorial_abs G L).trans
    (pow_le_pow_left₀ (total_pos G L).le (total_mono L G J h) _)
  refine (abs_sub _ _).trans ((add_le_add (factorial_abs J L) hh).trans ?_)
  refine le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (sub_nonneg.mpr (total_mono L G J h))))
  rw [div_mul_eq_mul_div,le_div_iff₀ hK,pow_succ]
  linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hu.le L.length)]

end LastCycles
