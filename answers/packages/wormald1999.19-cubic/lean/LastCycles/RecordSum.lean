module

public import LastCycles.Records
public import LastCycles.PackingCount

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

open LateClique

namespace LastCycles

variable {V : Type} [Fintype V] {n d l r t i I y : ℕ} {G J : Graph V}
  {x h : ℝ} {v w : V}
variable {T U : Stamps V y}
  {b c : Graph V → Stamps V y → ℝ}
variable {f : Layout V r l} {u : Slot r l} {a : Slot r l → Fin (y+1)}

lemma all_initial (d n r l y : ℕ) :
    ∑ a : Timetable r l y, initialCost d n a =
      (∑ z : Bins l y, binCost d (r*l) n z)^r := by
  let g (u : Fin r → Bins l y) := ∏ i, binCost d (r*l) n (u i)
  rw [show (∑ a : Timetable r l y, initialCost d n a) = ∑ t, g t from
    (Equiv.curry (Fin r) (Fin l) (Fin (y+1))).sum_comp g]
  have h := sum_prod_piFinset (univ : Finset (Bins l y))
    (fun _ : Fin r => binCost d (r*l) n)
  simpa only [Fintype.piFinset_univ,prod_const,card_univ,Fintype.card_fin] using h

def packPrice (d l r : ℕ) := exp (loss d (r*l))^(r*l) * totalPrice d (r*l) l ^ r

lemma packPrice_nonneg (d l r : ℕ) : 0 ≤ packPrice d l r :=
  mul_nonneg (by positivity) (pow_nonneg (totalPrice_nonneg _ _ _) _)

lemma traced_packs (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (hs : fitsScale l I y 0) (r : ℕ) :
    traced d I (fun G _ => (#(packs r l G):ℝ)) t
      (emptyGraph : Graph (Fin n)) (blank (Fin n) y) 0 ≤ packPrice d l r := by
  have h (a : Timetable r l y) (_ : a ∈ univ) :
      traced d I (scheduledTotal a) t emptyGraph (blank (Fin n) y) 0 ≤
        exp (loss d (r*l))^(r*l) * initialCost d n a := by
    simpa only [Fintype.card_fin] using traced_record (Fin n) hd hl hI
      (t:=t) (by simpa only [Fintype.card_fin] using ht) a
  have he : (fun (G : Graph (Fin n)) (_ : Stamps (Fin n) y) => (#(packs r l G):ℝ)) =
      (fun G T => ∑ a : Timetable r l y, scheduledTotal a G T) := by
    funext G T
    exact recorded_packs _ _ _ _
  rw [he,traced_sum _ _ _ univ scheduledTotal]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,all_initial,packPrice]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => binCost_nonneg _ _ _ _)
      (all_bins hd hn (by omega : 2 ≤ l) hy hs _) r) (by positivity)

lemma traced_cycles (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    (hs : fitsScale l I y 0) (r : ℕ) :
    traced d I (fun G _ => cycles l G ^ r) t
      (emptyGraph : Graph (Fin n)) (blank (Fin n) y) 0 ≤
      crowd d l r + 2^r * packPrice d l r := by
  have s := starting_stage (Fin n) hd hI (t:=t) (by simpa only [Fintype.card_fin] using ht)
  refine (traced_mono s.valid (fun G T hG => cycles_packing hG l r) _ _ _ _).trans ?_
  rw [traced_plus _ _ _ (fun _ _ => crowd d l r)
    (fun G _ => 2^r * (#(packs r l G):ℝ)),traced_const s hI,
    traced_scale _ _ _ (2^r) (fun G _ => (#(packs r l G):ℝ))]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (traced_packs hd hl hI ht hn hy hs r)
    (by positivity))

def prior (G : Graph V) (T : Stamps V y) (S : ℕ) : Graph V :=
  fun v w => G v w ∧ (T v w).val < S

def spread (z : Bins l y) : Timetable 1 l y := fun u => z u.2

lemma spread_inj : Function.Injective (spread (l:=l) (y:=y)) := by
  intro a b h
  exact funext fun i => congrFun h (0,i)

lemma single_cost (z : Bins l y) (d n : ℕ) :
    initialCost d n (spread z) = binCost d l n z := by
  simp [initialCost]
  rfl

lemma lost_trace {S : ℕ} {g : Fin l ↪ V}
    (hg : g ∈ roots l G) (hp : g ∉ roots l (prior G T S)) :
    ∃ z : Bins l y, S ≤ peak z ∧ stamp (single g) T = spread z := by
  let z : Bins l y := fun i => T (g i) (g (finRotate l i))
  refine ⟨z,?_,rfl⟩
  apply le_of_not_gt
  intro he
  apply hp
  exact mem_filter.mpr ⟨mem_univ _,fun i => ⟨root_edge hg _,(le_peak z i).trans_lt he⟩⟩

lemma lost_roots (l S : ℕ) (G : Graph V) (T : Stamps V y) :
    (#(roots l G):ℝ) ≤ #(roots l (prior G T S)) +
      ∑ z : Bins l y with S ≤ peak z, scheduledTotal (spread z) G T := by
  let F := roots l G \ roots l (prior G T S)
  have hm : (#F:ℝ) ≤ ∑ z : Bins l y with S ≤ peak z, scheduledTotal (spread z) G T := by
    simp only [scheduledTotal]
    rw [sum_comm]
    let b (f : Layout V 1 l) :=
      ∑ z : Bins l y with S ≤ peak z, scheduled f (spread z) G T
    refine (le_trans (b:=∑ f ∈ F.image single, b f) ?_
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_))
    · rw [sum_image (single_inj.injOn)]
      have hh (g : Fin l ↪ V) (hg : g ∈ F) : 1 ≤ b (single g) := by
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hg
        obtain ⟨z,hz,hstamp⟩ := lost_trace ha hb
        have he : scheduled (single g) (spread z) G T = 1 := by
          rw [scheduled_iff,ite_eq_left ⟨fits_iff.mpr (single_fits.mpr ha),hstamp⟩]
        refine le_trans he.ge (single_le_sum (f:=fun z => scheduled (single g) (spread z) G T)
          ?_ (mem_filter.mpr ⟨mem_univ _,hz⟩))
        intro a _
        unfold scheduled
        split <;> norm_num
      simpa using sum_le_sum hh
    intro f _ _
    exact sum_nonneg fun z _ => by unfold scheduled; split <;> norm_num
  have hs : roots l (prior G T S) ⊆ roots l G := roots_mono l (fun _ _ h => h.1)
  have he : (#F:ℝ) + #(roots l (prior G T S)) = #(roots l G) := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith

lemma lost_cycles (hl : 3 ≤ l) (S : ℕ) (G : Graph V) (T : Stamps V y) :
    cycles l G ≤ cycles l (prior G T S) +
      ∑ z : Bins l y with S ≤ peak z, scheduledTotal (spread z) G T := by
  have hh := lost_roots l S G T
  have h := div_le_div_of_nonneg_right hh (show 0 ≤ ((2*l:ℕ):ℝ) by positivity)
  rw [add_div] at h
  refine h.trans (add_le_add le_rfl (div_le_self ?_ (by exact_mod_cast (by omega : 1 ≤ 2*l))))
  apply sum_nonneg
  intro z _
  apply sum_nonneg
  intro f _
  unfold scheduled
  split <;> norm_num

lemma traced_late_raw (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2) {S : ℕ} :
    traced d I (fun G _ => cycles l G) t emptyGraph (blank (Fin n) y) 0 ≤
      traced d I (fun G T => cycles l (prior G T S)) t emptyGraph (blank (Fin n) y) 0 +
      exp (loss d l)^l * ∑ z : Bins l y with S ≤ peak z, binCost d l n z := by
  have h (z : Bins l y) (_ : z ∈ univ.filter (fun z : Bins l y => S ≤ peak z)) :
      traced d I (scheduledTotal (spread z)) t emptyGraph (blank (Fin n) y) 0 ≤
        exp (loss d l)^l * binCost d l n z := by
    simpa only [Fintype.card_fin,one_mul,single_cost] using traced_record (Fin n) hd hl hI
      (t:=t) (by simpa only [Fintype.card_fin] using ht) (spread z)
  refine (traced_mono (empty_valid _ _) (fun G T _ => lost_cycles hl S G T) _ _ _ _).trans ?_
  rw [traced_plus _ _ _ (fun G T => cycles l (prior G T S))
    (fun G T => ∑ z : Bins l y with S ≤ peak z, scheduledTotal (spread z) G T)]
  apply add_le_add le_rfl
  rw [traced_sum _ _ _ _ (fun z : Bins l y => scheduledTotal (spread z))]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]

lemma traced_late (hd : 1 ≤ d) (hl : 3 ≤ l)
    (hI : 100*d^2 ≤ I) (ht : t+I = d*n/2) (hn : 0 < n)
    (hy : n * poisson d ((y:ℝ)+1) ≤ 40 * (I:ℝ))
    {S : ℕ} (hs : fitsScale l I y S) :
    traced d I (fun G _ => cycles l G) t emptyGraph (blank (Fin n) y) 0 ≤
      traced d I (fun G T => cycles l (prior G T S)) t emptyGraph (blank (Fin n) y) 0 +
      packPrice d l 1 * powerTail (l-1) S := by
  refine (traced_late_raw hd hl hI ht).trans (add_le_add le_rfl ?_)
  rw [packPrice,one_mul,pow_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (bin_sum hd hn (by omega : 2 ≤ l) hy hs _)
    (by positivity)

end LastCycles
