module

public import KernelParity.Contraction

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

namespace KernelParity


variable {n r : ℕ} {G G' : Graph n} {H : Graph (n+1)}

def chosen (h : High G) : Fin n := Classical.choose h

lemma chosen_first (h : High G) : First G (chosen h) := (Classical.choose_spec h).1

lemma chosen_mixed (h : High G) : Mixed G (chosen h) := (Classical.choose_spec h).2

def insertSplit (h : High G) (y : Fin (n+1)) := expand G (chosen h) y

lemma expansion_low (h : High G) (y : Fin (n+1)) :
    First (insertSplit h y) (y.succAbove (chosen h)) ∧
    Forced (insertSplit h y) (y.succAbove (chosen h)) y :=
  let t := split_first y (chosen_mixed h)
  ⟨t.2.mpr (chosen_first h),t.1⟩

lemma expansion_mem (hk : Kernel r G) (h : High G) (y : Fin (n+1)) :
    insertSplit h y ∈ lowSet r (n+1) :=
  mem_low.mpr ⟨(split_kernel _ _ _).mpr ⟨hk,chosen_mixed h⟩,
    ⟨_,y,expansion_low h y⟩⟩

lemma expansion_inj {h : High G} {h' : High G'} {y y' : Fin (n+1)}
    (he : insertSplit h y = insertSplit h' y') : G = G' ∧ y = y' := by
  obtain ⟨fa,pa⟩ := expansion_low h y
  obtain ⟨fb,pb⟩ := expansion_low h' y'
  rw [he] at fa pa
  have hx := first_unique fa fb
  rw [hx] at pa
  have hy := forced_unique pa pb
  subst y'
  have hc := Fin.succAbove_right_injective hx
  have ha : contract (insertSplit h y) (chosen h) y = G :=
    (inverse G (insertSplit h y) (chosen h) y).1
  have hb : contract (insertSplit h' y) (chosen h') y = G' :=
    (inverse G' (insertSplit h' y) (chosen h') y).1
  rw [he,hc,hb] at ha
  exact ⟨ha.symm,rfl⟩

lemma expansion_surj (hg : H ∈ lowSet r (n+1)) :
    ∃ G : Graph n, Kernel r G ∧ ∃ h : High G, ∃ y, insertSplit h y = H := by
  obtain ⟨hk,p,y,hp,hf⟩ := mem_low.mp hg
  obtain ⟨x,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr (forced_ne hf)
  let G := contract H x y
  have he : expand G x y = H := (inverse G H x y).2 hf
  rw [← he] at hk hp
  obtain ⟨h0,h1⟩ := (split_kernel G x y).mp hk
  have h2 := (split_first y h1).2.mp hp
  have h : High G := ⟨x,h2,h1⟩
  exact ⟨G,h0,h,y,by unfold insertSplit; rw [first_unique (chosen_first h) h2,he]⟩

/-- Inserting the new label in each possible position counts the low class exactly. See `prop:transfer`. -/
theorem transfer (r n : ℕ) :
    (∑ H ∈ lowSet r (n+1), weight H) =
      (n+1 : ℚ) * ∑ G ∈ highSet r n, weight G := by
  let S := highSet r n ×ˢ (univ : Finset (Fin (n+1)))
  have high : ∀ p ∈ S, High p.1 :=
    fun _ hp => (mem_high.mp (mem_product.mp hp).1).2
  calc
    _ = ∑ p ∈ S, weight p.1 := by
      symm
      refine sum_bij (fun p hp => insertSplit (high p hp) p.2) ?_ ?_ ?_ ?_
      · intro p hp
        exact expansion_mem (mem_high.mp (mem_product.mp hp).1).1 (high p hp) p.2
      · intro p _ q _ he
        exact Prod.ext (expansion_inj he).1 (expansion_inj he).2
      · intro H hH
        obtain ⟨G,hg,h,y,he⟩ := expansion_surj hH
        exact ⟨(G,y),mem_product.mpr ⟨mem_high.mpr ⟨hg,h⟩,mem_univ _⟩,he⟩
      · exact fun p hp => (split_weight p.1 (chosen (high p hp)) p.2).symm
    _ = _ := by
      unfold S
      rw [sum_product,mul_sum]
      simp [nsmul_eq_mul]

end KernelParity
