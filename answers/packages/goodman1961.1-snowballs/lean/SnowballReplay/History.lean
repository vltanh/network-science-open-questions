module

public import SnowballReplay.Gain

@[expose] public section

open Finset
noncomputable section

namespace SnowballReplay

variable {g : Rows} {s m h : ℕ} {V B E I : People} {p : ℝ} {T R : Groups}

theorem split_law (ht : UniformBlocks T m) (hr : R ⊆ T) (p : ℝ) (f : People → ℝ) :
    avg p (members T) f = avg p (members (T \ R))
      (fun E => avg p (members R) (fun I => f (E ∪ I))) := by
  have hD := ht.disjoint hr
  have he : members T = members (T \ R) ∪ members R := by
    rw [← members_union, sdiff_union_of_subset hr]
  exact (congrArg (fun F => avg p F f) he).trans (avg_union hD.symm p f)

private theorem fixed_reach (hs : 0 < s) (hI : I ⊆ members (inside (targets g s m V) (reach g h B))) :
    reach g h (B ∪ (E ∪ I)) = reach g h (B ∪ E) := by
  rw [← union_assoc, reach_union, union_eq_left]
  intro x hx
  obtain ⟨y,hy,hyx⟩ := mem_reach_iff.mp hx
  obtain ⟨C,hC,hyC⟩ := mem_members.mp (hI hy)
  obtain ⟨hc,hr⟩ := mem_inside.mp hC
  exact reach_mono subset_union_left
    (hr (reach_sub (target_closed hs hc) (singleton_subset_iff.mpr hyC) hyx))

private theorem split_hits (ht : UniformBlocks T m) (hr : R ⊆ T)
    (hE : E ⊆ members (T \ R)) (hI : I ⊆ members R) :
    (hits T (E ∪ I)).card = (hits (T \ R) E).card + (hits R I).card := by
  have hd := ht.disjoint hr
  have he : hits T (E ∪ I) = hits (T \ R) E ∪ hits R I := by
    calc
      _ = hits ((T \ R) ∪ R) (E ∪ I) := by rw [sdiff_union_of_subset hr]
      _ = _ := by
        rw [hits_union, member_hits (disjoint_of_subset_left hE hd.symm),
          union_comm E I, member_hits (disjoint_of_subset_left hI hd)]
  rw [he,card_union_of_disjoint]
  exact disjoint_sdiff.symm.mono (hits_sub _ _) (hits_sub _ _)

/-- Conditioning on the final interviews gives the same average starting
from the simplified estimate or the replay estimate. A singleton indicator
for φ selects a particular interview file. -/
theorem histories (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (φ : People → ℝ) :
    avg p V (fun S => φ (reach g h S) * simplified g s m h p S) =
    avg p V (fun S => φ (reach g h S) * estimate g s m h p S) := by
  have ha := hitChance_pos hp hp' hm
  let T := targets g s m V
  have hu : UniformBlocks T m := targets_uniform _ _ _ _
  have hv : members T ⊆ V := targets_sub _ _ _ _
  rw [outside_law hv, outside_law hv]
  refine avg_congr fun B hB => ?_
  let R := inside T (reach g h B)
  have hr : R ⊆ T := filter_subset _ _
  have hd := hu.disjoint hr
  rw [split_law hu hr, split_law hu hr]
  refine avg_congr fun E hE => ?_
  let c := φ (reach g h (B ∪ E))
  let j := (hits (T \ R) E).card
  have aux (I : People) (hI : I ⊆ members R) :
      simplified g s m h p (B ∪ (E ∪ I)) = (j + (hits R I).card : ℝ) / hitChance p m ∧
      estimate g s m h p (B ∪ (E ∪ I)) = R.card + j / hitChance p m := by
    have hi : E ∪ I ⊆ members T := union_subset (Subset.trans hE (members_mono sdiff_subset))
      (Subset.trans hI (members_mono hr))
    have hc : covered g s m h (B ∪ (E ∪ I)) = R := fixed ht hV hB hi
    have hS : B ∪ (E ∪ I) ⊆ V := union_subset (Subset.trans hB sdiff_subset) (Subset.trans hi hv)
    have hb : Disjoint B (members T) := disjoint_of_subset_left hB disjoint_sdiff.symm
    constructor
    · rw [simplified,seeded ht hV hS,member_hits hb,split_hits hu hr hE hI,Nat.cast_add]
    · rw [estimate,z,hc,needed hs ht hV hS,hc,
        member_hits (disjoint_of_subset_right (members_mono (sdiff_subset (s:=T) (t:=R))) hb),
        union_comm E I,member_hits (disjoint_of_subset_left hI hd)]
  calc
    _ = avg p (members R) (fun I =>
        c * (j : ℝ) / hitChance p m + (c / hitChance p m) * (hits R I).card) := by
      refine avg_congr fun I hI => ?_
      rw [fixed_reach hs (show I ⊆ members (inside (targets g s m V) (reach g h B)) from hI),
        (aux I hI).1]
      unfold c
      ring
    _ = avg p (members R) (fun _ => c * (R.card + j / hitChance p m)) := by
      rw [hit_law (hu.subfamily hr) p (fun i =>
        c * (j : ℝ) / hitChance p m + (c / hitChance p m) * i), binomial_affine, avg_const]
      field_simp
      ring
    _ = _ := by
      refine avg_congr fun I hI => ?_
      rw [fixed_reach hs (show I ⊆ members (inside (targets g s m V) (reach g h B)) from hI),
        (aux I hI).2]

end SnowballReplay
