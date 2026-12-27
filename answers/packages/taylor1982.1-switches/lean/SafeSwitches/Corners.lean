module

public import SafeSwitches.Split

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SafeSwitches

variable {V : Type} [DecidableEq V]

variable {W A B D F P J : Finset V} {G H L : Graph V} {u v x y z : V} {k q : ℕ}
variable {R B' : Finset V}

namespace Split

variable (s : Split W q H x u v A F P J)
include s

theorem floorF (e : B ⊆ F) (n : B.Nonempty) (nx : x ∉ B) :
    q ≤ (bd (W.erase v) H B).card := by
  have uo : u ∈ far W H B := mem_far'.mpr
    ⟨s.uW, fun m => s.notF s.uj (e m), fun _ m => s.sep (e m) s.uj⟩
  have t := s.toFrame.away (fun _ g => s.small.sub (s.memF.mp (e g)).2)
    n nx (mem_far.mp uo).2.1 ⟨_,uo⟩
  have m := le_remove_one (bd_delete W B H v)
  omega

theorem floorJ (e : B ⊆ J) (n : B.Nonempty) (nu : u ∉ B) :
    q+1 ≤ (bd W H B).card := by
  have xo : x ∈ far W H B := mem_far'.mpr
    ⟨s.xW, fun m => s.notF (e m) s.xf,
      fun _ m g => s.sep s.xf (e m) (s.simple.1 _ _ g)⟩
  exact s.toFrame.away (fun _ g => (s.memJ.mp (e g)).1)
    n (mem_far.mp xo).2.1 nu ⟨_,xo⟩

theorem cross (a : B' ⊆ J)
    (m : ∀ b ∈ J, b ∉ B → b ∉ bd (W.erase v) H B → b ∈ B')
    (n : ∀ b ∈ B', b ∉ B ∧ b ∉ bd (W.erase v) H B) :
    (bd (W.erase v) H (F ∩ B)).card + (bd (W.erase v) H B').card ≤
      (bd (W.erase v) H B).card + P.card := by
  apply card_cross
  · intro b hb
    rcases mem_union.mp hb with g | g
    · obtain ⟨hw,hn,c,hc,e⟩ := mem_bd.mp g
      obtain ⟨cf,cb⟩ := mem_inter.mp hc
      rcases s.partition hw with bf | bp | bj
      · exact mem_union.mpr (.inl (bd_intro hw
          (fun m => hn (mem_inter.mpr ⟨bf,m⟩)) cb e))
      · exact mem_union.mpr (.inr bp)
      exact (s.sep cf bj e).elim
    · obtain ⟨hw,hn,c,hc,e⟩ := mem_bd.mp g
      rcases s.partition hw with bf | bp | bj
      · exact (s.sep bf (a hc) (s.simple.1 _ _ e)).elim
      · exact mem_union.mpr (.inr bp)
      by_cases bK : b ∈ B
      · exact ((n _ hc).2 (bd_intro (s.isJ (a hc)) (n _ hc).1 bK (s.simple.1 _ _ e))).elim
      by_cases bN : b ∈ bd (W.erase v) H B
      · exact mem_union.mpr (.inl bN)
      exact (hn (m b bj bK bN)).elim
  · intro b hb
    obtain ⟨hb, hb'⟩ := mem_inter.mp hb
    obtain ⟨hw,hn,c,hc,e⟩ := mem_bd.mp hb
    obtain ⟨cf,cb⟩ := mem_inter.mp hc
    obtain ⟨_,_,d,hd,f⟩ := mem_bd.mp hb'
    have nb : b ∉ B :=
      fun m => (n _ hd).2 (bd_intro (s.isJ (a hd)) (n _ hd).1 m (s.simple.1 _ _ f))
    refine mem_inter.mpr ⟨bd_intro hw nb cb e, ?_⟩
    rcases s.partition hw with bf | bp | bj
    · exact (s.sep bf (a hd) (s.simple.1 _ _ f)).elim
    · exact bp
    exact (s.sep cf bj e).elim

theorem floorLeft (hy : y ∈ F) (b : Block W q H x u v y B) :
    q ≤ (bd (W.erase v) H (F ∩ B)).card := by
  apply s.floorF inter_subset_left ⟨_,mem_inter.mpr ⟨hy,b.start⟩⟩
  exact fun m => (mem_options.mp b.option).1 (b.unique x (mem_inter.mp m).2 s.vx).symm

theorem cover (hy : y ∈ F) (b : Block W q H x u v y B) :
    J ⊆ B ∪ bd (W.erase v) H B := by
  let Z := J \ (B ∪ bd (W.erase v) H B)
  have z : Z ⊆ J := sdiff_subset
  have n : ∀ a ∈ Z, a ∉ B ∧ a ∉ bd (W.erase v) H B := by
    intro a ha
    simpa only [mem_union, not_or] using (mem_sdiff.mp ha).2
  intro w hw
  by_contra no
  have ne : Z.Nonempty := ⟨w,mem_sdiff.mpr ⟨hw,no⟩⟩
  have nu : u ∉ Z := fun m => b.touch.elim (n _ m).1 (n _ m).2
  have m := s.floorJ z ne nu
  have a := s.cross z (fun _ w a b => mem_sdiff.mpr ⟨w, fun t => (mem_union.mp t).elim a b⟩) n
  rw [b.size] at a
  have := s.floorLeft hy b
  by_cases eq : P.card = q
  · have d := card_le_card (bd_restrict (W := W) (fun _ h => s.cap eq (z h)) s.simple)
    omega
  · have d := le_remove_one (bd_delete W Z H v)
    have := s.bound
    omega

omit s in
theorem charge (b : Block W q H x u v y B) (e : B' ⊆ B)
    (m : q ≤ (bd (W.erase v) H B').card)
    (c : ∀ a ∈ B, a ∈ bd (W.erase v) H B' → a ∈ P)
    (d : D ⊆ bd (W.erase v) H B)
    (l : Disjoint D (bd (W.erase v) H B')) :
    D.card ≤ (P ∩ B).card := by
  have sub : D ∪ bd (W.erase v) H B' ⊆ bd (W.erase v) H B ∪ (P ∩ B) := by
    intro w hw
    rcases mem_union.mp hw with a | a
    · exact mem_union.mpr (.inl (d a))
    by_cases g : w ∈ B
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨c w g a,g⟩))
    obtain ⟨ww,_,i,ii,f⟩ := mem_bd.mp a
    exact mem_union.mpr (.inl (bd_intro ww g (e ii) f))
  have a := le_trans (card_le_card sub) (card_union_le _ _)
  rw [card_union_of_disjoint l, b.size] at a
  omega

theorem left (hy : y ∈ F) (b : Block W q H x u v y B)
    (d : D ⊆ bd (W.erase v) H B)
    (l : Disjoint D (bd (W.erase v) H (F ∩ B))) :
    D.card ≤ (P ∩ B).card := by
  refine charge b inter_subset_right (s.floorLeft hy b) ?_ d l
  intro a ha hb
  obtain ⟨hw,hn,c,hc,e⟩ := mem_bd.mp hb
  rcases s.partition hw with af | ap | aj
  · exact (hn (mem_inter.mpr ⟨af,ha⟩)).elim
  · exact ap
  exact (s.sep (mem_inter.mp hc).1 aj e).elim

theorem right (eq : P.card = q) (b : Block W q H x u v y B)
    (ub : u ∈ B) (d : D ⊆ bd (W.erase v) H B) (e : D ⊆ F) :
    D.card ≤ (P ∩ B).card := by
  have low : q ≤ (bd (W.erase v) H (J ∩ B)).card := by
    have fj : x ∈ far W H (J ∩ B) := by
      refine mem_far'.mpr ⟨s.xW, fun m => s.notF (mem_inter.mp m).1 s.xf, ?_⟩
      intro a ha g
      exact s.sep s.xf (mem_inter.mp ha).1 (s.simple.1 _ _ g)
    have sub : J ∩ B ⊆ W := fun _ m => (s.memJ.mp (mem_inter.mp m).1).1
    exact le_trans (s.toSupport.weak.2 _ sub
      ⟨_,mem_inter.mpr ⟨s.uj,ub⟩⟩ ⟨_,fj⟩)
      (card_le_card (bd_restrict (fun _ h => s.cap eq (mem_inter.mp h).1) s.simple))
  refine charge b inter_subset_right low ?_ d ?_
  · intro a ha hb
    obtain ⟨hw,hn,c,hc,g⟩ := mem_bd.mp hb
    rcases s.partition hw with af | ap | aj
    · exact (s.sep af (mem_inter.mp hc).1 (s.simple.1 _ _ g)).elim
    · exact ap
    exact (hn (mem_inter.mpr ⟨aj,ha⟩)).elim
  · refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨_,_,c,hc,g⟩ := mem_bd.mp hb
    exact s.sep (e ha) (mem_inter.mp hc).1 (s.simple.1 _ _ g)

theorem chargeJ (hy : y ∈ F) (b : Block W q H x u v y B)
    (e : D ⊆ J) (d : D ⊆ bd (W.erase v) H B) : D.card ≤ (P ∩ B).card := by
  refine s.left hy b d (disjoint_left.mpr fun a ha hb => ?_)
  obtain ⟨_,_,c,hc,g⟩ := mem_bd.mp hb
  exact s.sep (mem_inter.mp hc).1 (e ha) g

theorem countJ (hy : y ∈ F) (b : Block W q H x u v y B) :
    (J ∩ nbr W H v).card ≤ (P ∩ B).card := by
  apply s.chargeJ hy b inter_subset_left
  intro a ha
  obtain ⟨aj,at'⟩ := mem_inter.mp ha
  rcases mem_union.mp (s.cover hy b aj) with ab | ab
  · have eq := b.unique a ab (mem_nbr.mp at').2
    exact (s.notF aj (eq.symm ▸ hy)).elim
  · exact ab

end Split

end SafeSwitches
