module

public import LastCycles.Rotation
public import LastCycles.CountDefs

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

variable {a : Fin r ↪ ℕ} {z : Fin r → ℕ} {m k j : ℕ} {T : Finset (Fin r)}

section
variable [NeZero l]

omit [Fintype V] in
lemma twist_join (p : Fin l ↪ V) (x y : Fin l × Bool) :
    ∃ z, twist (twist p x) y = twist p z := by
  rcases x with ⟨a,_|_⟩ <;> rcases y with ⟨b,_|_⟩
  · exact ⟨(a+b,false), Function.Embedding.ext fun i =>
      congrArg p (add_assoc a b i).symm⟩
  · exact ⟨(a+b,true), Function.Embedding.ext fun i =>
      congrArg p (show a + (b-i) = a+b-i by abel)⟩
  · exact ⟨(a-b,true), Function.Embedding.ext fun i =>
      congrArg p (show a - (b+i) = a-b-i by abel)⟩
  exact ⟨(a-b,false), Function.Embedding.ext fun i =>
    congrArg p (show a - (b-i) = a-b+i by abel)⟩

omit [Fintype V] in
lemma twist_cancel (p : Fin l ↪ V) (x : Fin l × Bool) :
    ∃ y, twist (twist p x) y = p := by
  rcases x with ⟨a,_|_⟩
  · exact ⟨(-a,false), Function.Embedding.ext fun i =>
      congrArg p (show a + (-a+i) = i by abel)⟩
  exact ⟨(a,true), Function.Embedding.ext fun i =>
    congrArg p (show a - (a-i) = i by abel)⟩

omit [Fintype V] in
lemma twist_dvd (hl : 3 ≤ l) (S : Finset (Fin l ↪ V))
    (h : ∀ p ∈ S, ∀ b, twist p b ∈ S) : 2*l ∣ #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases eq_empty_or_nonempty S with hh|⟨p,hp⟩
    · rw [hh,card_empty]; exact dvd_zero _
    let B := univ.image (twist p)
    have hs : B ⊆ S := by
      intro g hg
      obtain ⟨b,_,rfl⟩ := mem_image.mp hg
      exact h _ hp _
    have hb : B.Nonempty := ⟨_,mem_image_of_mem _ (mem_univ (0,false))⟩
    have ha : #B = 2*l := by
      unfold B
      rw [card_image_of_injective _ (twist_unique hl p),card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool,mul_comm]
    rw [← card_sdiff_add_card_eq_card hs,ha]
    refine dvd_add (ih _ (sdiff_ssubset hs hb) ?_) dvd_rfl
    intro g hg b
    obtain ⟨hg,hg'⟩ := mem_sdiff.mp hg
    refine mem_sdiff.mpr ⟨h _ hg _,fun h' => hg' ?_⟩
    obtain ⟨u,_,he⟩ := mem_image.mp h'
    obtain ⟨v,hv⟩ := twist_cancel g b
    obtain ⟨w,hw⟩ := twist_join p u v
    rw [he,hv] at hw
    exact mem_image.mpr ⟨w,mem_univ _,hw.symm⟩

end

lemma cycles_natural (hs : Simple G) (hl : 3 ≤ l) : ∃ m : ℕ, cycles l G = m := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨m,hm⟩ := twist_dvd hl (roots l G) (fun _ h b => (mem_filter.mp (blocked_twist hs h b)).1)
  refine ⟨m,?_⟩
  rw [cycles,hm,Nat.cast_mul]
  have hp : 0 < ((2*l:ℕ):ℝ) := by positivity
  rw [div_eq_iff hp.ne',mul_comm]

end LastCycles
