module

public import ClanBounds.Words

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ClanBounds

variable {V : Type}

variable {m n : ℕ}

/-- The midpoints of full paths force their ends to approach. See `lem:middle`. -/
theorem middle {m n : ℕ} {U : Set (Label m n)} {p q : Pair m}
    (hn : 2 ≤ n) (hu : m + 2 ≤ 2*n) (hi : Inside (host m n) U m)
    (hp : Full U p) (hq : Full U q) :
    min (gap p q.1) (gap p q.2) < n := by
  let i : Index n := ⟨n/2-1, by omega⟩
  have e : i.val+1 = n/2 := by simp only [i]; omega
  obtain ⟨hl,hr⟩ := gap_zero p
  by_contra hh
  have h₁ : n ≤ gap p q.1 := by omega
  have h₂ : n ≤ gap p q.2 := by omega
  have hne : q ≠ p := by
    intro he
    subst q
    omega
  let f := fun a => n + min n (gap p a)
  have hS : smooth f := by
    intro a b h
    have := gap_smooth p a b h
    unfold f
    omega
  have hF : fits U f := by
    intro r _
    unfold f
    omega
  have hc := control (hi _ (hq i) _ (hp i)) hS hF (fun r => r = p)
  simp only [raise,height,hq,hp,ite_eq_left,ite_eq_right hne,f,hl,hr,
    min_eq_left h₁,min_eq_left h₂] at hc
  omega

def barrierFn (p : Pair m) (w : Word m) (T n : ℕ) (a : Word m) :=
  min (hammingDist w a) (max n (m-T+gap p a))

theorem barrierSmooth (p : Pair m) (w : Word m) (T n : ℕ) :
    smooth (barrierFn p w T n) := by
  intro a b h
  have h₁ := gap_smooth p a b h
  have h₂ := radial w a b h
  unfold barrierFn
  omega

theorem barrierFits {U : Set (Label m n)} {p : Pair m} {w : Word m} {T : ℕ}
    (hu : m+2 ≤ 2*n) (h₁ : hammingDist w p.1 = m) (h₂ : hammingDist w p.2 = m)
    (hnear : ∀ r, Full U r → min (gap p r.1) (gap p r.2) < n)
    (hT : ∀ r, Full U r → max (gap p r.1) (gap p r.2) ≤ T) :
    fits U (barrierFn p w T n) := by
  have far (a : Word m) : m ≤ hammingDist w a + gap p a := by
    have l := hammingDist_triangle_right w p.1 a
    have r := hammingDist_triangle_right w p.2 a
    unfold gap
    omega
  intro r hr
  have l := far r.1
  have h := far r.2
  have hl := cap w r.1
  have hr' := cap w r.2
  have g := hnear r hr
  have t := hT r hr
  unfold barrierFn
  omega

theorem forbiddenFull {U : Set (Label m n)} (hn : 2 ≤ n) (hm : n ≤ m)
    (hu : m+2 ≤ 2*n) (hs : Base m n ⊆ U) (hi : Inside (host m n) U m)
    (p : Pair m) (hp : Full U p) : False := by
  let F := fun r : Pair m => max (gap p r.1) (gap p r.2)
  let B := univ.filter (Full U)
  have hB : B.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  obtain ⟨q,hq',hmax⟩ := exists_max_image B F hB
  have hq := (mem_filter.mp hq').2
  let T := F q
  obtain ⟨w,h₁,h₂,g₁,g₂⟩ := antipode p.1 p.2 q.1 q.2
  let f := barrierFn p w T n
  have fitsF : fits U f := barrierFits hu h₁ h₂
    (fun _ hr => middle hn hu hi hp hr)
    (fun r hr => hmax r (mem_filter.mpr ⟨mem_univ _,hr⟩))
  have hf : f w = 0 := by simp [f,barrierFn]
  have hends : n ≤ f q.1 ∧ n ≤ f q.2 ∧ (f q.1 = m ∨ f q.2 = m) := by
    have s₁ := gap_cap p q.1
    have s₂ := gap_cap p q.2
    unfold f barrierFn T F
    omega
  have hmid (i : Index n) : min (f q.1 + (i.val+1)) (f q.2 + (n-(i.val+1))) ≤ m := by
    have h := control (hi _ (hq i) _ (hs (inBase w))) (barrierSmooth p w T n)
      fitsF (fun _ => False)
    change height U f (fun _ => False) q i ≤ f w + m at h
    simpa [height,hq,hf] using h
  have hl := hmid ⟨0,by omega⟩
  have hr := hmid ⟨n-2,by omega⟩
  dsimp at hl hr
  omega

/-- No enlargement of the base respects the internal diameter bound. See `thm:barrier`. -/
theorem barrier {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n)
    (U : Set (Label m n)) (hs : Base m n ⊆ U) (hi : Inside (host m n) U m) :
    U ⊆ Base m n := by
  have hnone := forbiddenFull hn hm hu hs hi
  rintro (a | ⟨p,i⟩) hx
  · exact inBase a
  obtain ⟨w,h₁,h₂,_,_⟩ := antipode p.1 p.2 p.1 p.2
  have hf : fits U (hammingDist w) := fun q hq => False.elim (hnone q hq)
  have h := control (hi _ hx _ (hs (inBase w))) (radial w) hf (fun _ => False)
  have hbr : ¬ Full U p := hnone p
  simp only [raise,height,ite_eq_right hbr,h₁,h₂,hammingDist_self,zero_add] at h
  split at h <;> omega

/-- The Hamming base realizes the prescribed indices with a boundary edge. See `thm:construction`. -/
theorem construction {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hu : m + 2 ≤ 2*n) :
    Clan (host m n) (Base m n) m n ∧ Boundary (host m n) (Base m n) := by
  obtain ⟨hi,ha,ma⟩ := ground hn hm
  let a : Word m := fun _ => 0
  let i : Index n := ⟨0,by omega⟩
  refine ⟨⟨by omega,hm,⟨_,inBase a⟩,ha,hi,ma,barrier hn hm hu⟩,
    .inl a,inBase a,.inr ((a,a),i),?_,Or.inl ⟨rfl,rfl⟩⟩
  rintro ⟨_,h⟩
  cases h

theorem edgeCase : Feasible 1 1 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun a b => a ≠ b ∧ (a = 0 ∨ b = 0)
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let S : Set (Fin 3) := {a | a ≠ 2}
  have hi : Inside G S 1 := by
    intro a ha b hb
    refine ⟨ha,b,?_,stay hb _ _⟩
    by_cases e : a = b
    · exact Or.inl e
    · change a ≠ 2 at ha
      change b ≠ 2 at hb
      exact Or.inr ⟨e,by omega⟩
  have ma : ∀ U, S ⊆ U → Ambient G U 1 → U ⊆ S := by
    intro U hU hu a ha e
    subst a
    have hc := hu 1 (hU (by decide : (1 : Fin 3) ≠ 2)) 2 ha
    simp [Near,G] at hc
  refine ⟨Fin 3,inferInstance,G,S,⟨by decide,le_rfl,⟨0,by decide⟩,?_,hi,ma,?_⟩,
    0,by decide,2,fun h => h rfl,by decide,Or.inl rfl⟩
  · intro a ha b hb
    exact (hi a ha b hb).liftSet (Set.subset_univ _)
  · intro U hU hu
    exact ma U hU fun a ha b hb => (hu a ha b hb).liftSet (Set.subset_univ _)

/-- Complete classification of index pairs for clans with a boundary. See `thm:spectrum`. -/
theorem spectrum (m n : ℕ) :
    Feasible m n ↔ 0 < n ∧ n ≤ m ∧ (m = n ∨ m + 2 ≤ 2*n) := by
  constructor
  · rintro ⟨V,_,G,S,h,b⟩
    refine ⟨h.1,h.2.1,?_⟩
    rcases h.2.1.eq_or_lt with eq | lt
    · exact Or.inl eq.symm
    · exact Or.inr (ceiling h b lt)
  · rintro ⟨hn,hm,hu⟩
    by_cases he : n = 1
    · have h : m = 1 := by omega
      subst m n
      exact edgeCase
    · exact ⟨Label m n,inferInstance,host m n,Base m n,construction (by omega) hm (by omega)⟩

end ClanBounds
