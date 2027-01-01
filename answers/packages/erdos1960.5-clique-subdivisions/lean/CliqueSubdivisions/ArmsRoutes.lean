module

public import CliqueSubdivisions.ArmsColor

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n D : ℕ} {V : Type}

private def Track (G : SimpleGraph (Fin n)) (A : Fin n → Prop) (x y : Fin n) :=
  ∃ (l : ℕ) (g : ℕ → Fin n), g 0 = x ∧ g l = y ∧
    (∀ t, t < l → G.Adj (g t) (g (t+1))) ∧ (∀ t, t ≤ l → A (g t)) ∧
    (∀ t u, t ≤ l → u ≤ l → g t = g u → t = u)

private lemma track_nil {G : SimpleGraph (Fin n)} {A : Fin n → Prop} {x : Fin n} (hx : A x) :
    Track G A x x :=
  ⟨0,fun _ => x,rfl,rfl,fun _ ht => by omega,fun _ _ => hx,fun _ _ _ _ _ => by omega⟩

private lemma track_step {G : SimpleGraph (Fin n)} {A : Fin n → Prop} {x y z : Fin n}
    (h : Track G A x y) (he : G.Adj y z) (hz : A z) : Track G A x z := by
  obtain ⟨l,g,hx,hy,hadj,ha,hinj⟩ := h
  by_cases hv : ∃ t ≤ l, g t = z
  · obtain ⟨t,ht,he'⟩ := hv
    exact ⟨t,g,hx,he',fun r hr => hadj r (hr.trans_le ht),fun r hr => ha r (hr.trans ht),
      fun r s hr hs => hinj r s (hr.trans ht) (hs.trans ht)⟩
  let p (t : ℕ) := if t ≤ l then g t else z
  have hlast : p (l+1) = z := by simp [p]
  have hpre (t : ℕ) (ht : t ≤ l) : p t = g t := ite_eq_left ht
  have hne (t : ℕ) (ht : t ≤ l) : p t ≠ p (l+1) :=
    fun h => hv ⟨t,ht,(hpre _ ht).symm.trans (h.trans hlast)⟩
  refine ⟨l+1,p,(hpre _ (Nat.zero_le l)).trans hx,hlast,?_,?_,?_⟩
  · intro t ht
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | ht'
    · rw [hpre _ le_rfl,hy,hlast]; exact he
    rw [hpre _ ht'.le,hpre _ ht']
    exact hadj t ht'
  · intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht'
    · rw [hlast]; exact hz
    rw [hpre _ (Nat.le_of_lt_succ ht')]
    exact ha _ (Nat.le_of_lt_succ ht')
  intro t u ht hu heq
  rcases eq_or_lt_of_le ht with rfl | ht'
  · by_contra hn
    exact hne u (by omega) heq.symm
  rcases eq_or_lt_of_le hu with rfl | hu'
  · exact (hne t (by omega) heq).elim
  rw [hpre _ (Nat.le_of_lt_succ ht'),hpre _ (Nat.le_of_lt_succ hu')] at heq
  exact hinj _ _ (by omega) (by omega) heq

private lemma track_route {G : SimpleGraph (Fin n)} {A : Fin n → Prop} {x y : Fin n}
    (h : Track G A x y) (hne : x ≠ y) :
    ∃ p : Route G x y n, ∀ v, Interior p v → v ≠ x ∧ v ≠ y ∧ A v := by
  obtain ⟨l,g,hx,hy,hadj,ha,hinj⟩ := h
  have hpos : 0 < l := by
    by_contra! hn
    exact hne (hx.symm.trans (by rw [show l = 0 by omega] at hy; exact hy))
  have hin : Function.Injective (fun t : Fin (l+1) => g t.val) :=
    fun t u he => Fin.ext (hinj _ _ (by omega) (by omega) he)
  have hbound : l ≤ n := by
    have h := Fintype.card_le_of_injective _ hin
    rw [Fintype.card_fin,Fintype.card_fin] at h
    omega
  refine ⟨⟨l,hpos,hbound,g,hx,hy,hadj,hinj⟩,?_⟩
  rintro v ⟨t,ht,ht',rfl⟩
  change t < l at ht'
  refine ⟨?_,?_,ha t ht'.le⟩
  · intro he
    exact ht.ne (hinj 0 t (by omega) ht'.le (hx.trans he.symm))
  intro he
  exact ht'.ne (hinj t l ht'.le le_rfl (he.trans hy.symm))

abbrev Arm (D : ℕ) := Fin (D+1) × Fin D

def armIndex (a : Arm D) : Fin (D+1) × ℕ := (a.1,a.2.val)

def liftLabel (ι : V → Fin n) (L : V → Option (Arm D)) :=
  Function.extend ι (fun v => (L v).map armIndex) (fun _ => none)

private lemma route_lift {G : SimpleGraph (Fin n)} {ι : V → Fin n}
    (hi : Function.Injective ι) {ρ : Fin (D+1) ↪ V} {a b : Arm D}
    (hne : a.1 ≠ b.1) (L : V → Option (Arm D))
    (hc : Cross (fun x y => G.Adj (ι x) (ι y)) (Admit L (fun c => ρ c.1) a b)
      (ρ a.1) (ρ b.1)) :
    ∃ p : Route G (ι (ρ a.1)) (ι (ρ b.1)) n, ∀ v, Interior p v →
      liftLabel ι L v = some (armIndex a) ∨ liftLabel ι L v = some (armIndex b) := by
  let x := ι (ρ a.1)
  let y := ι (ρ b.1)
  let A (v : Fin n) := v = x ∨ v = y ∨ liftLabel ι L v = some (armIndex a) ∨
    liftLabel ι L v = some (armIndex b)
  have ht : Track G A x y := by
    refine hc (fun v => Track G A x (ι v)) (track_nil (Or.inl rfl)) ?_
    intro u v hu huv hv
    refine track_step hu huv ?_
    unfold A
    rcases hv with he | he | he | he
    · exact Or.inl (congrArg _ he)
    · exact Or.inr (Or.inl (congrArg _ he))
    · exact Or.inr (Or.inr (Or.inl (by rw [liftLabel,hi.extend_apply,he];rfl)))
    exact Or.inr (Or.inr (Or.inr (by rw [liftLabel,hi.extend_apply,he];rfl)))
  obtain ⟨p,hp⟩ := track_route ht (hi.ne (ρ.injective.ne hne))
  refine ⟨p,fun v hv => ?_⟩
  obtain ⟨hx,hy,ha⟩ := hp v hv
  exact (ha.resolve_left hx).resolve_left hy

lemma labels_router {G : SimpleGraph (Fin n)} {ι : V → Fin n}
    (hi : Function.Injective ι) (ρ : Fin (D+1) ↪ V)
    (hl : Labels (fun x y => G.Adj (ι x) (ι y)) (fun a : Arm D => ρ a.1))
    (hm : ∀ d, D < d → supply G d = 0) : Nonempty (Router G (D+1) n) := by
  obtain ⟨L,hL,hc⟩ := hl
  refine ⟨⟨⟨fun i => ι (ρ i),hi.comp ρ.injective⟩,fun _ => D,?_,liftLabel ι L,?_,?_⟩⟩
  · intro i d hd
    by_contra! h
    rw [hm d h] at hd
    exact Nat.not_lt_zero _ hd
  · intro i
    by_cases hD : 0 < D
    · change liftLabel ι L (ι (ρ i)) = none
      rw [liftLabel,hi.extend_apply,hL (i,⟨0,hD⟩)]
      rfl
    change liftLabel ι L (ι (ρ i)) = none
    rw [liftLabel,hi.extend_apply]
    cases h : L (ρ i) with
    | none => rfl
    | some a => exact (hD (Nat.pos_of_ne_zero (by have := a.2.isLt; omega))).elim
  intro i j hij a b ha hb
  let x : Arm D := (i,⟨a,ha⟩)
  let y : Arm D := (j,⟨b,hb⟩)
  exact route_lift (ρ := ρ) (a := x) (b := y) hi hij L
    (hc x y (fun he => hij (congrArg Prod.fst he)))

end

end CliqueSubdivisions.Arms
