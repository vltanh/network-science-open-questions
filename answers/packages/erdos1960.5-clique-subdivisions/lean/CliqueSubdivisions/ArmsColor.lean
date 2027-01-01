module

public import CliqueSubdivisions.ArmsChain
public import CliqueSubdivisions.ArmsInitial

@[expose] public section

namespace CliqueSubdivisions.Arms

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {I V α : Type} {P τ : I → I} {f : I → V} {v w z : V}
variable {root : α → I} {L : V → Option α} {a b : α}

/-- Slots at a degree-two vertex are joined by an involution. -/
structure Seam (τ : I → I) (f : I → V) : Prop where
  back : Function.Involutive τ
  same : ∀ i, f (τ i) = f i
  low : ∀ i, τ i ≠ i → ∀ j, f j = f i → j = i ∨ j = τ i

lemma Seam.agree (h : Seam τ f) {i j : I} (hi : τ i ≠ i) (he : f j = f i) : τ j ≠ j := by
  rcases h.low i hi j he with rfl | rfl
  · exact hi
  rw [h.back]
  exact hi.symm

def tag (L : V → Option α) (f : I → V) (root : α → I) (i : I) :=
  if h : ∃ a, root a = i then some h.choose else L (f i)

lemma tag_root (L : V → Option α) (f : I → V) (hr : Function.Injective root) (a : α) :
    tag L f root (root a) = some a := by
  have h : ∃ b, root b = root a := ⟨a,rfl⟩
  rw [tag,dite_eq_left h,hr h.choose_spec]

lemma tag_label {i : I} (hL : ∀ a, L (f (root a)) = none) (hi : L (f i) = some a) :
    tag L f root i = some a := by
  have he : ¬ ∃ b, root b = i := by
    rintro ⟨b,rfl⟩
    rw [hL] at hi
    contradiction
  rw [tag,dite_eq_right he,hi]

def Own (P τ : I → I) (f : I → V) (t : I → Option α) (v : V) (a : α) :=
  ∃ i j, f i = v ∧ τ i ≠ i ∧ Reaches P τ i j ∧ t j = some a

/-- A vertex inside a suppressed chain takes one active endpoint's label. -/
def extendLabel (P τ : I → I) (f : I → V) (t : I → Option α) (L : V → Option α)
    (v : V) : Option α :=
  if h : ∃ a, Own P τ f t v a then some h.choose else L v

lemma extend_branch (h : Seam τ f) {i : I} (hi : τ i = i)
    (P : I → I) (t : I → Option α) (L : V → Option α) :
    extendLabel P τ f t L (f i) = L (f i) := by
  apply dite_eq_right
  rintro ⟨_,j,_,he,hj,_⟩
  exact h.agree hj he.symm hi

lemma extend_low (h : Seam τ f) {i j k : I} (hi : τ i ≠ i)
    {t : I → Option α} (hx : Reaches P τ i j) (hy : Reaches P τ (τ i) k)
    (ha : t j = some a) (hb : t k = some b) (L : V → Option α) :
    extendLabel P τ f t L (f i) = some a ∨ extendLabel P τ f t L (f i) = some b := by
  have he : ∃ c, Own P τ f t (f i) c := ⟨a,i,j,rfl,hi,hx,ha⟩
  rw [extendLabel,dite_eq_left he]
  obtain ⟨u,v,hf,_,hv,ht⟩ := he.choose_spec
  rcases h.low i hi u hf with rfl | rfl
  · exact Or.inl (ht.symm.trans ((congrArg t (hv.unique hx)).trans ha))
  exact Or.inr (ht.symm.trans ((congrArg t (hv.unique hy)).trans hb))

def Cross (G : V → V → Prop) (A : V → Prop) (v w : V) :=
  ∀ T : V → Prop, T v → (∀ x y, T x → G x y → A y → T y) → T w

def Link (G : V → V → Prop) (A : V → Prop) (v w : V) := Cross G A v w ∧ Cross G A w v

variable {G : V → V → Prop} {A : V → Prop}

lemma Link.refl (G : V → V → Prop) (A : V → Prop) (v : V) : Link G A v v :=
  ⟨fun _ h _ => h, fun _ h _ => h⟩

lemma Link.trans (h : Link G A v w) (h' : Link G A w z) : Link G A v z :=
  ⟨fun T hv ht => h'.1 T (h.1 T hv ht) ht,fun T hz ht => h.2 T (h'.2 T hz ht) ht⟩

lemma Link.symm (h : Link G A v w) : Link G A w v := ⟨h.2,h.1⟩

lemma link_edge (hp : Function.Involutive P) (hedge : ∀ i, G (f i) (f (P i)))
    (i : I) (hi : A (f i)) (hj : A (f (P i))) : Link G A (f i) (f (P i)) := by
  have hr := hedge (P i)
  rw [hp] at hr
  exact ⟨fun _ hx ht => ht _ _ hx (hedge i) hj, fun _ hx ht => ht _ _ hx hr hi⟩

private lemma along_chain (h : Seam τ f) (hp : Function.Involutive P)
    (hedge : ∀ i, G (f i) (f (P i))) {t : I → Option α} {x y : I}
    (hx : t x = some a) (hy : t y = some b) (hτ : τ y = y)
    (hcol : ∀ v, (extendLabel P τ f t L v = some a ∨ extendLabel P τ f t L v = some b) → A v)
    (hend : A (f y)) {i : I} {n : ℕ} (hc : Chain P τ n i y)
    (hprev : Reaches P τ (P i) x) (hi : A (f i)) : Link G A (f i) (f y) := by
  induction hc with
  | edge i => exact link_edge hp hedge i hi hend
  | @cons n i y hne hs ih =>
    have ha := hcol (f (P i)) (extend_low h hne hprev ⟨hτ,n,hs⟩ hx hy L)
    have h₁ := link_edge hp hedge i hi ha
    have h₂ : Reaches P τ (P (τ (P i))) x := by
      obtain ⟨hx',k,hk⟩ := hprev
      refine ⟨hx',k+1,.cons ?_ ?_⟩
      · rw [hp,h.back]; exact hne.symm
      rw [hp,h.back]
      exact hk
    have h₃ := ih hy hτ hend h₂ (by rw [h.same]; exact ha)
    rw [h.same] at h₃
    exact h₁.trans h₃

lemma link_terminal [Finite I] (h : Seam τ f) (hp : Function.Involutive P)
    (hedge : ∀ i, G (f i) (f (P i))) {t : I → Option α} {i : I}
    (hi : τ i = i) (hx : t i = some a) (hy : t (terminal P τ i) = some b)
    (hcol : ∀ v, (extendLabel P τ f t L v = some a ∨ extendLabel P τ f t L v = some b) → A v)
    (hstart : A (f i)) (hend : A (f (terminal P τ i))) :
    Link G A (f i) (f (terminal P τ i)) := by
  obtain ⟨hy',_,hc⟩ := terminal_spec hp h.back hi
  exact along_chain h hp hedge hx hy hy' hcol hend hc
    ⟨hi,0,by simpa only [hp i] using (Chain.edge (τ := τ) (P := P) (P i))⟩ hstart

def Admit (L : V → Option α) (ρ : α → V) (a b : α) (v : V) :=
  v = ρ a ∨ v = ρ b ∨ L v = some a ∨ L v = some b

def Labels (G : V → V → Prop) (ρ : α → V) :=
  ∃ L : V → Option α, (∀ a, L (ρ a) = none) ∧
    ∀ a b, a ≠ b → Cross G (Admit L ρ a b) (ρ a) (ρ b)

private lemma trace_link [Finite I] (h : Seam τ f) (hp : Function.Involutive P)
    (hedge : ∀ i, G (f i) (f (P i))) (hr : Function.Injective root)
    (hr' : ∀ a, τ (root a) = root a) (hL : ∀ a, L (f (root a)) = none)
    (ha : A (f (root a))) (hcol : ∀ v,
      extendLabel P τ f (tag L f root) L v = some a → A v)
    {i : I} (hi : Trace f root (terminal P τ) L a i) :
    τ i = i ∧ tag L f root i = some a ∧ A (f i) ∧ Link G A (f (root a)) (f i) := by
  induction hi with
  | start => exact ⟨hr' _,tag_root _ _ hr _,ha,Link.refl _ _ _⟩
  | @next i j _ he hj ih =>
    obtain ⟨hτ,hx,hx',hl⟩ := ih
    have hτ' := (terminal_spec hp h.back hτ).1
    have htag := tag_label hL he
    have hy := hcol _ ((extend_branch h hτ' _ _ _).trans he)
    have hp' := link_terminal h hp hedge hτ hx htag
      (fun v hv => hcol v (or_self_iff.mp hv)) hx' hy
    refine ⟨?_,tag_label hL (by rw [hj];exact he),?_,?_⟩
    · by_contra hn
      exact h.agree hn hj.symm hτ'
    · rw [hj]; exact hy
    rw [hj]
    exact hl.trans hp'

lemma routed_labels [Finite I] (h : Seam τ f) (hp : Function.Involutive P)
    (hedge : ∀ i, G (f i) (f (P i))) (hr : Function.Injective root)
    (hr' : ∀ a, τ (root a) = root a)
    (hroute : Routed f root (terminal P τ)) : Labels G (f ∘ root) := by
  obtain ⟨L,hL,hs⟩ := hroute
  let L' := extendLabel P τ f (tag L f root) L
  refine ⟨L',fun a => (extend_branch h (hr' a) _ _ _).trans (hL a),?_⟩
  intro a b hab
  obtain ⟨i,hi,hj⟩ := hs a b hab
  let A := Admit L' (f ∘ root) a b
  obtain ⟨hτ,hx,hx',ha⟩ := trace_link (A := A) h hp hedge hr hr' hL
    (Or.inl rfl) (fun _ hv => Or.inr (Or.inr (Or.inl hv))) hi
  obtain ⟨_,hy,hy',hb⟩ := trace_link (A := A) h hp hedge hr hr' hL
    (Or.inr (Or.inl rfl)) (fun _ hv => Or.inr (Or.inr (Or.inr hv))) hj
  have hl := link_terminal (A := A) h hp hedge hτ hx hy
    (fun _ hv => Or.inr (Or.inr hv)) hx' hy'
  exact ((ha.trans hl).trans hb.symm).1

end

end CliqueSubdivisions.Arms
