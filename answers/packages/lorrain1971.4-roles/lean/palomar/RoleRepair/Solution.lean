module

public import RoleRepair.Correct

public section
open Finset
open RoleRepair
open scoped Classical

namespace RoleRepairChallenge

theorem category {V M A B : Type} {X : Table V M} {Y : Table A B}
    {f : V → A} {g : M → B} (h : Projects X Y f g) (l : Laws X) : Laws Y := by
  exact RoleRepair.category h l

theorem canonical {V M : Type} (X : Table V M) :
    Compatible X (people X) (roles X) ∧
      ∀ P R, Compatible X P R → finer P (people X) ∧ finer R (roles X) := by
  exact RoleRepair.canonical X

theorem penalty {V M : Type} [Fintype V] [Fintype M] (X C D : Table V M)
    {R : M → M → Prop} (hr : Equivalence R) :
    dist X D R ≤ dist C D Eq + dist X C R := by
  exact RoleRepair.penalty X C D hr

theorem sound {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {P : V → V → Prop} {R : M → M → Prop} {t : ℕ}
    (h : Compatible X P R) (e : dist X D R ≤ t) :
    finer P (actorsAt D t) ∧ ∀ k, finer R (labelsAt D t k) := by
  exact RoleRepair.sound X D h e

theorem decoder {V M : Type} [Fintype V] [Fintype M] (X D : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t) :
    actorsAt D t = people X ∧
      (∀ k, labelsAt D t k = stage X k) ∧
      (fun m n => ∀ k, labelsAt D t k m n) = roles X := by
  exact RoleRepair.decoder X D g e

theorem refine {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} {P : V → V → Prop} {R : M → M → Prop}
    (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y P R) (j : dist Y D R ≤ t) :
    finer P (people X) ∧ finer R (roles X) := by
  exact RoleRepair.refine X D Y g e h j

theorem agreement {V M : Type} [Fintype V] [Fintype M] (X D Y : Table V M)
    {t b c : ℕ} (g : margin X t b c) (e : dist X D (roles X) ≤ t)
    (h : Compatible Y (people X) (roles X)) (j : dist Y D (roles X) ≤ t) :
    X.tie = Y.tie ∧ ∀ m n, lift (roles X) (X.op (m,n)) (Y.op (m,n)) := by
  exact RoleRepair.agreement X D Y g e h j

theorem quotient {V M A B : Type} {X : Table V M} {f : V → A} {g : M → B}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : Compatible X (fun x y => f x = f y) (fun m n => g m = g n)) (l : Laws X) :
    ∃ Y, Projects X Y f g ∧ Laws Y := by
  exact RoleRepair.quotient hf hg h l

end RoleRepairChallenge
