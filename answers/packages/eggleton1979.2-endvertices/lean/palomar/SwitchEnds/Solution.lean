module

public import SwitchEnds.Horizon

public section
open Finset
open SwitchEnds
open scoped Classical

namespace SwitchEndsChallenge

variable {D V : Type} {I A : Type}

theorem relabel_switch {o : D → V} {p q : D → D} (h : Iso o p q) (a b : D) :
    ∃ i j, Iso o (flipEnds p a b) (flipEnds q i j) := by
  exact SwitchEnds.relabel_switch h a b

theorem local_reach (o : D → V) {p q : D → D}
    (hp : Pairing p) (hq : Pairing q) (loc : Local p q) : Reach o p q := by
  exact SwitchEnds.local_reach o hp hq loc

theorem orbit (o : D → V) {p q : D → D} (hp : Pairing p) :
    Reach o p q ↔ ∃ r, Pairing r ∧ Local p r ∧ Iso o r q := by
  exact SwitchEnds.orbit o hp

theorem endpoint (o : D → V) {p : D → D} (hp : Pairing p) :
    (∃ q, Reach o p q ∧ Endvertex o q) ↔
      ∃ r, Pairing r ∧ Local p r ∧ Endvertex o r := by
  exact SwitchEnds.endpoint o hp

theorem signature (R : A → Rule I) (n : I → ℕ) :
    (∃! m, Neighbor R n m) ↔ ∃! v, v ∈ Effects R n := by
  exact SwitchEnds.signature R n

theorem threshold {R : A → Rule I} (h : Bounded R) (n : I → ℕ) :
    Effects R (clip 2 n) = Effects R n := by
  exact SwitchEnds.threshold h n

theorem transport {R : A → Rule I} (h : Bounded R) (w : List A)
    {n n' m : I → ℕ} {t k : ℕ} (len : w.length ≤ k)
    (eq : clip (t + 2*k) n = clip (t + 2*k) n') (r : Run R w n m) :
    ∃ m', Run R w n' m' ∧ clip t m = clip t m' := by
  exact SwitchEnds.transport h w len eq r

theorem outputs {R : A → Rule I} {w v : List A} {n m p : I → ℕ}
    (r : Run R w n m) (s : Run R v n p) : m = p ↔ net R w = net R v := by
  exact SwitchEnds.outputs r s

theorem radius {R : A → Rule I} (h : Bounded R) {n n' : I → ℕ} (k : ℕ)
    (eq : clip (2 + 2*k) n = clip (2 + 2*k) n') :
    (∃ w m, w.length ≤ k ∧ Run R w n m ∧ ∃! p, Neighbor R m p) ↔
    (∃ w m, w.length ≤ k ∧ Run R w n' m ∧ ∃! p, Neighbor R m p) := by
  exact SwitchEnds.radius h k eq

end SwitchEndsChallenge
