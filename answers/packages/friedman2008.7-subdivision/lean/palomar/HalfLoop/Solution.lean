module

public import HalfLoop.Main

public section
open Finset
open scoped Classical
open HalfLoop

namespace HalfLoopChallenge

theorem liftTurn {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (e f : E) (i j : Bool) :
    turn (lift G s h) (e,i) (f,j) ↔ turn G e f ∧ j = sheet (s e) i := by
  exact HalfLoop.liftTurn G s h e f i j

theorem liftRow {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (x : E × Bool → ℝ) (e : E) (i : Bool) :
    row (lift G s h) x (e,i) = row G (fun f => x (f, sheet (s e) i)) e := by
  exact HalfLoop.liftRow G s h x e i

theorem lifting {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e) (r : ℝ) :
    cap (lift G s h) r ↔ cap G r := by
  exact HalfLoop.lifting G s h r

theorem innerTurn {V E : Type} (G : Graph V E) (ha : admissible G)
    (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) (q : Segment G) :
    turn (unit G) ⟨e,i⟩ q ↔ q = ⟨e, ⟨i.val+1, hi⟩⟩ := by
  exact HalfLoop.innerTurn G ha e i hi q

theorem endTurn {V E : Type} (G : Graph V E) (e : E)
    (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) (f : E) (j : Fin (G.len f)) :
    turn (unit G) ⟨e,i⟩ ⟨f,j⟩ ↔ j.val = 0 ∧ turn G e f := by
  exact HalfLoop.endTurn G e i hi f j

theorem innerRow {V E : Type} [Fintype E] (G : Graph V E) (ha : admissible G)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 < G.len e) :
    row (unit G) x ⟨e,i⟩ = x ⟨e, ⟨i.val+1,hi⟩⟩ := by
  exact HalfLoop.innerRow G ha x e i hi

theorem endRow {V E : Type} [Fintype E] (G : Graph V E)
    (x : Segment G → ℝ) (e : E) (i : Fin (G.len e)) (hi : i.val + 1 = G.len e) :
    row (unit G) x ⟨e,i⟩ = row G (fun f => x (start G f)) e := by
  exact HalfLoop.endRow G x e i hi

theorem subdivision {V E : Type} [Fintype E] (G : Graph V E)
    (ha : admissible G) (r : ℝ) (hr : 0 < r) :
    cap (unit G) r ↔ cap G r := by
  exact HalfLoop.subdivision G ha r hr

theorem unlock {V E : Type} (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    admissible (lift G s h) := by
  exact HalfLoop.unlock G s h hs

theorem realization {V E : Type} [Fintype E] (G : Graph V E) (s : E → Bool)
    (h : ∀ e, s (G.rev e) = s e)
    (hs : ∀ e, G.rev e = e → 1 < G.len e → s e = true) :
    (∀ p, (model G s h).len p = 1) ∧
    (∀ r : ℝ, 0 < r → (cap (model G s h) r ↔ cap G r)) ∧
    rate (model G s h) = rate G := by
  exact HalfLoop.realization G s h hs

theorem anchored (a b c d : ℕ) (hp : a = b + c) (hs : b^2 + c^2 ≤ d) :
    a^2 ≤ 2*d := by
  exact HalfLoop.anchored a b c d hp hs

theorem cubicNorm (x y z : ℂ) :
    ‖y+z‖^2 + ‖x+z‖^2 + ‖x+y‖^2 =
    ‖x‖^2 + ‖y‖^2 + ‖z‖^2 + ‖x+y+z‖^2 := by
  exact HalfLoop.cubicNorm x y z

theorem rootTest (x y z u v w : ℂ) (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1)
    (hx : u*x = y+z) (hy : v*y = x+z) (hz : w*z = x+y) : False := by
  exact HalfLoop.rootTest x y z u v w hne hu hv hw hx hy hz

theorem lowMul (P R : Polynomial ℤ) (b : ℕ) (hp : low P b) (k : ℕ) (hk : k ≤ b) :
    (P*R).coeff k = R.coeff k := by
  exact HalfLoop.lowMul P R b hp k hk

theorem rigidity (P Q : Polynomial ℤ) (L : ℕ) (hL : 1 ≤ L)
    (hp : low P (L+1)) (hq : negative Q) (hp' : P.leadingCoeff = -2)
    (hq' : Q.leadingCoeff = -2) (hd : Q.natDegree ≤ P.natDegree + L)
    (hdiv : P ∣ (1 + Polynomial.X) * Q) : Q = P := by
  exact HalfLoop.rigidity P Q L hL hp hq hp' hq' hd hdiv

theorem powers (L n w e b : ℕ) (hn : L+5 ≤ n) (he : 2*e < b*(2*n-1))
    (hw : w^(2*n-1) ≤ 3^(2*e)) : w < 3^b := by
  exact HalfLoop.powers L n w e b hn he hw

theorem sizes (L n m : ℕ) (hn : L+5 ≤ n) (hm : m = 2*n+1) :
    2*(m+L) < 3*(2*n-1) ∧ 2*(2*m+L) < 5*(2*n-1) ∧
    2*(m+L) ≤ 4*n+2*L+2 := by
  exact HalfLoop.sizes L n m hn hm

theorem passage (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 1 - a*b - a*x - b*x - 2*a*b*x = 0)
    (hy : 1 - a*b - a*y - b*y - 2*a*b*y = 0) : x = y := by
  exact HalfLoop.passage a b x y ha hb hx hy

theorem forced (a b c d T L p m e : ℕ)
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d)
    (hl : Even L) (ht : T + L = 2*p)
    (hm : a+b+2 = 2*m) (he : 2*e = 2*p+c+d+2)
    (h : ([c,d,T] : List ℕ).Perm [a,b,L]) :
    T = L ∧ p = L ∧ e = m + L ∧ (c = a ∧ d = b ∨ c = b ∧ d = a) := by
  exact HalfLoop.forced a b c d T L p m e ha hb hc hd hl ht hm he h

end HalfLoopChallenge
