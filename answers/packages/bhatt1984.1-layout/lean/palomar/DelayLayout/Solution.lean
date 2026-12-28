module

public import DelayLayout.Obstruction

public section
open Finset
open scoped Classical
open DelayLayout

namespace DelayLayoutChallenge

theorem telescope {X : Type} [Fintype X] (p : Profile X) (P : ℕ) :
    ∑ k ∈ range P, ∑ x, contrast p k x = 4 * (energy p 0 - energy p P) := by
  exact DelayLayout.telescope p P

theorem budget {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (P : ℕ) :
    ∑ x ∈ F, ∑ k ∈ range P, score b x k ≤
      4 * (Fintype.card X : ℝ) * ∑ i, b.weight i := by
  exact DelayLayout.budget b F P

theorem chord (a b c : ℝ) :
    ∑ i : Fin 4, (halves (b-a) (c-b) i - (c-a)/2)^2 = 4 * (b - (a+c)/2)^2 := by
  exact DelayLayout.chord a b c

theorem fit {a b c d m e : ℝ} (h₁ : |m - (a+d)/2| ≤ e)
    (h₂ : |m - (b+c)/2| ≤ e) :
    ∃ v w : ℝ, |a - (m-v-w)| ≤ e ∧ |b - (m+v-w)| ≤ e ∧
      |c - (m-v+w)| ≤ e ∧ |d - (m+v+w)| ≤ e := by
  exact DelayLayout.fit h₁ h₂

theorem midpoint {a b c A C e t : ℝ} (ha : |a-A| ≤ e) (hc : |c-C| ≤ e)
    (hb : |b-(a+c)/2| ≤ t) : |b-(A+C)/2| ≤ e+t := by
  exact DelayLayout.midpoint ha hc hb

theorem crossing {Y : Type} (lo hi owner : Finset Y)
    (hcount : (lo ∪ hi).card + 1 < lo.card + hi.card) (hone : owner.card ≤ 1)
    (x y : Y → ℝ → ℝ) {a r : ℝ} (hr : 5*a < r)
    (hc : ∀ i ∈ lo ∩ hi, ContinuousOn (y i) (Set.Icc 0 1))
    (hends : ∀ i ∈ lo ∩ hi, y i 0 < 0 ∧ 0 < y i 1)
    (hstart : ∀ i ∈ lo ∩ hi, |x i 0| ≤ 2*a)
    (htravel : ∀ i ∈ lo ∩ hi, ∀ t ∈ Set.Icc (0 : ℝ) 1, |x i t - x i 0| ≤ 3*a) :
    ∃ i ∈ lo ∩ hi, i ∉ owner ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, |x i t| < r ∧ y i t = 0 := by
  exact DelayLayout.crossing lo hi owner hcount hone x y hr hc hends hstart htravel

theorem passage {r : Journey} {L k : ℕ} (ha : first r k)
    (hb : first r (k+1)) (ht : r.t (k+1) ≤ r.t k + L) : jump r L k := by
  exact DelayLayout.passage ha hb ht

theorem excursion {J : ℕ} {M c : ℝ} (hm : 0 < M) (h : rough J M c) :
    1 ≤ 512 * M^2 * ((J : ℝ)+1) * c := by
  exact DelayLayout.excursion hm h

theorem obstruction {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J : ℕ} {M : ℝ} (hm : 0 < M)
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, 2 * (r x).t P ≤ (L+1)*P)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (P : ℝ) * F.card ≤ 4096 * (Fintype.card X : ℝ) * (∑ i, b.weight i) *
      M^2 * ((J : ℝ)+1) := by
  exact DelayLayout.obstruction b F r hm ht hs hd

theorem squareBound {X I : Type} [Fintype X] [Fintype I] (b : Tests X I)
    (F : Finset X) (r : X → Journey) {P L J p H : ℕ} {M : ℝ} (hm : 0 < M)
    (hj : 1 ≤ J) (hp : p ≤ 2 * P) (hl : 4 * H ≤ L * p)
    (hf : 0 < F.card) (hx : Fintype.card X ≤ 32 * F.card)
    (hw : ∑ i, b.weight i ≤ 13 * (J : ℝ))
    (ht : ∀ x ∈ F, ∀ k ≤ P, first (r x) k)
    (hs : ∀ x ∈ F, (r x).t P ≤ H)
    (hd : ∀ x ∈ F, ∀ k < P, jump (r x) L k → rough J M (score b x k)) :
    (p : ℝ) ≤ 2^23 * M^2 * (J : ℝ)^2 := by
  exact DelayLayout.squareBound b F r hm hj hp hl hf hx hw ht hs hd

theorem slopes {X : Type} [AddCommGroup X] (f : X → ℝ) (v : X)
    (hb : ∀ x, |f (x+v) - f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x = (f (x + (2^k : ℕ) • v) - f x) / 2^k) ∧
      ∀ k x, (2^k : ℝ)^2 * contrast p k x =
        4 * (f (x + (2^k : ℕ) • v) - (f x + f (x + (2^(k+1) : ℕ) • v))/2)^2 := by
  exact DelayLayout.slopes f v hb

theorem squares {X : Type} [AddCommGroup X] (f : X → ℝ) (v w : X)
    (hb : ∀ x, |f x| ≤ 1) :
    ∃ p : Profile X, (∀ k x, p.u k x =
      (∑ i ∈ range (2^k), ∑ j ∈ range (2^k), f (x + i • v + j • w)) / 4^k) ∧
      ∀ k a, p.move k a = Equiv.addRight ((2^k : ℕ) • corner v w a) := by
  exact DelayLayout.squares f v w hb

end DelayLayoutChallenge
