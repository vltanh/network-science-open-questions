module

public import SnowballReplay.Inversion

public section

open Finset SnowballReplay

namespace SnowballReplayChallenge

variable {g g' : Rows} {V S C B A J : People} {s m h k n : ℕ} {p a : ℝ}

theorem observable (hrows : ∀ x ∈ reach g h S, g x = g' x) (s m : ℕ) :
    found g s m h S = found g' s m h S ∧
    covered g s m h S = covered g' s m h S := by
  exact SnowballReplay.observable hrows s m

theorem erasure (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hS : S ⊆ V) :
    C ∈ covered g s m h S ↔
      C ∈ targets g s m V ∧ C ⊆ reach g h (S \ C) := by
  exact SnowballReplay.erasure hs ht hV hS

theorem joint (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hB : B ⊆ outside (targets g s m V) V) (p : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    avg p (members (targets g s m V)) (fun I =>
      f (z g s m h (B ∪ I)) (need g s m h (B ∪ I)) (both g s m h (B ∪ I))) =
    binomial (hitChance p m) ((targets g s m V).card - z g s m h B)
      (fun i => binomial (hitChance p m) (z g s m h B) (f (z g s m h B) i)) := by
  exact SnowballReplay.joint hs ht hV hB p f

theorem baseline (ht : s ≤ h) (hV : Closed g V) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (simplified g s m h p) = (targets g s m V).card ∧
    variance p V (simplified g s m h p) =
      (1-hitChance p m)/hitChance p m * (targets g s m V).card := by
  exact SnowballReplay.baseline ht hV hp hp' hm

theorem exact_variance (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (estimate g s m h p) = (targets g s m V).card ∧
    variance p V (estimate g s m h p) =
      (1-hitChance p m)/hitChance p m *
        ((targets g s m V).card - avg p V (fun S => (z g s m h S : ℝ))) := by
  exact SnowballReplay.exact_variance hs ht hV hp hp' hm

theorem expected_missed (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (p : ℝ) (m : ℕ) :
    avg p V (missed g s m h) =
      (1-hitChance p m) * avg p V (fun S => (z g s m h S : ℝ)) := by
  exact SnowballReplay.expected_missed hs ht hV p m

theorem strict (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (estimate g s m h p) < variance p V (simplified g s m h p) ↔
      ∃ C ∈ targets g s m V, C ⊆ reach g h (V \ C) := by
  exact SnowballReplay.strict hs ht hV hp hp' hm

theorem diagnostics (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    avg p V (fun S => (1-hitChance p m)/(hitChance p m)^2 * need g s m h S) =
      variance p V (estimate g s m h p) ∧
    avg p V (fun S => (1-hitChance p m)/hitChance p m * z g s m h S) =
      variance p V (simplified g s m h p) - variance p V (estimate g s m h p) := by
  exact SnowballReplay.diagnostics hs ht hV hp hp' hm

theorem goodman (hs : 0 < s) (hk : 0 < k) (hV : Lists g V k)
    (hp : 0 < p) (hp' : p < 1) :
    avg p V (estimate g s (s+k) s p) = (targets g s (s+k) V).card ∧
    variance p V (simplified g s (s+k) s p) - variance p V (estimate g s (s+k) s p) =
      avg p V (missed g s (s+k) s) / (1-(1-p)^(s+k)) := by
  exact SnowballReplay.goodman hs hk hV hp hp'

theorem no_coverage (ha : 0 < a) (f : ℕ → ℝ)
    (he : ∀ n, 0 < n → binomial a n f = n) (x : ℕ) :
    f x = x / a + (-(1-a)/a)^x * f 0 := by
  exact SnowballReplay.no_coverage ha f he x

theorem count_inversion (ha : 0 < a) (ha' : a < 1) (J : ℕ → ℕ → ℝ)
    (h₀ : ∀ x, J x 0 = 0) (z : ℕ)
    (he : ∀ r ≤ z, 0 < r → ∀ n, countMean a n r J = 0) (x : ℕ) : J x z = 0 := by
  exact SnowballReplay.count_inversion ha ha' J h₀ z he x

theorem marked_inversion (ha : 0 < a) (f : ℕ → ℝ) (z : ℕ)
    (he : ∀ n, binomial a n f = (z : ℝ) + n) (x : ℕ) :
    f x = z + x / a := by
  exact SnowballReplay.marked_inversion ha f z he x

theorem same_file (hrows : ∀ x ∈ A, g x = g' x) (s m h : ℕ) (p : ℝ) :
    project g h p (estimate g s m h p) A =
      project g' h p (estimate g' s m h p) A := by
  exact SnowballReplay.same_file hrows s m h p

theorem same_average (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V) (hA : A ⊆ V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    project g h p (simplified g s m h p) A = project g h p (estimate g s m h p) A := by
  exact SnowballReplay.same_average hs ht hV hA hp hp' hm

theorem project_formula (g : Rows) (s m h : ℕ) (hp : 0 < p) (hp' : p < 1) (hm : 0 < m)
    (A : People) (hF : (fibre g h A).Nonempty) :
    project g h p (estimate g s m h p) A =
      ((targets g s m A).card - (1-hitChance p m) *
        project g h p (fun S => (z g s m h S : ℝ)) A) / hitChance p m := by
  exact SnowballReplay.project_formula g s m h hp hp' hm A hF

theorem average_gain (hs : 0 < s) (ht : s ≤ h) (hV : Closed g V)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) :
    variance p V (simplified g s m h p) -
      variance p V (fun S => project g h p (estimate g s m h p) (reach g h S)) =
    avg p V (missed g s m h) / hitChance p m +
      ((1-hitChance p m)/hitChance p m)^2 * avg p V
        (fun S => (z g s m h S -
          project g h p (fun I => (z g s m h I : ℝ)) (reach g h S))^2) := by
  exact SnowballReplay.average_gain hs ht hV hp hp' hm

theorem closure_mean (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card)
    (hS : S ⊆ V) :
    project g n p f (reach g n S) = estimate g s m n p S := by
  exact SnowballReplay.closure_mean hV hs ht hn hp hp' hm f hu hS

theorem closure_variance (hV : Closed g V) (hs : 0 < s) (ht : s ≤ n) (hn : V.card ≤ n)
    (hp : 0 < p) (hp' : p < 1) (hm : 0 < m) (f : People → ℝ)
    (hu : ∀ I ⊆ V, Closed g I → avg p I f = (targets g s m I).card) :
    variance p V f = (1-hitChance p m)/hitChance p m *
      ((targets g s m V).card - avg p V (fun S => (z g s m n S : ℝ))) +
        avg p V (fun S => (f S - estimate g s m n p S)^2) := by
  exact SnowballReplay.closure_variance hV hs ht hn hp hp' hm f hu

end SnowballReplayChallenge
