module

public import DirectedKernels.Three

public section

open DirectedKernels DirectedKernels.Point DirectedKernels.Three

namespace DirectedKernelsChallenge

section
variable {V E : Type*} {K : Heart V E} {w w' : E → ℕ}
  {x y : Point V E} {u v : V} {a b d N r n s : ℕ} {l : List E} {F : Finset E}

theorem decompose (h : Walk K w x y a) :
    Direct x y a ∨ ∃ l, Route K (depart K x) l (entry K y) ∧
      a = remaining w x + cost w l + offset y := by
  exact DirectedKernels.decompose h

theorem simplify (w : E → ℕ) (h : Route K u l v) :
    ∃ m, Route K u m v ∧ (u :: m.map K.head).Nodup ∧ cost w m ≤ cost w l := by
  exact DirectedKernels.simplify w h

theorem cap_legal (hs : 1 ≤ s) (hw : Legal K w) : Legal K (cap s w) := by
  exact DirectedKernels.cap_legal hs hw

section
variable [DecidableEq E]

theorem metric (hw : ∀ e, 0 < w e) :
    Allows K w d N ↔ Tests K w d N := by
  exact DirectedKernels.metric hw

theorem capped_sum (hw : ∀ e, 0 < w e) (C : Finset E) (hc : 2 * r ≤ 2 * C.card + b)
    (hs : r + s ≤ (∑ e ∈ C, w e) + b) : r + s ≤ (∑ e ∈ C, cap s w e) + b := by
  exact DirectedKernels.capped_sum hw C hc hs

end

variable [Fintype V] [Fintype E]

theorem parameters (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : total w = order K w + r := by
  exact DirectedKernels.parameters hsize hw

theorem heart_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) : Fintype.card V ≤ 2 * r ∧ Fintype.card E ≤ 3 * r := by
  exact DirectedKernels.heart_size hsize h

theorem cap_size [DecidableEq V] (hsize : Fintype.card E = Fintype.card V + r)
    (h : Reduced K) (s : ℕ) (w : E → ℕ) : total (cap s w) ≤ 3 * r * (s + 1) := by
  exact DirectedKernels.cap_size hsize h s w

variable [DecidableEq E]

theorem omitted (hsize : Fintype.card E = Fintype.card V + r)
    (h : Route K u l v) (hs : (u :: l.map K.head).Nodup)
    (hf : Forced K u v F) (hb : 2 * F.card ≤ b + 2) :
    let C := (l.toFinset ∪ F)ᶜ
    2 * r ≤ 2 * C.card + b ∧
    ∀ w : E → ℕ, cost w l + (∑ e ∈ F, w e) + (∑ e ∈ C, w e) = total w := by
  exact DirectedKernels.omitted hsize h hs hf hb

theorem monotone (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hle : ∀ e, w e ≤ w' e) (hi : ∀ e, w e = 1 → w' e = 1)
    (h : Threshold K w r s) : Threshold K w' r s := by
  exact DirectedKernels.monotone hsize hw hle hi h

theorem truncation (hs : 1 ≤ s) (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) : Threshold K w r s ↔ Threshold K (cap s w) r s := by
  exact DirectedKernels.truncation hs hsize hw

theorem long_bound (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (ha : 2 ≤ a) (hw : ∀ e, a ≤ w e) :
    Allows K w ((r - 1) * a + 2) (total w) := by
  exact DirectedKernels.long_bound hr hsize h ha hw

theorem all_long (hr : 1 ≤ r) (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 2 ≤ w e) : Threshold K w r r := by
  exact DirectedKernels.all_long hr hsize h hw

theorem failure (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) (hn : ¬ Threshold K w r s) :
    ∃ (C : Finset E) (b : ℕ), 2 * r ≤ 2 * C.card + b ∧ b ≤ 2 ∧
      (∑ e ∈ C, w e) + b < r + s := by
  exact DirectedKernels.failure hsize h hw hn

theorem ceiling (hsize : Fintype.card E = Fintype.card V + r)
    (h : Strong K) (hw : ∀ e, 0 < w e) : Threshold K w r 0 := by
  exact DirectedKernels.ceiling hsize h hw

theorem classification (hs : 1 ≤ s)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ↔ Tests K (cap s w) (r + s) (total (cap s w)) := by
  exact DirectedKernels.classification hs hsize hw hm

theorem exact_classification (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r)
    (hw : ∀ e, 0 < w e) (hm : order K w = n + s) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      Tests K (cap s w) (r + s) (total (cap s w)) ∧
      ¬ Tests K (cap (s + 1) w) (r + (s + 1)) (total (cap (s + 1) w)) := by
  exact DirectedKernels.exact_classification hs hn hsize hw hm

theorem exact_ceiling (hn : 1 ≤ n)
    (hsize : Fintype.card E = Fintype.card V + r) (h : Strong K)
    (hw : ∀ e, 0 < w e) (hm : order K w = n) :
    Allows K w 0 n ∧ ¬ Allows K w 0 (n - 1) ↔
      ¬ Tests K (cap 1 w) (r + 1) (total (cap 1 w)) := by
  exact DirectedKernels.exact_ceiling hn hsize h hw hm

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → Finset V} {x : V}

theorem three_neighbors (h : Within G) (hs : size G + 4 ≤ 2 * Fintype.card V)
    (ha : 2 ≤ (centers G).card) (hx : x ∈ centers G) : 3 ≤ (G x ∩ high G).card := by
  exact DirectedKernels.Three.three_neighbors h hs ha hx

theorem rectangle (h : Within G) :
    (centers (rev G)).card * (centers G).card ≤
      arcs G (centers G) (centers (rev G)) +
        (centers G ∩ centers (rev G)).card + arcs G (low G) (low (rev G)) := by
  exact DirectedKernels.Three.rectangle h

theorem lower (h : Within G) : 2 * Fintype.card V ≤ size G + 3 := by
  exact DirectedKernels.Three.lower h

end

end DirectedKernelsChallenge
