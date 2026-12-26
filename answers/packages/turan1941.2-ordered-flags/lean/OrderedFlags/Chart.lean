module

public import OrderedFlags.Distinct

@[expose] public section

namespace OrderedFlags

open Finset
open Module
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

private def normalize (x : V) (a : Dual F V) : Dual F V := (a x)⁻¹ • a

private lemma normalize_eq {x : V} {a : Dual F V} (hx : a x ≠ 0) :
    normalize x a x = 1 := by
  simp [normalize,hx]

private def chartPt {x : V} {h : Dual F V} (hx : h x = 1) (b : V) (hb : h b ≠ 0) :
    ↥(LinearMap.ker h) :=
  ⟨x - (h b)⁻¹ • b, by
    rw [LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,inv_mul_cancel₀ hb,sub_self]⟩

private lemma chart_eval {x : V} {h : Dual F V} (hx : h x = 1) {b : V} (hb : h b ≠ 0)
    {a : Dual F V} (ha : a x ≠ 0) :
    (normalize x a).domRestrict (LinearMap.ker h) (chartPt hx b hb) = 1 ↔ a b = 0 := by
  change normalize x a (x - (h b)⁻¹ • b) = 1 ↔ _
  rw [map_sub,map_smul,normalize_eq ha,smul_eq_mul,show (normalize x a) b =
    (a x)⁻¹ * a b from rfl]
  simp [hb,ha]

private def chart {x : V} {h : Dual F V} (hx : h x = 1) (b : V) (a : Dual F V)
    (hb : h b ≠ 0) (ha : a x ≠ 0) (hi : a b = 0) : Flag F ↥(LinearMap.ker h) :=
  ⟨(chartPt hx b hb, (normalize x a).domRestrict (LinearMap.ker h)),
    (chart_eval hx hb ha).mpr hi⟩

private lemma chart_match {x : V} {h : Dual F V} (hx : h x = 1)
    {b b' : V} {a a' : Dual F V} {hb : h b ≠ 0} {ha : a x ≠ 0} {hi : a b = 0}
    {hb' : h b' ≠ 0} {ha' : a' x ≠ 0} {hi' : a' b' = 0}
    (he : chart hx b a hb ha hi = chart hx b' a' hb' ha' hi') :
    ∃ c d : F, b = c • b' ∧ a = d • a' := by
  have hb₀ : x - (h b)⁻¹ • b = x - (h b')⁻¹ • b' := congrArg (fun z => z.val.1.val) he
  have ha₀ : normalize x a = normalize x a' := by
    have hat (y : ↥(LinearMap.ker h)) :
        normalize x a y.val = normalize x a' y.val := congrArg (fun z => z.val.2 y) he
    ext v
    let y : ↥(LinearMap.ker h) := ⟨v - (h v) • x, by
      rw [LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]⟩
    have hey : normalize x a (v - h v • x) = normalize x a' (v - h v • x) := hat y
    rw [map_sub,map_sub,map_smul,map_smul,normalize_eq ha,normalize_eq ha'] at hey
    exact sub_left_inj.mp hey
  refine ⟨h b * (h b')⁻¹,a x * (a' x)⁻¹,?_,?_⟩
  · rw [mul_smul,← sub_right_inj.mp hb₀,smul_inv_smul₀ hb]
  · unfold normalize at ha₀
    rw [mul_smul,← ha₀,smul_inv_smul₀ ha]

variable [FiniteDimensional F V] {D n : ℕ}

lemma hyperplane_rank (hD : finrank F V = D+1) {h : Dual F V} (hne : h ≠ 0) :
    finrank F (LinearMap.ker h) = D := by
  have hdim := h.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne), finrank_top,
    finrank_self,hD] at hdim
  omega

variable [Fintype F] [Fintype V] {q : ℕ}

lemma kept_count (hq : Fintype.card F = q) (hD : finrank F V = D+1) (hD2 : 2 ≤ D)
    (b : Fin n → V) (a : Fin n → Dual F V) (h : ∀ i, a i (b i) = 0)
    (hd : ∀ i j, ∀ c d : F, b i = c • b j → a i = d • a j → i = j)
    (hc : ∀ i j, i < j → a i (b j) = 0 → a j (b i) = 0)
    {x : V} {u : Dual F V} (hx : u x = 1)
    (E : Finset (Fin n)) (he : ∀ i ∈ E, a i x ≠ 0 ∧ u (b i) ≠ 0) :
    18 * #E ≤ (65 * D - 94) * q ^ D := by
  let e := E.orderEmbOfFin rfl
  have hk (i) := he (e i) (E.orderEmbOfFin_mem rfl _)
  let f (i) := chart hx (b (e i)) (a (e i)) (hk i).2 (hk i).1 (h _)
  have hf : Function.Injective f := by
    intro i j hij
    obtain ⟨c,d,hb,ha⟩ := chart_match hx hij
    exact e.injective (hd _ _ c d hb ha)
  have hcf : Consistent f := by
    rintro i j hij ⟨hl,hr⟩
    apply hr
    exact (chart_eval hx (hk i).2 (hk j).1).mpr
      (hc (e i) (e j) (e.strictMono hij) ((chart_eval hx (hk j).2 (hk i).1).mp hl))
  have hu : u ≠ 0 := by intro hz; simp [hz] at hx
  exact distinct_bound hq (hyperplane_rank hD hu) hD2 f hf hcf

end
end OrderedFlags
