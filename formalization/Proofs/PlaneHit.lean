module

public import Statement
public import Proofs.PlaneCone

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Earliest contact with a prescribed level -/

theorem first_equality {f : ℝ → ℝ} {a b δ : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a < δ) (hb : δ ≤ f b) :
    ∃ x ∈ Ioc a b, f x = δ ∧ ∀ t ∈ Ico a x, f t < δ := by
  let S := Icc a b ∩ f ⁻¹' {δ}
  have cl : IsClosed S := by
    have H := isClosed_Icc.isClosedMap_subtype_val _
      ((isClosed_singleton (X := ℝ) (x := δ)).preimage hc.domRestrict)
    exact (show S = Subtype.val '' (((Icc a b).domRestrict f) ⁻¹' {δ}) by
      ext x
      exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩) ▸ H
  obtain ⟨y,hy,fy⟩ := intermediate_value_Icc hab hc (show δ ∈ Icc (f a) (f b) from ⟨ha.le,hb⟩)
  obtain ⟨x,⟨⟨hx,fx⟩,hm⟩⟩ := (isCompact_Icc.of_isClosed_subset cl inter_subset_left).exists_isLeast
    ⟨y,hy,fy⟩
  change f x = δ at fx
  have ax : a < x := hx.1.lt_of_ne (by intro eq; subst x; exact ha.ne fx)
  refine ⟨x,⟨ax,hx.2⟩,fx,fun t ht => ?_⟩
  by_contra! h
  obtain ⟨u,hu,fu⟩ := intermediate_value_Icc ht.1
    (hc.mono (Icc_subset_Icc_right (ht.2.le.trans hx.2))) (show δ ∈ Icc (f a) (f t) from ⟨ha.le,h⟩)
  exact (hu.2.trans_lt ht.2).not_ge (hm (show u ∈ S from
    ⟨⟨hu.1,(hu.2.trans ht.2.le).trans hx.2⟩,fu⟩))

theorem first_of_end_ge {E : Type} [NormedAddCommGroup E]
    {y : ℝ → E} {a u b δ : ℝ} (ha : a < u) (hb : u ≤ b) (h : Enters y a δ)
    (hi : Inside y δ a u) (hc : ContinuousOn y (Icc u b)) (hn : δ ≤ ‖y b‖) :
    ∃ x ∈ Ioc u b, First y δ a x := by
  obtain ⟨x,hx,he,hl⟩ := first_equality hb hc.norm (hi u ⟨ha,le_rfl⟩) hn
  refine ⟨x,hx,h,ha.trans hx.1,he,fun t ht => ?_⟩
  rcases le_total t u with htu|hut
  · exact hi t ⟨ht.1,htu⟩
  · exact hl t ⟨hut,ht.2⟩

namespace Oscillator
variable {D : Oscillator} {e M ν x : ℝ}

theorem Slice.first_late (h : D.Slice M) (r : Regime e M) (hit : x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x) :
    2 < x := by
  by_contra! he
  exact (h.before_two r ν).2 x ⟨hit.2.2.1,he⟩ |>.ne <| hit.2.2.2.1

theorem Slice.first_iff (h : D.Slice M) (r : Regime e M) (ν : ℝ) :
    ((∃ x, x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x) ↔ 1 ≤ ‖D.Y e ν 4‖) ∧
    (Inside (D.Y e ν) 1 (-3) 4 ↔ ‖D.Y e ν 4‖ < 1) := by
  have ⟨hen,hi⟩ := h.before_two r ν
  have c := (h.terminal_ode e ν).cont
  refine ⟨⟨?_,?_⟩,⟨fun hn => hn 4 (by norm_num), ?_⟩⟩
  · rintro ⟨x,hx⟩
    exact h.end_ge r ⟨(h.first_late r hx).le,hx.1⟩ hx.2.2.2.1
  · intro he
    obtain ⟨x,hx,hf⟩ := first_of_end_ge (by norm_num) (by norm_num) hen hi c he
    exact ⟨x,hx.2,hf⟩
  · intro hn x hx
    rcases le_total x 2 with hl|hr
    · exact hi x ⟨hx.1,hl⟩
    by_contra! hb
    obtain ⟨t,ht,heq,_⟩ := first_equality hr
      (c.norm.mono (Icc_subset_Icc_right hx.2)) (hi 2 (by norm_num)) hb
    exact hn.not_ge (h.end_ge r ⟨ht.1.le,ht.2.trans hx.2⟩ heq)


private theorem half_log_bound {v : ℝ} (h : 1/2 ≤ v) (h1 : v ≤ 1) :
    |Real.log v| ≤ 2*(1-v) := by
  have hv : 0 < v := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [Real.log_inv] at hi
  rw [abs_of_nonpos (Real.log_nonpos hv.le h1)]
  apply hi.trans
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ hv]
  nlinarith

theorem Slice.log_unit (h : D.Slice M) (r : Regime e M)
    (hx : x ∈ Icc (2:ℝ) 4) (hu : ‖D.Y e ν x‖ = 1) :
    |Real.log (‖D.Y e ν x 1‖^2)| ≤ 2*(2*M+2)^2*e^2 := by
  obtain ⟨big,sm⟩ := h.after_unit r hx hu (left_mem_Icc.mpr hx.2)
  have H := planes_sq (D.Y e ν x)
  rw [hu,one_pow] at H
  have hv : ‖D.Y e ν x 1‖^2 ≤ 1 := by linarith [sq_nonneg ‖D.Y e ν x 0‖]
  refine (half_log_bound big hv).trans ?_
  have K := pow_le_pow_left₀ (norm_nonneg _) sm 2
  linarith only [K,H,mul_le_mul_of_nonneg_left hv (sq_nonneg ((2*M+2)*e))]

theorem Slice.log_deriv (h : D.Slice M) (r : Regime e M)
    (hx : x ∈ Icc (2:ℝ) 4) (hu : ‖D.Y e ν x‖ = 1) {t : ℝ} (ht : t ∈ Icc x 4) :
    ∃ p, HasDerivWithinAt (fun s => e * Real.log (‖D.Y e ν s 1‖^2) - s^2) p (Icc x 4) t ∧
      |p| ≤ 2*M*(2*M+2)*e^2 := by
  obtain ⟨big,sm⟩ := h.after_unit r hx hu ht
  obtain ⟨_,q,_,hq,_,hb⟩ := h.energy_full r ν t ⟨by linarith [ht.1,hx.1],ht.2⟩
  have vp : 0 < ‖D.Y e ν t 1‖^2 := by linarith
  have dh := ((hq.log vp.ne').const_mul e).fun_sub
    (((hasDerivAt_id' t).pow 2).hasDerivWithinAt)
  refine ⟨_, dh.mono (Icc_subset_Icc_left (by linarith [hx.1])),?_⟩
  have he := r.pos
  have hm := r.bound
  norm_num
  rw [← mul_div_assoc, div_sub' vp.ne', abs_div, abs_of_pos vp, div_le_iff₀ vp]
  calc
    _ ≤ 2*e*M * ‖D.Y e ν t 0‖ * ‖D.Y e ν t 1‖ := by
      convert hb using 2
      ring
    _ ≤ 2*e*M * ((2*M+2)*e * ‖D.Y e ν t 1‖) * ‖D.Y e ν t 1‖ := by gcongr
    _ = _ := by ring

theorem Slice.log_change (h : D.Slice M) (r : Regime e M)
    (hx : x ∈ Icc (2:ℝ) 4) (hu : ‖D.Y e ν x‖ = 1) :
    |e * Real.log (‖D.Y e ν 4 1‖^2) - (4:ℝ)^2 -
      (e * Real.log (‖D.Y e ν x 1‖^2) - x^2)| ≤ 4*M*(2*M+2)*e^2 := by
  choose! p hp hB using fun t ht => h.log_deriv r hx hu (t := t) ht
  have he := r.pos
  have hm := r.bound
  have H := (convex_Icc x 4).norm_image_sub_le_of_norm_hasDerivWithin_le hp
    (fun t ht => by rw [Real.norm_eq_abs]; exact hB t ht)
    (left_mem_Icc.mpr hx.2) (right_mem_Icc.mpr hx.2)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)] at H
  refine H.trans ?_
  calc
    _ ≤ 2*M*(2*M+2)*e^2 * 2 := by gcongr; linarith [hx.1]
    _ = _ := by ring


theorem Slice.physical_position (h : D.Slice M) (r : Regime e M)
    (hx : x ∈ Icc (2:ℝ) 4) (hu : ‖D.Y e ν x‖ = 1) :
    D.scaled e ν 4 1 ≠ 0 ∧
    |x^2 - (5 + ν^2 - 2*e*Real.log ‖D.scaled e ν 4 1‖)| ≤
      (4*M*(2*M+2)+2*(2*M+2)^2)*e^2 := by
  obtain ⟨big,_⟩ := h.after_unit r hx hu (right_mem_Icc.mpr hx.2)
  have vp : 0 < ‖D.Y e ν 4 1‖ := by nlinarith [norm_nonneg (D.Y e ν 4 1)]
  have he := r.pos
  constructor
  · rw [← norm_pos_iff, scaled_norm D he]
    positivity
  rw [scaled_norm D he, Real.log_mul (Real.exp_pos _).ne' vp.ne', Real.log_exp]
  have hc := h.log_change r hx hu
  rw [Real.log_pow ‖D.Y e ν 4 1‖,Nat.cast_ofNat] at hc
  have hh := h.log_unit r hx hu
  have hxlog : |e * Real.log (‖D.Y e ν x 1‖^2)| ≤ 2*(2*M+2)^2*e^2 := by
    rw [abs_mul,abs_of_pos he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [r.ele])).trans hh
  rw [show (x^2 - (5 + ν^2 - 2*e*(((5+ν^2-(4:ℝ)^2)/(2*e)) + Real.log ‖D.Y e ν 4 1‖))) =
    (e * (2 * Real.log ‖D.Y e ν 4 1‖) - 4^2 - (e*Real.log (‖D.Y e ν x 1‖^2) - x^2)) +
      e*Real.log (‖D.Y e ν x 1‖^2) by field_simp; ring, add_mul (4*M*(2*M+2))]
  exact (abs_add_le _ _).trans (add_le_add hc hxlog)

/-- Lemma 5.3 in the physical argument order of `First`.
The earlier R0 interface reversed these arguments. R1 uses radius 1 from −3. -/
theorem physical_terminal_planes :
    ∀ M > 0, ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ D : Oscillator, D.Slice M →
    ∀ ν ∈ band,
      Planes.Actual (D.field e ν) e (-3) 4 ∧ D.ShiftedODE e ν ∧
      Enters (D.Y e ν) (-3) 1 ∧ Inside (D.Y e ν) 1 (-3) 2 ∧
      (∃ Z, D.Mixed e ν Z ∧ (∀ W, D.Mixed e ν W → EqOn W Z (Icc 2 4)) ∧
        ∀ x ∈ Icc (2 : ℝ) 4, ‖Z x‖ ≤ C*Real.exp (-ξ/e) ∧
          D.Y e ν x - Z x = Planes.flow (D.field e ν) e 2 (pair 0 (D.Y e ν 2 1 - Z 2 1)) x) ∧
      ((∃ x, x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x) ↔ 1 ≤ ‖D.Y e ν 4‖) ∧
      (Inside (D.Y e ν) 1 (-3) 4 ↔ ‖D.Y e ν 4‖ < 1) ∧
      ∀ x, x ≤ 4 ∧ First (D.Y e ν) 1 (-3) x →
        2 < x ∧ D.Transverse e ν x ∧ D.scaled e ν 4 1 ≠ 0 ∧
        |x^2 - (5 + ν^2 - 2*e*Real.log ‖D.scaled e ν 4 1‖)| ≤ C*e^2 ∧
        time e x = (x+3)/e := by
  intro M hM
  let K := 4*M*(2*M+2)+2*(2*M+2)^2
  refine ⟨max 2 K, by positivity, 1/4, by norm_num, ?_⟩
  apply (small_regime hM).mono
  intro e r D h ν _
  obtain ⟨h1,h2⟩ := h.before_two r ν
  obtain ⟨h3,h4⟩ := h.first_iff r ν
  refine ⟨h.actual _ _ le_rfl le_rfl,h.shiftedODE r.pos _,h1,h2,?_,h3,h4,?_⟩
  · obtain ⟨Z,hz,hu,hb⟩ := h.mixed r ν
    refine ⟨Z,hz,hu,fun x hx => ⟨(hb x hx).1.trans ?_,(hb x hx).2⟩⟩
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · intro x hit
    have hl := h.first_late r hit
    have hx : x ∈ Icc (2:ℝ) 4 := ⟨hl.le,hit.1⟩
    have hu := hit.2.2.2.1
    obtain ⟨hV,hp⟩ := h.physical_position r hx hu
    exact ⟨hl,h.transverse r hx hu,hV,
      hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)), time_eq _ _⟩

end Oscillator
end ReturnLaws

