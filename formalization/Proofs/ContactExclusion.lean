module

public import Statement
public import Proofs.ContactHeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exclusion through a fixed neighborhood and composition with earlier histories -/

theorem stays_of_bound {d : ℕ} {u b δ : ℝ} {y : ℝ → Vec d}
    (hub : u ≤ b) (h : ∀ x ∈ Icc u b, ‖y x‖ < δ) : Stays y δ u b := by
  refine ⟨hub,h,?_⟩
  intro p hp x hx
  by_cases ht : x ≤ u
  · rw [Past.join,ite_eq_left ht]
    exact hp.2.2.2.2 _ ⟨hx.1,ht⟩
  · rw [Past.join,ite_eq_right ht]
    exact h _ ⟨(lt_of_not_ge ht).le,hx.2⟩

theorem LocalHit.arrives {d : ℕ} {u x δ : ℝ} {y : ℝ → Vec d}
    (h : LocalHit y δ u x) : Arrives y δ u x := by
  refine ⟨h,?_⟩
  intro p hp
  obtain ⟨ha,_,_,⟨h₀,r,hr,hm⟩,hi⟩ := hp
  refine ⟨⟨by simpa only [Past.join,ite_eq_left ha.le] using h₀,
    min r u,lt_min hr ha,?_⟩,ha.trans h.1,?_,?_⟩
  · intro t ht s hs hts
    have ht' := le_trans ht.2 (min_le_right _ _)
    have hs' := le_trans hs.2 (min_le_right _ _)
    simp only [Past.join,ite_eq_left ht',ite_eq_left hs']
    exact hm ⟨ht.1,ht.2.trans (min_le_left _ _)⟩ ⟨hs.1,hs.2.trans (min_le_left _ _)⟩ hts
  · rw [Past.join,ite_eq_right (not_le.mpr h.1),h.2.1]
  · intro t ht
    by_cases ht' : t ≤ u
    · rw [Past.join,ite_eq_left ht']
      exact hi _ ⟨ht.1,ht'⟩
    · rw [Past.join,ite_eq_right ht']
      exact h.2.2 _ ⟨(lt_of_not_ge ht').le,ht.2⟩

open Moving Lyapunov
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

theorem tame_decay {g D : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hg : ∀ t ∈ Icc a b, g t < 0) (hd : Tame D) (hδ : 0 < δ) :
    Small fun e => ∀ t ∈ Icc a b, Real.exp (g t/e)*D e < δ := by
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  let c := -g s/2
  have h₀ : 0 < c := half_pos (neg_pos.mpr (hg _ hs))
  filter_upwards [ScaleLimit.pos,hd c h₀,ScaleLimit.linear h₀ 1,
    ScaleLimit.id_zero.eventually (gt_mem_nhds hδ)] with e he he' hl ht
  intro t h
  refine lt_of_le_of_lt ?_ ht
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans he') (Real.exp_pos (g t/e)).le).trans
  apply le_trans _ hl
  rw [← Real.exp_add,← add_div,one_mul]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by
    unfold c; linarith only [show g t ≤ g s from hmax h]) he.le)


namespace Regular
variable (h : P.Regular n)
include h

theorem weighted {c : ℝ} {D : ℝ → ℝ}
    (hd : Small fun e => 0 < D e ∧ |P.D e| ≤ D e * Real.exp (-c/e)) :
    ∃ K M, 0 < K ∧ 0 < M ∧ Small fun e => ∀ t ∈ Icc P.u P.v,
      ‖P.Y e t‖ ≤ Real.exp ((P.S t-c)/e)*(M*D e) +
        Real.exp ((P.S t-decay K*(t-P.u))/e)*(M*‖P.frame.perp (P.Z e) P.u‖) := by
  have ha : Small fun e => 0 < D e * Real.exp (-c/e) ∧
      |P.frame.amp (P.Z e) P.v| ≤ D e * Real.exp (-c/e) := by
    filter_upwards [hd] with e he
    rw [Moving.Frame.amp,frame_end]
    exact ⟨mul_pos he.1 (Real.exp_pos _),he.2⟩
  have hs : Small fun e => Source (P.frame.perp (P.Z e)) P.u P.v 1
      ‖P.frame.perp (P.Z e) P.u‖ :=
    Eventually.of_forall fun _ => ⟨norm_nonneg _,.inl ⟨rfl,le_rfl⟩⟩
  obtain ⟨K,M,hK,hM,hb⟩ := h.forward.weighted h.Z_flow ha hs
  refine ⟨K,M,hK.pos,hM,?_⟩
  filter_upwards [hb] with e he
  intro t ht
  rw [P.Y_norm]
  apply (mul_le_mul_of_nonneg_left (he _ ht) (Real.exp_pos _).le).trans
  unfold weight tail
  simp only [sub_eq_add_neg,add_div,neg_mul,neg_div,Real.exp_add]
  exact le_of_eq (by ring)

theorem safe {c K M : ℝ} {D : ℝ → ℝ} (hu : P.Upper) (hδ : 0 < δ) (ht : Tame D)
    (hb : b ∈ Icc P.u P.v)
    (h₁ : ∀ t ∈ Icc P.u b, P.S t < c)
    (h₂ : ∀ t ∈ Icc P.u b, P.S t < decay K*(t-P.u))
    (hw : Small fun e => ∀ t ∈ Icc P.u P.v, ‖P.Y e t‖ ≤
      Real.exp ((P.S t-c)/e)*(M*D e) +
      Real.exp ((P.S t-decay K*(t-P.u))/e)*(M*‖P.frame.perp (P.Z e) P.u‖)) :
    Small fun e => Stays (P.Y e) δ P.u b := by
  have hs := Icc_subset_Icc (le_refl P.u) hb.2
  have hc : ContinuousOn P.S (Icc P.u b) :=
    fun _ hx => (h.action.at_point (hs hx)).continuousAt.continuousWithinAt
  have h₃ := tame_decay (g := fun t => P.S t-c) hb.1 (hc.sub continuousOn_const)
    (fun t hx => sub_neg.mpr (h₁ _ hx)) ((Tame.const M).mul ht) (half_pos hδ)
  have h₄ := tame_decay (g := fun t => P.S t-decay K*(t-P.u)) hb.1
    (hc.sub (by fun_prop)) (fun t hx => sub_neg.mpr (h₂ _ hx))
    ((Tame.const M).mul (P.frame.tame_perp hu.tame)) (half_pos hδ)
  filter_upwards [h₃,h₄,hw] with e he he' he''
  apply stays_of_bound hb.1
  intro t hx
  exact (he'' _ (hs hx)).trans_lt ((add_lt_add (he _ hx) (he' _ hx)).trans_eq (add_halves δ))


theorem early (hc : P.Controlled) (hδ : 0 < δ) (hb : b ∈ Ico P.u P.b) :
    Small fun e => Stays (P.Y e) δ P.u b := by
  obtain ⟨K,M,hK,_,hw⟩ := h.weighted (D := fun e => |P.D e|) (c := 0)
    (hc.2.1.mono fun e he => ⟨abs_pos.mpr he,by simp⟩)
  have h₁ (t) (ht : t ∈ Icc P.u b) := h.left (x := t) ⟨ht.1,ht.2.trans_lt hb.2⟩
  have ht : Tame fun e => |P.D e| := Tame.log (by simpa only [abs_abs] using hc.2.2)
  apply h.safe hc.1 hδ ht ⟨hb.1,(hb.2.trans h.span.2).le⟩ h₁ _ hw
  exact fun t h' => (h₁ t h').trans_le
    (mul_nonneg (decay_pos hK).le (sub_nonneg.mpr h'.1))

theorem exclusion (hu : P.Upper) (hδ : 0 < δ) {c : ℝ} (hc : 0 < c)
    (hd : Small fun e => |P.D e| ≤ Real.exp (-c/e)) :
    ∃ b ∈ Ioo P.b P.v, Small fun e => Stays (P.Y e) δ P.u b := by
  obtain ⟨K,M,hK,_,hw⟩ := h.weighted (D := fun _ => 1) (c := c)
    (hd.mono fun e he => ⟨one_pos,by simpa using he⟩)
  have h₀ : P.S P.b < c := h.value.trans_lt hc
  have h₁ : P.S P.b < decay K*(P.b-P.u) :=
    h.value.trans_lt (mul_pos (decay_pos hK) (sub_pos.mpr h.span.1))
  have hs := (h.action.at_point h.center).continuousAt
  have ht : ContinuousAt (fun t => decay K*(t-P.u)) P.b := by fun_prop
  have he := (hs.eventually (gt_mem_nhds h₀)).and (hs.eventually_lt ht h₁)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  rw [Real.ball_eq_Ioo] at hr'
  obtain ⟨b,hb,hb'⟩ := exists_between
    (lt_min h.span.2 (show P.b < P.b+r by linarith))
  have h₂ (t) (ht : t ∈ Icc P.u b) : P.S t < c ∧ P.S t < decay K*(t-P.u) := by
    rcases lt_or_ge t P.b with hl|hl
    · have hh := h.left (x := t) ⟨ht.1,hl⟩
      exact ⟨hh.trans hc,hh.trans_le (mul_nonneg (decay_pos hK).le (sub_nonneg.mpr ht.1))⟩
    · exact hr' (a := t) ⟨by linarith,ht.2.trans_lt (lt_min_iff.mp hb').2⟩
  have hv := (lt_min_iff.mp hb').1
  exact ⟨b,⟨hb,hv⟩,h.safe hu hδ (Tame.const 1) ⟨(h.span.1.trans hb).le,hv.le⟩
    (fun _ ht => (h₂ _ ht).1) (fun _ ht => (h₂ _ ht).2) hw⟩

end Regular
end Contact
end ReturnLaws
