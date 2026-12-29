module

public import Statement
public import Proofs.ContactLog

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## From actual logarithmic height to a first physical contact -/

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

theorem Coordinate.mem (ht : P.Coordinate n T (P.X n)) (hx : x ∈ Icc (-T) T) :
    P.X n x ∈ Ioo P.u P.v := (ht.2.2.2.2 _ hx).1

theorem Coordinate.left (ht : P.Coordinate n T (P.X n)) (hT : 0 < T) :
    P.X n (-T) ∈ Ioo P.u P.b := by
  have h₀ := left_mem_Icc.mpr (neg_lt_self hT).le
  have h₁ : (0:ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le,hT.le⟩
  exact ⟨(ht.mem h₀).1,(ht.2.2.2.1 h₀ h₁ (neg_lt_zero.mpr hT)).trans_eq ht.2.1⟩

theorem Coordinate.cont (ht : P.Coordinate n T (P.X n)) :
    ContinuousOn (P.X n) (Icc (-T) T) :=
  fun _ hx => (ht.1.at_point hx).continuousAt.continuousWithinAt

theorem Coordinate.cover (ht : P.Coordinate n T (P.X n)) (hs : s ∈ Icc (-T) T)
    (ht' : t ∈ Icc (-T) T) (hst : s ≤ t) (hx : x ∈ Icc (P.X n s) (P.X n t)) :
    ∃ z ∈ Icc s t, P.X n z = x :=
  intermediate_value_Icc hst (ht.cont.mono (Icc_subset_Icc hs.1 ht'.2)) hx

theorem Regular.early_exp (h : P.Regular n) (hc : P.Controlled) (hb : b ∈ Ico P.u P.b) :
    ∃ ξ > 0, Small fun e => ∀ t ∈ Icc P.u b, ‖P.Y e t‖ ≤ 2 * Real.exp (-ξ/e) := by
  have hs := Icc_subset_Icc (le_refl P.u) (hb.2.trans h.span.2).le
  have h₀ : ContinuousOn P.S (Icc P.u b) :=
    fun _ ht => (h.action.at_point (hs ht)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb.1) h₀
  let ξ := - P.S x / 2
  have hξ : 0 < ξ := half_pos (neg_pos.mpr (h.left x ⟨hx.1,hx.2.trans_lt hb.2⟩))
  obtain ⟨K,M,hK,_,hw⟩ := h.weighted (D := fun e => |P.D e|) (c := 0)
    (hc.2.1.mono fun e he => ⟨abs_pos.mpr he,by simp⟩)
  have hd : Tame fun e => |P.D e| := Tame.log (by simpa only [abs_abs] using hc.2.2)
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [hw,(Tame.const M).mul hd ξ hξ,
    (Tame.const M).mul (P.frame.tame_perp hc.1.tame) ξ hξ,ScaleLimit.pos]
    with e he hd' hp hpos
  intro t ht
  have h₁ (A r : ℝ) (ha : A ≤ P.S x) (hr : |r| ≤ Real.exp (ξ/e)) :
      Real.exp (A/e)*r ≤ Real.exp (-ξ/e) := by
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hr) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by unfold ξ; linarith) hpos.le)
  rw [two_mul]
  apply (he _ (hs ht)).trans
  exact add_le_add (h₁ _ _ (by rw [sub_zero]; exact hmax ht) hd')
    (h₁ _ _ ((sub_le_self _ (mul_nonneg (Lyapunov.decay_pos hK).le
      (sub_nonneg.mpr ht.1))).trans (hmax ht)) hp)


structure Observed (P : Contact d) (n : ℕ) (δ T e M : ℝ) : Prop where
  radius : 0 < δ
  coord : P.Coordinate n T (P.X n)
  logs : P.LogData n T e M
  early : Stays (P.Y e) δ P.u (P.X n (-T))
  pos : 0 < P.height δ e
  form : ∀ t ∈ Icc (-T) T, 0 < ‖P.Y e (P.X n t)‖ ∧
    P.f n δ e t = e * Real.log (‖P.Y e (P.X n t)‖/δ)

theorem observe (hδ : 0 < δ) (ht : P.Coordinate n T (P.X n))
    (hg : P.LogData n T e M) (hs : Stays (P.Y e) δ P.u (P.X n (-T)))
    (hh : P.Height n 0 δ T C e) : P.Observed n δ T e M := by
  have hd := hh.2.1
  have he := hg.small
  refine ⟨hδ,ht,hg,hs,hd,?_⟩
  intro t h'
  obtain ⟨hr,hm⟩ := hh.2.2.2.2.1 t h'
  rw [hm]
  refine ⟨by positivity,?_⟩
  rw [mul_assoc δ,mul_assoc δ,mul_div_cancel_left₀ _ hδ.ne',Real.log_mul
    (mul_pos hd hr).ne' (Real.exp_ne_zero _),Real.log_mul hd.ne' hr.ne',Real.log_exp]
  unfold f H logR
  field_simp
  ring

theorem f_level (P : Contact d) (n : ℕ) (δ : ℝ) (he : 0 < e) (t : ℝ) :
    P.f n δ e t = e*(P.H δ e - P.level n e t) := by
  unfold f level
  field_simp
  ring

namespace Observed
variable (h : P.Observed n δ T e M)
include h

theorem cont : ContinuousOn (P.f n δ e) (Icc (-T) T) :=
  fun _ hx => (h.logs.f_cd δ hx).continuousAt.continuousWithinAt

theorem le (ht : t ∈ Icc (-T) T) :
    P.f n δ e t ≤ 0 ↔ ‖P.Y e (P.X n t)‖ ≤ δ := by
  obtain ⟨hp,hf⟩ := h.form _ ht
  rw [hf,← mul_zero e,mul_le_mul_iff_right₀ h.logs.small,
    Real.log_nonpos_iff (div_pos hp h.radius).le,div_le_one h.radius]

theorem lt (ht : t ∈ Icc (-T) T) :
    P.f n δ e t < 0 ↔ ‖P.Y e (P.X n t)‖ < δ := by
  obtain ⟨hp,hf⟩ := h.form _ ht
  rw [hf,← mul_zero e,mul_lt_mul_iff_right₀ h.logs.small,
    Real.log_neg_iff (div_pos hp h.radius),div_lt_one h.radius]

theorem eq (ht : t ∈ Icc (-T) T) :
    P.f n δ e t = 0 ↔ ‖P.Y e (P.X n t)‖ = δ := by
  exact ⟨fun H => le_antisymm ((h.le ht).mp H.le)
    (le_of_not_gt fun hh => H.not_lt ((h.lt ht).mpr hh)),
    fun H => le_antisymm ((h.le ht).mpr H.le)
    (le_of_not_gt fun hh => H.not_lt ((h.lt ht).mp hh))⟩

theorem level_eq (t : ℝ) : P.f n δ e t = 0 ↔ P.H δ e = P.level n e t := by
  rw [P.f_level n δ h.logs.small,mul_eq_zero,or_iff_right h.logs.small.ne',sub_eq_zero]

theorem start : P.f n δ e (-T) < 0 :=
  (h.lt (left_mem_Icc.mpr (neg_lt_self h.logs.pos).le)).mpr
    (h.early.2.1 _ (right_mem_Icc.mpr h.early.1))


theorem stays (ht : t ∈ Icc (-T) T) (hf : ∀ s ∈ Icc (-T) t, P.f n δ e s < 0) :
    Stays (P.Y e) δ P.u (P.X n t) := by
  apply stays_of_bound (h.coord.mem ht).1.le
  intro x hx
  rcases le_total x (P.X n (-T)) with h₀|h₀
  · exact h.early.2.1 _ ⟨hx.1,h₀⟩
  obtain ⟨s,hs,rfl⟩ := h.coord.cover (left_mem_Icc.mpr (neg_lt_self h.logs.pos).le)
    ht ht.1 ⟨h₀,hx.2⟩
  exact (h.lt (Icc_subset_Icc le_rfl ht.2 hs)).mp (hf _ hs)

theorem touch (ht : t ∈ Icc (-T) T) (hz : P.f n δ e t = 0)
    (hf : ∀ s ∈ Ico (-T) t, P.f n δ e s < 0) : P.Touch n δ T e t := by
  refine ⟨ht,hz,LocalHit.arrives ⟨(h.coord.mem ht).1,(h.eq ht).mp hz,?_⟩⟩
  intro x hx
  rcases le_total x (P.X n (-T)) with h₀|h₀
  · exact h.early.2.1 _ ⟨hx.1,h₀⟩
  obtain ⟨s,hs,rfl⟩ := h.coord.cover (left_mem_Icc.mpr (neg_lt_self h.logs.pos).le)
    ht ht.1 ⟨h₀,hx.2.le⟩
  have hst := hs.2.lt_of_ne (fun he => hx.2.ne (congrArg (P.X n) he))
  exact (h.lt (Icc_subset_Icc le_rfl ht.2 hs)).mp (hf _ ⟨hs.1,hst⟩)

theorem before (ht : P.Touch n δ T e t) (s : ℝ) (hs : s ∈ Ico (-T) t) :
    P.f n δ e s < 0 := by
  have hs' : s ∈ Icc (-T) T := ⟨hs.1,hs.2.le.trans ht.1.2⟩
  exact (h.lt hs').mpr (ht.2.2.1.2.2 _ ⟨(h.coord.mem hs').1.le,
    h.coord.2.2.2.1 hs' ht.1 hs.2⟩)

theorem first (ht : t ∈ Icc (-T) T) (hp : 0 ≤ P.f n δ e t) :
    ∃ s ≤ t, P.Touch n δ T e s := by
  have hs := Icc_subset_Icc (le_refl (-T)) ht.2
  obtain ⟨U,hU,hU'⟩ := continuousOn_iff_isClosed.mp (h.cont.mono hs) (Ici 0) isClosed_Ici
  have hc : IsCompact (Icc (-T) t ∩ P.f n δ e ⁻¹' Ici 0) := by
    rw [inter_comm,hU']
    exact isCompact_Icc.inter_left hU
  obtain ⟨s,⟨hs',hs₀⟩,hm⟩ := hc.exists_isLeast
    ⟨t,right_mem_Icc.mpr ht.1,hp⟩
  have hh (y) (hy : y ∈ Ico (-T) s) : P.f n δ e y < 0 := by
    by_contra! hn
    exact hy.2.not_ge (hm (show y ∈ Icc (-T) t ∩ P.f n δ e ⁻¹' Ici 0 from
      ⟨⟨hy.1,hy.2.le.trans hs'.2⟩,hn⟩))
  refine ⟨s,hs'.2,h.touch (hs hs') ?_ hh⟩
  refine le_antisymm ?_ hs₀
  by_contra! hn
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Ioo hs'.1
    (h.cont.mono (Icc_subset_Icc le_rfl (hs hs').2))
    (show (0:ℝ) ∈ Ioo (P.f n δ e (-T)) (P.f n δ e s) from ⟨h.start,hn⟩)
  exact (hh _ ⟨hy.1.le,hy.2⟩).ne hy'

end Observed
end Contact
end ReturnLaws
