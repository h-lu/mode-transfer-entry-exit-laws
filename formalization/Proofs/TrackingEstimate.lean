module

public import Statement
public import Proofs.TrackingBarrier
public import Proofs.PlaneHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport of the nonlinear error relative to the growing column -/

set_option synthInstance.maxHeartbeats 180000
namespace Tracking
variable {n d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ → ℝ} {e a b t x s M C B μ z : ℝ} {A : ℝ → Op n} {Y v : ℝ → Vec n}
  {W : ℝ → Vec d}


structure Setup (a b e M : ℝ) (p : ℝ → ℝ) (A : ℝ → Op n)
    (Y v : ℝ → Vec n) (W : ℝ → Vec d) : Prop extends Growth a b e M p where
  linear : ContinuousOn A (Icc a b)
  fast : ContinuousOn Y (Icc a b)
  principal : ContinuousOn v (Icc a b)
  slow : ContinuousOn W (Icc a b)
  base : W a = 0
  initial : ‖Y a - p a • v a‖ ≤ M*e*p a
  kernel : OnPairs a b fun s t => ‖evol A e t s‖ * p s ≤ M*p t
  leading : ∀ t ∈ Icc a b,
    ‖evol A e t a (p a • v a) - p t • v t‖ ≤ M*e*p t
  force : ∀ t ∈ Icc a b, ∀ B ≥ 1, e*B ≤ 1 →
    ‖Y t - p t • v t‖ ≤ e*B*p t → ‖W t‖ ≤ e*B*p t →
    ∃ f u, HasDerivWithinAt Y ((1/e) • (A t (Y t) + f)) (Icc a b) t ∧
      HasDerivWithinAt W u (Icc a b) t ∧
      ‖f‖ ≤ M*p t*(e^2+e*B*p t) ∧ ‖u‖ ≤ M*p t

namespace Setup
variable (h : Setup a b e M p A Y v W)
include h

def diff (Y v : ℝ → Vec n) (W : ℝ → Vec d) (p : ℝ → ℝ) (t : ℝ) :=
  max ‖Y t - p t • v t‖ ‖W t‖

theorem initial_lt (ha : a ∈ Icc a b) : diff Y v W p a < e*curve a M p a*p a := by
  have he := h.step
  have hp := (h.value _ ha).1
  have m := h.large
  have hh : M < curve a M p a := lt_of_le_of_lt (by nlinarith) (h.toGrowth.lower ha)
  rw [diff,h.base,norm_zero,max_eq_left (norm_nonneg _)]
  exact h.initial.trans_lt (by rw [mul_comm M]; gcongr)

theorem propagated (ht : t ∈ Icc a b)
    (hc : ∀ s ∈ Icc a t, diff Y v W p s ≤ e*curve a M p s*p s) (he : e*cap M ≤ 1) :
    ‖Y t - p t • v t‖ < e*curve a M p t*p t := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have ha := left_mem_Icc.mpr ht.1
  have hp := (h.value t ht).1
  have hm := h.toGrowth.pos
  have hε := h.step
  let f (s : ℝ) := evol A e t s (Y s) - evol A e t a (p a • v a)
  let g (s : ℝ) := p t * (e/2 * curve a M p s)
  have h₀ : ‖f a‖ ≤ g a := by
    rw [show f a = evol A e t a (Y a - p a • v a) from (map_sub ..).symm]
    apply ((evol A e t a).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left h.initial (norm_nonneg _)).trans
    calc
      _ = ‖evol A e t a‖*p a*(M*e) := by ring
      _ ≤ M*p t*(M*e) := mul_le_mul_of_nonneg_right (h.kernel a (hs ha) t ht) (by positivity)
      _ ≤ g a := by
        have hl := h.toGrowth.lower (hs ha)
        unfold g
        nlinarith only [mul_le_mul_of_nonneg_right
          (show 2*M^2 ≤ curve a M p a by nlinarith) (mul_pos hp hε).le]
  have hn : ‖f t‖ ≤ g t := by
    apply compare ht.1 h₀
    intro s hs'
    have hsb := hs hs'
    obtain ⟨hx,hw⟩ := max_le_iff.mp (hc _ hs')
    obtain ⟨k,u,hy,_,hk,_⟩ := h.force s hsb _ (h.toGrowth.one hsb)
      ((mul_le_mul_of_nonneg_left (h.toGrowth.upper hsb) hε.le).trans he) hx hw
    obtain ⟨w,hd,hb⟩ := h.toGrowth.speed hsb
    have hh := (evol_reverse h.linear e hsb ht).clm_apply hy
    have hd' : HasDerivWithinAt f ((1/e) • evol A e t s k) (Icc a t) s := by
      apply ((hh.sub_const _).mono hs).congr_deriv
      rw [neg_apply,smul_apply,map_smul,map_add,smul_add,mul_apply_eq_comp,neg_add_cancel_left]
    refine ⟨_,_,hd',(((hd.const_mul (e/2)).const_mul (p t)).mono hs),?_⟩
    have hu := h.kernel s hsb t ⟨hs'.2,ht.2⟩
    have hc' := h.toGrowth.one hsb
    have hp' := (h.value _ hsb).1
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (((evol A e t s).le_opNorm k).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))) (by positivity : 0 ≤ 1/e)).trans
    calc
      _ = (‖evol A e t s‖*p s) * (M*(e+p s*curve a M p s)) := by field_simp
      _ ≤ M*p t * (M*(e+p s*curve a M p s)) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = p t * (M^2*(e+p s*curve a M p s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hp.le
  unfold f g at hn
  rw [(evolves_of_continuous h.linear e).self ht,one_apply_eq_self] at hn
  apply (norm_sub_le_norm_sub_add_norm_sub _ (evol A e t a (p a • v a)) _).trans_lt
  apply (add_le_add hn (h.leading t ht)).trans_lt
  have hl : 2*M < curve a M p t := lt_of_le_of_lt (by nlinarith [h.large]) (h.toGrowth.lower ht)
  linarith only [mul_lt_mul_of_pos_right hl (mul_pos hp hε)]

theorem drift (ht : t ∈ Icc a b)
    (hc : ∀ s ∈ Icc a t, diff Y v W p s ≤ e*curve a M p s*p s) (he : e*cap M ≤ 1) :
    ‖W t‖ < e*curve a M p t*p t := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hp := (h.value t ht).1
  have hm := h.toGrowth.pos
  have hε := h.step
  have hn : ‖W t‖ ≤ (M^2*e)*p t := by
    apply compare (g := fun s => (M^2*e)*p s) ht.1
    · have := (h.value _ (hs (left_mem_Icc.mpr ht.1))).1
      rw [h.base,norm_zero]
      positivity
    intro s hs'
    have hsb := hs hs'
    obtain ⟨hx,hw⟩ := max_le_iff.mp (hc _ hs')
    obtain ⟨_,u,_,hu,_,hk⟩ := h.force s hsb _ (h.toGrowth.one hsb)
      ((mul_le_mul_of_nonneg_left (h.toGrowth.upper hsb) hε.le).trans he) hx hw
    obtain ⟨v,hd,hb⟩ := h.rises s hsb
    exact ⟨_,_,hu.mono hs,(hd.const_mul (M^2*e)).mono hs,
      hk.trans ((mul_le_mul_of_nonneg_left hb hm.le).trans_eq (by ring))⟩
  have hl : M^2 < curve a M p t := lt_of_le_of_lt (by nlinarith) (h.toGrowth.lower ht)
  exact hn.trans_lt (by rw [mul_comm (M^2)]; gcongr)

theorem estimate (ht : t ∈ Icc a b) (he : e*cap M ≤ 1) :
    diff Y v W p t ≤ e*cap M*p t := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hε := h.step
  have hp := (h.value _ ht).1
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.toGrowth.upper ht) hε.le) hp.le)
  let f (s : ℝ) := diff Y v W p s - e*curve a M p s*p s
  have hc : ContinuousOn f (Icc a b) :=
    (((h.fast.sub (h.toGrowth.cont.smul h.principal)).norm).sup h.slow.norm).sub
      ((continuousOn_const.mul h.toGrowth.boundary).mul h.toGrowth.cont)
  by_contra! hbad
  obtain ⟨x,hx,hz,hl⟩ := first_equality ht.1 (hc.mono hs)
    (sub_neg.mpr (h.initial_lt (hs (left_mem_Icc.mpr ht.1)))) (sub_pos.mpr hbad).le
  have hb := hs (Ioc_subset_Icc_self hx)
  have h₁ (u) (hu : u ∈ Icc a x) : diff Y v W p u ≤ e*curve a M p u*p u := by
    rcases hu.2.eq_or_lt with rfl|hr
    · exact (sub_eq_zero.mp hz).le
    exact (sub_neg.mp (hl u ⟨hu.1,hr⟩)).le
  exact (sub_eq_zero.mp hz).not_lt
    (max_lt (h.propagated hb h₁ he) (h.drift hb h₁ he))

end Setup
end Tracking
end ReturnLaws
