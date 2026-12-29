module

public import Statement
public import Proofs.NearConvolution
public import Proofs.Directed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Weighted integration on either side of a simple crossing -/

open FiniteOrder

theorem root_scale (e : ℝ) : lengthScale 1 e = Real.sqrt e := by
  rw [lengthScale,Real.sqrt_eq_rpow]
  norm_num

structure RootRegime (e : ℝ) : Prop where
  pos : 0 < e
  small : Real.sqrt e ≤ 1
  log : 1 ≤ logScale e
  product : Real.sqrt e * logScale e ≤ 1

variable {a b A B e c x : ℝ} {g : ℝ → ℝ}

theorem RootRegime.root (r : RootRegime e) : 0 < Real.sqrt e := Real.sqrt_pos.mpr r.pos

theorem RootRegime.log_pos (r : RootRegime e) : 0 < logScale e := one_pos.trans_le r.log

theorem RootRegime.le_root (r : RootRegime e) : e ≤ Real.sqrt e := by
  calc
    e = Real.sqrt e * Real.sqrt e := (Real.mul_self_sqrt r.pos.le).symm
    _ ≤ _ := mul_le_of_le_one_left r.root.le r.small

theorem RootRegime.le_log (r : RootRegime e) : e ≤ e * logScale e :=
  le_mul_of_one_le_right r.pos.le r.log

theorem RootRegime.log_root (r : RootRegime e) : e * logScale e ≤ Real.sqrt e := by
  have h := mul_le_mul_of_nonneg_left r.product r.root.le
  rwa [← mul_assoc,Real.mul_self_sqrt r.pos.le,mul_one] at h

theorem root_regime : Small RootRegime := by
  filter_upwards [self_mem_nhdsWithin,(length_small 1).eventually (gt_mem_nhds one_pos),
    logScale_tendsto.eventually (eventually_ge_atTop 1),
    (length_log_small 1).eventually (gt_mem_nhds one_pos)] with e he hs hl hp
  simp only [root_scale] at hs hp
  exact ⟨he,hs.le,hl,hp.le⟩

/-- Endpoint and triangular bounds for the actual deficit. -/
structure LossBounds (g : ℝ → ℝ) (a b e c A : ℝ) : Prop where
  left : ∀ x ∈ Icc a b, fromLeft g e a x ≤ endK c * Real.sqrt e
  right : toRight g e b a ≤ endK c * Real.sqrt e
  last : discount g e b a ≤ endK c / (b-a) * Real.sqrt e
  triangle : area a b e g ≤ A * (e * logScale e)

theorem loss_bounds (cg : ContinuousOn g (Icc a b)) (hab : a < b)
    (r : RootRegime e) (hc : 0 < c) (hlen : b-a ≤ B-A) (d : Bool)
    (hg : ∀ x ∈ Icc a b, model 1 c a b d x ≤ g x) :
    LossBounds g a b e c (areaK A B c) := by
  let f := model 1 c a b d
  have cf : ContinuousOn f (Icc a b) := (model_cont _ _ _ _ _).continuousOn
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have he := r.pos
  have hsub (x : ℝ) (hx : x ∈ Icc a b) : fromLeft g e a x ≤ fromLeft f e a x := by
    have sub := Icc_subset_Icc (le_refl a) hx.2
    exact discount_envelope (cf.mono sub) (cg.mono sub) he hx.1
      (fun _ hz => hg _ (sub hz))
  have hr : toRight g e b a ≤ endK c * Real.sqrt e := by
    rw [← root_scale]
    apply le_trans _ (short_right he hc 1 d hab.le)
    apply intervalIntegral.integral_mono_on hab.le
      (cII (discount_cont cg e ha) ha hb) (cII (discount_cont cf e ha) ha hb)
    intro x hx
    have sub := Icc_subset_Icc (le_refl a) hx.2
    exact discount_le_discount (cf.mono sub) (cg.mono sub) he hx.1
      (fun _ hz => hg _ (sub hz))
  refine ⟨?_,hr,?_,?_⟩
  · intro x hx
    apply (hsub x hx).trans
    rw [← root_scale,endK,mul_assoc]
    exact integral_discount cf (fun _ hz => model_nonneg hc 1 d hz) he ha hx
      (mul_pos (widthK_pos hc) (length_pos _ he)) (model_width hab.le he hc _ _)
  · rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hab),mul_comm]
    refine le_trans (integral_lower_const hab.le (discount_cont cg e ha) ?_) hr
    intro x hx
    rw [← discount_chain cg e hb hx ha]
    apply mul_le_of_le_one_left (discount_pos _ _ _ _).le
    refine discount_le_one he hx.2 (fun z hz => ?_)
    have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1,hz.2⟩
    exact (model_nonneg hc 1 d hz').trans (hg z hz')
  · have hm := model_area (le_refl 1) he hc r.log hab.le hlen d
    rw [root_scale,Real.sq_sqrt he.le,show logFactor 1 e = logScale e by rfl] at hm
    apply le_trans _ hm
    rw [area_left cg e hab.le,area_left cf e hab.le]
    exact intervalIntegral.integral_mono_on hab.le
      (cII (fromLeft_cont cg e hab.le) ha hb) (cII (fromLeft_cont cf e hab.le) ha hb) hsub

namespace Oscillation
variable {D : Oscillation} {u v M ν : ℝ}

theorem Hyp.negative_weight (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (r : RootRegime e) :
    LossBounds (D.gap 1) (-u) 0 e c (areaK (-u) v c) := by
  have sub := Icc_subset_Icc (le_refl (-u)) hv.le
  apply loss_bounds ((h.c_gap 1).mono sub) (neg_neg_of_pos hu) r hc (by linarith) true
  intro x hx
  have hg := h.re_left (sub hx) hx.2
  rw [g,Complex.sub_re] at hg
  simp only [model,ite_true,pow_one,Oscillation.gap,h.left_rate hc (sub hx) hx.2]
  linarith

theorem Hyp.positive_weight (h : D.Hyp u v M c ν) (hu : 0 < u) (hv : 0 < v)
    (hc : 0 < c) (r : RootRegime e) :
    LossBounds (D.gap 0) 0 v e c (areaK (-u) v c) := by
  have sub := Icc_subset_Icc (center hu hv).1 (le_refl v)
  apply loss_bounds ((h.c_gap 0).mono sub) hv r hc (by linarith) false
  intro x hx
  have hg := h.re_right (sub hx) hx.1
  rw [g,Complex.sub_re] at hg
  simp only [model,Bool.false_eq_true,ite_false,pow_one,sub_zero,Oscillation.gap,
    h.right_rate hc (sub hx) hx.1,hg]

end Oscillation
end ReturnLaws
