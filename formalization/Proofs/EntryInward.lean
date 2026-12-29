module

public import Statement
public import Proofs.EntryChosen
public import Proofs.EntryTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Strict nonlinear entrance, uniformly at a fixed small radius -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
namespace Walk
variable (F : H.Walk X)


def scaled (i : Vec q) (δ e t : ℝ) := δ⁻¹ • F.Y i δ e t

theorem scaled_init (i : Vec q) (hδ : H.Tiny δ) (e : ℝ) :
    F.scaled i δ e 0 = (D i).θ := by
  rw [scaled,F.start_y,inv_smul_smul₀ hδ.1.ne']

theorem scaled_norm (i : Vec q) (hδ : H.Tiny δ) (e t : ℝ) :
    ‖F.Y i δ e t‖ = δ*‖F.scaled i δ e t‖ := by
  rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ.1),
    mul_inv_cancel_left₀ hδ.1.ne']

theorem flat (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖F.Y i δ e t‖ ≤ 2*H.M*δ :=
  (F.damped hi hδ he ht).trans (mul_le_of_le_one_right
    (by have := H.Mpos; have := hδ.1; positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.damping.le) ht)))

theorem approx (hx : X 0 = 0) (hb : 0 < b) (hη : 0 < η) :
    ∃ u > 0, u ≤ H.r ∧ ∀ i ∈ K, ∀ δ, H.Tiny δ → δ ≤ u →
      ∀ e, |e| ≤ u → ∀ t ∈ Icc 0 b, ∃ v, HasDerivAt (F.scaled i δ e) v t ∧
        ‖v - (D i).A₀ (D i).a (F.scaled i δ e t)‖ ≤ η := by
  have hm := H.Mpos
  have hl := H.Lpos
  have hμ := H.damping
  obtain ⟨r,hr,hs,hη'⟩ := (ScaleLimit.pos.and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT H.radius)).and
    (ScaleLimit.mul_small (H.L*(2*H.M)) hη))).exists
  obtain ⟨c,hc,hc'⟩ := Metric.continuousAt_iff.mp (F.cdX.continuous.continuousAt (x := 0)) r hr
  obtain ⟨u,hu,hur,hu₁,hu₂,hu₃⟩ := (ScaleLimit.pos.and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).and
    ((ScaleLimit.mul_small (2*H.M) hr).and
    ((ScaleLimit.mul_small (H.L*(2*H.M)/H.μ) hr).and (ScaleLimit.mul_small b hc))))).exists
  have hsub := hur.2.le.trans hs.2.le
  refine ⟨u,hu,hsub,fun i hi δ hδ hd e he t ht => ?_⟩
  have hx' : |loc X (D i) e t - (D i).a| ≤ r := by
    rw [loc,add_sub_cancel_left]
    have hc'' : dist (e*t) 0 < c := by
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1,mul_comm]
      exact (mul_le_mul ht.2 he (abs_nonneg e) hb.le).trans_lt hu₃
    simpa [hx,Real.dist_eq] using (hc' hc'').le
  have he' := he.trans hsub
  have hw : ‖F.W i δ e t - (D i).w₀‖ ≤ r := by
    apply (F.drift hi hδ he' ht.1 fun _ h => (F.interior hi hδ he' h.1).le).trans
    rw [mul_div_assoc]
    have := hδ.1
    apply (mul_le_of_le_one_left (by positivity) (he'.trans H.small)).trans
    rw [← mul_assoc,← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans hu₂.le
  have hy := F.flat hi hδ he' ht.1
  have hx'' := H.fast_error hi hs.2.le hx' (he.trans hur.2.le) hw
    (hy.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans hu₁.le))
  refine ⟨_,(F.y_deriv i δ e t).const_smul δ⁻¹,?_⟩
  rw [scaled,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hδ.1)]
  apply (mul_le_mul_of_nonneg_left (hx''.trans (mul_le_mul_of_nonneg_left hy (by positivity)))
    (inv_nonneg.mpr hδ.1.le)).trans
  rw [← mul_assoc (H.L*r),mul_comm _ δ,inv_mul_cancel_left₀ hδ.1.ne',mul_right_comm H.L r]
  exact hη'.le

theorem enters (hx : X 0 = 0) :
    ∃ u > 0, u ≤ H.r ∧ ∀ i ∈ K, ∀ δ, H.Tiny δ → δ ≤ u →
      ∀ e, |e| ≤ u → Enters (F.Y i δ e) 0 δ ∧ (∀ t > 0, ‖F.Y i δ e t‖ < δ) := by
  let p (i : Vec q) := ((D i).A₀ (D i).a,(D i).θ)
  have hc : ContinuousOn p K :=
    (R.base.linear_cont.comp (f := fun i => (i,(D i).a))
      (continuousOn_id.prodMk R.base.entry_cont) (fun i hi => ⟨hi,
        left_mem_Icc.mpr (R.base.entry i hi).order.le⟩)).prodMk R.base.angle
  have hk := R.base.compact.image_of_continuousOn hc
  have hl : Tendsto (fun t : ℝ => 2*H.M*Real.exp (-H.μ*t)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos H.damping))).const_mul (2*H.M)
  obtain ⟨b,hb,hb'⟩ := (eventually_atTop.1
    ((eventually_gt_atTop 0).and (hl.eventually (gt_mem_nhds zero_lt_one)))) |>.imp
      (fun b h => And.intro (h b le_rfl).1 (fun t ht => (h t ht).2))
  obtain ⟨η,hη,ht⟩ := Layer.exclude hk (by
      rintro _ ⟨i,hi,rfl⟩
      exact (R.base.entry i hi).inward) (by
      rintro _ ⟨i,hi,rfl⟩ t ht
      exact (R.base.entry i hi).transient ht) (by
      rintro _ ⟨i,hi,rfl⟩
      exact (R.base.entry i hi).unit) H.M b hb
  obtain ⟨u,hu,hs,hh⟩ := F.approx hx hb hη
  refine ⟨u,hu,hs,fun i hi δ hδ hd e he => ?_⟩
  have h₁ (t) (ht : b ≤ t) : ‖F.scaled i δ e t‖ < 1 := by
    apply lt_of_mul_lt_mul_left _ hδ.1.le
    rw [← F.scaled_norm i hδ]
    apply (F.damped hi hδ (he.trans hs) (hb.le.trans ht)).trans_lt
    rw [mul_comm _ δ,mul_assoc]
    exact mul_lt_mul_of_pos_left (hb' t ht) hδ.1
  obtain ⟨⟨a,ha,h₂⟩,h₃⟩ := ht (p i) (mem_image_of_mem p hi)
    ((D i).lam (D i).a+H.μ) (by linarith only [H.start hi,H.damping])
    (H.metric _ hi) _ (F.scaled_init i hδ e) (hh i hi δ hδ hd e he) h₁
  refine ⟨⟨?_,a,ha,?_⟩,fun t ht => ?_⟩
  · rw [F.scaled_norm i hδ,F.scaled_init i hδ,(R.base.entry i hi).unit,mul_one]
  · intro s hs t ht hst
    dsimp only
    rw [F.scaled_norm i hδ,F.scaled_norm i hδ]
    exact mul_lt_mul_of_pos_left (h₂ hs ht hst) hδ.1
  rw [F.scaled_norm i hδ]
  exact mul_lt_of_lt_one_right hδ.1 (h₃ t ht)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
