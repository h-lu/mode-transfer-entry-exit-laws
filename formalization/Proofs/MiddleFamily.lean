module

public import Statement
public import Proofs.MiddleStrict

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform construction of the comparison on the interval from the short section to u -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

include F in
theorem middle (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hl : 0 < l) (hs : ∀ i ∈ K, (D i).Short X l) :
    ∃ C > 0, ∃ M > 0, ∃ B > 0, ∃ η > 0, Small fun e => ∀ i ∈ K, let P := D i
      P.Middle X δ e (P.a+l) P.u C M B η (Z.slow i δ e) (Z.fast i δ e) (Z.noise X i δ e) := by
  obtain ⟨N,_,hg⟩ := linear_stage hδ (hr.stop hx)
  obtain ⟨M,hM,hm⟩ := (hg.and (eventually_gt_atTop (0:ℝ))).exists
  obtain ⟨L,hL,hc⟩ := R.quadratic
  obtain ⟨η,hη,hu,hb⟩ := R.base.margin hl hs (mul_pos H.damping hl)
  let C := max L H.L
  have hC : 0 < C := lt_max_of_lt_left hL
  let B := LinearStage.bound M * (C*(2*H.r)*H.r)/H.μ + LinearStage.bound M * δ
  have hB : 0 < B := by
    have := H.radius
    have := H.damping
    have := LinearStage.positive hm
    have := hδ.1
    unfold B
    positivity
  refine ⟨C,hC,M,hm,B,hB,η,hη,?_⟩
  filter_upwards [space hC hm hB hη,hM,hb,F.subexp hδ (hr.stop hx) hη,
    Ioo_mem_nhdsGT H.radius] with e he hg hd hv hp i hi
  have ha := R.base.entry i hi
  have ht : e ∈ Ioc 0 H.r := ⟨hp.1,hp.2.le⟩
  have hf := Z.forced F hi hδ (hr.stop hx) ht hc
  have hz := (Z.agrees F (hs _ hi) hp.1 δ).end_bound hr hi hδ hx (hs _ hi) ht hf
    (hg i hi) (hd i hi).1
  have h₀ := (hs i hi).start_mem.1
  refine ⟨he,Icc_subset_Icc h₀ ha.uv,(sub_le_sub ha.uv h₀).trans (hg i hi).data.size,hf,
    (hd i hi).1,(hd i hi).2,hz.1,hz.2.trans ?_,(hv i hi).2.2⟩
  exact slack_mono hp.1 hu

include F in
theorem displaced (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) :
    ‖(D i).star X δ e - (D i).w₀‖ ≤ e*H.r := by
  have hh := F.on_stop hi hδ hx he (le_refl 0)
  rw [F.start_w,mul_zero,Real.exp_zero,mul_one,norm_sub_rev] at hh
  exact hh

include F in
theorem early_tube (hi : i ∈ K) (hδ : H.Tiny δ) (hs : (D i).Short X l)
    (he : e ∈ Ioc 0 H.r) (ht : t ∈ (D i).early l) :
    Z.line i δ e t ∈ (D i).nearby ρ := by
  have hh := (Z.agrees F hs he.1 δ).read he.1 ht
  change (Z.slow i δ e t,Z.fast i δ e t) ∈ _
  rw [hh.1,hh.2]
  exact F.tube hi hδ (by rw [abs_of_pos he.1]; exact he.2) (Short.invert he.1 ht).1

def Inward (δ e : ℝ) :=
  ∀ i ∈ K, Enters (F.Y i δ e) 0 δ ∧ ∀ t > 0, ‖F.Y i δ e t‖ < δ

theorem inward (hx : Stop X H.r) :
    Small fun δ => H.Tiny δ ∧ Small fun e => F.Inward δ e := by
  have hx₀ : Stop.reflect X H.r 0 = 0 := (Stop.pos_arg X le_rfl).trans hx.zero
  obtain ⟨u,hu,_,hb⟩ := F.enters hx₀
  filter_upwards [H.tiny,Ioo_mem_nhdsGT hu] with δ hδ hd
  refine ⟨hδ,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with e he i hi
  exact hb i hi δ hδ hd.2.le e (by rw [abs_of_pos he.1]; exact he.2.le)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
