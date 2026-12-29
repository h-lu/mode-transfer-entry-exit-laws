module

public import Statement
public import Proofs.ReturnGeometry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform estimates for the signed branch on its compact amplitude domain -/

set_option synthInstance.maxHeartbeats 180000
namespace Tracking
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F} {M L : ℝ}

structure Control (S : Set E) (f : E → F) (M : ℝ) : Prop where
  pos : 0 < M
  size : ∀ x ∈ S, ‖f x‖ ≤ M
  lip : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ M*‖x-y‖
  deriv : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ M

theorem control (hc : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x) :
    ∀ᶠ M in atTop, Control S f M := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := f)
    (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := fderiv ℝ f)
    (fun _ hx => ((hf _ hx).continuousAt_fderiv (by simp)).continuousWithinAt)
  obtain ⟨C,hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := f) hc (by
    intro x hx
    obtain ⟨c,u,hu,h⟩ := ((hf _ hx).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨c,u,mem_nhdsWithin_of_mem_nhds hu,h⟩)
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop A,eventually_ge_atTop B,
    eventually_ge_atTop (C:ℝ)] with M hp ha hb hc'
  refine ⟨hp,fun _ hx => (hA _ hx).trans ha,?_,fun _ hx => (hB _ hx).trans hb⟩
  intro x hx y hy
  rw [← dist_eq_norm,← dist_eq_norm]
  exact (hC.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hc' dist_nonneg)

end Tracking

namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}

def window (K : Set (Vec q)) (D : Vec q → Passage n d m) (r : ℝ) :=
  pins K D ×ˢ Icc (-r) r

theorem Region.compact (h : R.Region r) : IsCompact (window K D r) :=
  (pins_compact R.base h.side).prod isCompact_Icc

theorem Region.usable (h : R.Region r) {u : Launch q n d × ℝ} (hu : u ∈ window K D r) :
    R.Regular u := h.good _ hu.1 _ (abs_le.mpr hu.2)

/-- Site changes up to one unit away from the frozen site. -/
def shifts (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  (cthickening 1 (Prod.fst '' pins K D)) ×ˢ Icc (-1:ℝ) 1 ×ˢ closedBall (0:Vec n) 2

structure Branch (R : Plant K D γ ρ) (r M : ℝ) : Prop extends R.Region r where
  large : 1 ≤ M
  curve : Tracking.Control (window K D r) R.mechanism.b M
  beam : Tracking.Control (window K D r) R.beam M
  inverse : ∀ a ∈ pins K D, |a.2.1| ≤ M
  nonlinear : Tracking.Control (shifts K D) R.defect M

theorem Region.branch (h : R.Region r) : ∀ᶠ M in atTop, R.Branch r M := by
  have hc : IsCompact (shifts K D) :=
    (((pins_compact R.base h.side).image continuous_fst).cthickening).prod
      (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨A,hA⟩ := (pins_compact R.base h.side).exists_bound_of_continuousOn
    (f := fun a => a.2.1) continuousOn_id.snd.fst
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (1:ℝ),
    Tracking.control (f := R.mechanism.b) h.compact (fun _ hu => (h.usable hu).valid.1),
    Tracking.control (f := R.beam) h.compact (fun _ hu => R.beam_cd (h.usable hu).valid),
    Tracking.control (f := R.defect) hc (fun _ _ => R.defect_cd.contDiffAt)]
    with M hM hm hb hd hf
  exact ⟨h,hm,hb,hd,fun _ ha => (hA _ ha).trans hM,hf⟩

namespace Branch
variable (h : R.Branch r M)
include h

theorem size : R.Size r M := by
  have hh (a) (ha : a ∈ pins K D) : |a.2.1| ≤ M := h.inverse a ha
  exact ⟨h.toRegion,h.large,fun a ha z hz =>
    ⟨hh _ ha,h.curve.size _ ⟨ha,abs_le.mp hz⟩⟩⟩

theorem defect_change {a : Launch q n d} {p : Site q d} (ha : a ∈ pins K D)
    (hz : |z| ≤ r) (hp : ‖p-a.1‖ ≤ 1) :
    let v := R.direction (a,z)
    ‖R.defect (p,z,v)-R.defect (a.1,z,v)‖ ≤ M*‖p-a.1‖ := by
  have hc := (h.good _ ha _ hz).high.le
  have hm := abs_le.mp (hz.trans h.width)
  have hn := mem_closedBall_zero_iff.mpr hc
  have hu : a.1 ∈ Prod.fst '' pins K D := ⟨_,ha,rfl⟩
  have hv := mem_cthickening_of_dist_le p a.1 1 _ hu (by rwa [dist_eq_norm])
  have hh := h.nonlinear.lip (p,z,R.direction (a,z)) ⟨hv,hm,hn⟩
    (a.1,z,R.direction (a,z)) ⟨self_subset_cthickening _ hu,hm,hn⟩
  apply hh.trans_eq
  rw [← dist_eq_norm,Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm]

end Branch
end Plant
end Passage
end ReturnLaws
