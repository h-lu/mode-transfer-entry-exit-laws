module

public import Statement
public import Proofs.PerronCenter
public import Proofs.ShotRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Applying the center construction at a nonlinear contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Feedback
open Perron
variable {s j p i k : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
    {V : Data → Vec s}

def origin (D : Feedback s) : Data := ((D.P.b,0),0)

def remainder (D : Feedback s) (z : Space s) :=
  D.field (D.P.b+z.1.1) z.2 z.1.2 - D.P.A 0 D.P.b z.2

theorem no_linear_part {g : Space s → Vec s} (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x, g (x,0) = 0) (hy : HasFDerivAt (𝕜 := ℝ) (fun y => g (0,y)) 0 0) :
    fderiv ℝ g 0 = 0 := by
  let L := ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Vec s)
  let R := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Vec s)
  have he : HasFDerivAt (𝕜 := ℝ) (g ∘ L) 0 0 := by
    have hh : g ∘ L = fun _ => (0:Vec s) := funext hz
    rw [hh]
    exact hasFDerivAt_const _ _
  have hd := hg.differentiable (by simp)
  have hl := ((hd _).hasFDerivAt.comp 0 L.hasFDerivAt).unique he
  have hr := ((hd _).hasFDerivAt.comp 0 R.hasFDerivAt).unique hy
  rw [map_zero] at hl hr
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  have hh : (x,y) = L x + R y := by simp [L,R]
  rw [hh,map_add,← ContinuousLinearMap.comp_apply,← ContinuousLinearMap.comp_apply
    (fderiv ℝ g 0) R,hl,hr]
  simp

namespace Admissible
variable (h : D.Admissible fromU)
include h

theorem vanish_near :
    ∀ᶠ z in 𝓝 (D.P.b,(0:ℝ)), 0 ≤ z.2 →
      D.N z.1 0 z.2 = 0 ∧ fderiv ℝ (D.nonlin z.1 z.2) 0 = 0 := by
  obtain ⟨r,hr,hv⟩ := h.localN
  obtain ⟨u,hu,hs⟩ := hv.2
  filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (by linarith :
    D.P.b-r < D.P.b) (by linarith : D.P.b < D.P.b+r)),
    continuousAt_snd.eventually (gt_mem_nhds hu)] with z hx he hz
  have hm := hs _ hx _ ⟨hz,he.le⟩
  constructor
  · apply norm_eq_zero.mp
    change ‖D.nonlin z.1 z.2 0‖ = _
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),show iteratedFDeriv ℝ 0 (D.nonlin z.1 z.2) 0 = 0
      from hm 0 (Nat.zero_le _),norm_zero]
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_one,show iteratedFDeriv ℝ 1 (D.nonlin z.1 z.2) 0 = 0
    from hm 1 h.order,norm_zero]

theorem raw_near : SmoothNear D.remainder {0} := by
  obtain ⟨r,hr,hv⟩ := h.localN
  have hh : ∀ᶠ z in 𝓝 (0:Space s), ContDiffAt ℝ ∞ D.remainder z := by
    have ha : ContinuousAt (fun z : Space s => (z.1.2,D.P.b+z.1.1)) 0 := by fun_prop
    have hn : ContinuousAt (fun z : Space s => (D.P.b+z.1.1,z.2,z.1.2)) 0 := by fun_prop
    have h₁ := h.regular.matrix.eventually (x := (0,D.P.b)) ⟨rfl,h.regular.center⟩
    have h₂ := hv.1.eventually (x := (D.P.b,0,0)) ⟨⟨by linarith,by linarith⟩,rfl,rfl⟩
    filter_upwards [ha.eventually (by simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using h₁),
      hn.eventually (by simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using h₂)] with z hA hN
    exact (((hA.comp z (f := fun z : Space s => (z.1.2,D.P.b+z.1.1)) (by fun_prop)).clm_apply
      contDiffAt_snd).add (hN.comp z (f := fun z : Space s => (D.P.b+z.1.1,z.2,z.1.2))
        (by fun_prop))).sub (contDiffAt_const.clm_apply contDiffAt_snd)
  exact SmoothNear.of_eventually (by simpa using hh)


theorem raw_tangent : HasFDerivAt (𝕜 := ℝ) (fun y => D.remainder (0,y)) 0 0 := by
  have hd : ContDiffAt ℝ ∞ (D.nonlin D.P.b 0) 0 := by
    obtain ⟨r,hr,hv⟩ := h.localN
    exact (hv.1.at_point (x := (D.P.b,0,0)) ⟨⟨by linarith,by linarith⟩,rfl,rfl⟩).comp
      (0:Vec s) (f := fun y => (D.P.b,y,0)) (by fun_prop)
  have hi := (hd.differentiableAt (by simp)).hasFDerivAt
  rw [(h.vanish_near.self_of_nhds le_rfl).2] at hi
  have hg : (fun y => D.remainder (0,y)) = D.nonlin D.P.b 0 := by
    ext y
    simp [remainder,field,nonlin]
  rwa [hg]

theorem extend_remainder :
    ∃ g : Space s → Vec s, ContDiff ℝ ∞ g ∧ (∀ x, g (x,0) = 0) ∧ fderiv ℝ g 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0:Space s), 0 ≤ z.1.2 → g z = D.remainder z := by
  obtain ⟨f,hf,_,U,hu,hU,he⟩ := Flow.extend isCompact_singleton h.raw_near
  let g := fun z : Space s => f z - f (z.1,0)
  have hg : ContDiff ℝ ∞ g := hf.sub (hf.comp (f := fun z : Space s => (z.1,0)) (by fun_prop))
  have hz (x) : g (x,0) = 0 := sub_self _
  have ht : ∀ᶠ z in 𝓝 (0:Space s), 0 ≤ z.1.2 → g z = D.remainder z := by
    have hm := hu.mem_nhds (hU (mem_singleton 0))
    have ha : Tendsto (fun z : Space s => (z.1,(0:Vec s))) (𝓝 0) (𝓝 (0:Space s)) :=
      (show Continuous (fun z : Space s => (z.1,(0:Vec s))) by fun_prop).tendsto _
    have hb : Tendsto (fun z : Space s => (D.P.b+z.1.1,z.1.2)) (𝓝 0) (𝓝 (D.P.b,0)) := by
      simpa using (show Continuous (fun z : Space s => (D.P.b+z.1.1,z.1.2)) by fun_prop).tendsto 0
    filter_upwards [hm,ha.eventually (eventually_mem_set.mpr hm),
      hb.eventually h.vanish_near] with z hf ha hv h'
    have hi : D.remainder (z.1,0) = 0 := by
      simp only [remainder,field,map_zero,(hv h').1,add_zero,sub_zero]
    rw [show g z = f z - f (z.1,0) from rfl,he hf,he ha,hi,sub_zero]
  refine ⟨g,hg,hz,no_linear_part hg hz (h.raw_tangent.congr_of_eventuallyEq ?_),ht⟩
  have hh : Tendsto (fun y => ((0:ℝ × ℝ),y)) (𝓝 (0:Vec s)) (𝓝 (0:Space s)) :=
    (show Continuous (fun y : Vec s => ((0:ℝ × ℝ),y)) by fun_prop).tendsto _
  exact (hh.eventually ht).mono fun _ hy => hy le_rfl

def split : Split s where
  A := D.P.A 0 D.P.b
  v := D.r₀ D.P.b
  w := D.l₀ D.P.b
  simple := by
    have hh := (h.regular.data h.regular.center).1
    rwa [h.regular.stationary] at hh
  line := ⟨h.eigen,by rw [r₀,norm_smul,Real.norm_eq_abs,h.orient,
    (h.regular.data h.regular.center).2.1.2,one_mul]⟩

end Admissible
end Feedback
end ReturnLaws
