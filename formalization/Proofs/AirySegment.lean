module

public import Statement
public import Proofs.AiryAverage
public import Proofs.AiryCalculus

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Differentiable weighted averages from a moving turning point -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

variable {f g : (Member a b 𝒦) → ℝ → ℝ} {w : ℝ → ℝ}

def segment (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x t : ℝ) :=
  S.turn i + t*(x-S.turn i)

theorem segment_mem (hx : x ∈ S.span i) (ht : t ∈ Icc (0:ℝ) 1) : S.segment i x t ∈ S.span i := by
  have hv := convex_Icc (S.start i) (S.stop i) (S.center i) hx (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul] at hv
  rwa [segment,show S.turn i+t*(x-S.turn i) = (1-t)*S.turn i + t*x by ring]

theorem segment_dx (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x t : ℝ) :
    HasDerivAt (fun y => S.segment i y t) t x := by
  unfold segment
  simpa only [mul_one] using
    (((hasDerivAt_id' x).sub_const (S.turn i)).const_mul t).const_add (S.turn i)

theorem segment_dt (S : Side a b 𝒦) (i : (Member a b 𝒦)) (x t : ℝ) :
    HasDerivAt (S.segment i x) (x-S.turn i) t := by
  unfold segment
  simpa only [one_mul] using
    ((hasDerivAt_id' t).mul_const (x-S.turn i)).const_add (S.turn i)

def avg (S : Side a b 𝒦) (w : ℝ → ℝ) (f : (Member a b 𝒦) → ℝ → ℝ) (i : (Member a b 𝒦)) (x : ℝ) :=
  ∫ t in (0:ℝ)..1, f i (S.segment i x t)*w t

theorem Joint.integrand (hf : S.Joint f) (hw : Continuous w) :
    ContinuousOn (fun p : ((Member a b 𝒦) × ℝ) × ℝ => f p.1.1 (S.segment p.1.1 p.1.2 p.2)*w p.2)
      (S.tube ×ˢ Icc (0:ℝ) 1) := by
  have hc : Continuous (fun p : ((Member a b 𝒦) × ℝ) × ℝ =>
      (p.1.1,S.segment p.1.1 p.1.2 p.2)) := by
    have ht := S.cr
    unfold segment
    fun_prop
  unfold Joint at hf
  exact (hf.comp (hc.continuousOn (s := S.tube ×ˢ Icc (0:ℝ) 1)) (fun _ hp => segment_mem hp.1 hp.2)).mul
    (hw.comp continuous_snd).continuousOn

theorem Joint.avg (hf : S.Joint f) (hw : Continuous w) : S.Joint (S.avg w f) :=
  mean_cont (J := S.tube) (f := fun p t => f p.1 (S.segment p.1 p.2 t)*w t) (hf.integrand hw)

theorem Diff.avg (hf : S.Diff f g) (hw : Continuous w) :
    S.Diff (S.avg w f) (S.avg (fun t => t*w t) g) := by
  have hv := continuous_id'.mul hw
  refine ⟨hf.self.avg hw,hf.slope.avg hv,fun i x hx => ?_⟩
  have hc : Continuous (fun p : ℝ × ℝ => ((i,p.1),p.2)) := by fun_prop
  have hm : MapsTo (fun p : ℝ × ℝ => ((i,p.1),p.2)) (S.span i ×ˢ Icc (0:ℝ) 1)
      (S.tube ×ˢ Icc (0:ℝ) 1) := fun _ hp => hp
  apply mean_deriv (f := fun y t => f i (S.segment i y t)*w t)
    (g := fun y t => g i (S.segment i y t)*(t*w t))
    ((hf.self.integrand hw).comp hc.continuousOn hm)
    ((hf.slope.integrand hv).comp hc.continuousOn hm) _ hx
  intro y hy t ht
  have hd := (hf.dx i _ (segment_mem hy ht)).comp y
    (S.segment_dx i y t).hasDerivWithinAt (fun _ he => segment_mem he ht)
  rw [← mul_assoc]
  exact hd.mul_const _

def Twice.avg (hf : S.Twice f) (hw : Continuous w) : S.Twice (S.avg w f) :=
  ⟨_,_,hf.first.avg hw,hf.second.avg (continuous_id'.mul hw)⟩

end Side

end Airy
end ReturnLaws
