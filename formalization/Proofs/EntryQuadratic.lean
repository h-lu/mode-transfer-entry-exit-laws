module

public import Statement
public import Proofs.AdjointPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Quadratic decay for the actual nonlinear remainder at the displaced slow value -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}


def average (R : Plant K D γ ρ) (z : Site q d × Vec n) :=
  Layer.mean R.force (z,(z.1,0))

theorem average_cd (R : Plant K D γ ρ) : ContDiff ℝ ∞ R.average :=
  (Layer.mean_cd R.force_cd).comp (contDiff_id.prodMk (contDiff_fst.prodMk contDiff_const))

theorem average_apply (R : Plant K D γ ρ) (z : Site q d × Vec n) :
    R.average z (0,z.2) = R.pulse z := by
  have h := Layer.mean_apply R.force_cd z (z.1,0)
  rw [show z - (z.1,0) = (0,z.2) by ext <;> simp] at h
  exact h

theorem average_zero (R : Plant K D γ ρ) (z : Site q d) (y : Vec n) :
    (R.average (z,0) (0,y)).2 = R.matrix (z,0) y := by
  change (Layer.mean R.force ((z,(0:Vec n)),(z,0)) (0,y)).2 = _
  rw [Layer.mean_zero]
  let G (u : Vec n) := (z,u)
  have hg := (hasFDerivAt_const (𝕜 := ℝ) z (0:Vec n)).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) (0:Vec n))
  have hh := ((R.force_cd.differentiable (by simp) (z,0)).hasFDerivAt.comp
    (f := G) 0 hg).snd
  exact (DFunLike.congr_fun hh.fderiv y).symm

namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk X)

def endpoint (δ : ℝ) : Field (Vec q) (Site q d × Vec n) :=
  fun i t e => ((location D X i t e,F.terminal i δ e),0)

def correction (δ : ℝ) : Field (Vec q) (Vec n) :=
  fun i t e => (F.field δ i t e).2 - R.matrix (F.endpoint δ i t e) (F.quick δ i t e)

theorem endpoint_bound (hδ : H.Tiny δ) (hb : BoundedStop X) :
    Bound H.zone (F.endpoint δ) := by
  have hl : Bound H.zone (location D X) := by
    obtain ⟨C,hC,h⟩ := F.data_bound hδ
    exact ⟨C,hC,fun i hi t ht e he => (norm_fst_le (F.data δ i t e).1).trans
      ((norm_fst_le _).trans (h i hi t ht e he))⟩
  exact (hl.pair (F.final_bound hδ hb)).pair
    ⟨1,one_pos,fun _ _ _ _ _ _ => by simp⟩

theorem endpoint_twin (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Twin H.zone k H.rate (F.data δ) (F.endpoint δ) := by
  have hh := F.jets hδ hb k
  have hw : Twin H.zone k H.rate (F.slow δ) (F.finalField δ) := by
    refine ⟨hh.1,F.final_jet hδ hb k,?_⟩
    apply ((Jet.zero H.zone k H.rate).sub (F.tail_jet hδ hb k)).congr
    intro i _ t _ e _
    exact zero_sub _ |>.trans (neg_sub _ _)
  exact ((Twin.same H.rate (F.location_jet hb k)).pair hw).pair
    (Twin.null hh.2 (fun _ hi => H.rate_le hi))

theorem correction_eq (δ : ℝ) (i : Vec q) (t e : ℝ) :
    ((R.average (F.data δ i t e) - R.average (F.endpoint δ i t e))
      (0,F.quick δ i t e)).2 = F.correction δ i t e := by
  rw [sub_apply,Prod.snd_sub,endpoint,R.average_zero]
  exact congrArg (fun z => z.2 - R.matrix (F.endpoint δ i t e) (F.quick δ i t e))
    (R.average_apply (F.data δ i t e))

private theorem difference {ι E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ E] [CompleteSpace G]
    {S : Zone ι} {a : ι → ℝ} {f g : Field ι E} {φ : E → E →L[ℝ] G}
    (h : Twin S k a f g) (hf : Bound S f) (hg : Bound S g) (hc : ContDiff ℝ ∞ φ) :
    Jet S k a (fun i t e => φ (f i t e) - φ (g i t e)) :=
  (h.map hf hg hc).delta

theorem correction_jet (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k (H.rate+H.rate) (F.correction δ) := by
  have hh := difference (F.endpoint_twin hδ hb k) (F.data_bound hδ) (F.endpoint_bound hδ hb)
    R.average_cd
  have hp := ((hh.apply ((Jet.zero H.zone k H.rate).pair (F.jets hδ hb k).2)).project
    (ContinuousLinearMap.snd ℝ (Vec d) (Vec n)))
  exact hp.congr fun _ _ _ _ _ _ => F.correction_eq _ _ _ _

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
