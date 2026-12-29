module

public import Statement
public import Proofs.PhysicalComplement
public import Proofs.GradeScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Reduction data on the whole compact interval at arbitrary fixed order -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def movingBasis (G : Graded n g 0) (J : ℕ) (e x : ℝ) :=
  G.frameAt J (0,e,x)

def movedMatrix (G : Graded n g 0) (J : ℕ) (e x : ℝ) := G.transformed J (0,e,x)
def movedFlow (G : Graded n g 0) (J : ℕ) (e : ℝ) :=
  normEvol (G.movedMatrix J e) (G.principalRate J e) e

structure OrderData (G : Graded n g 0) (J : ℕ) (a b e C : ℝ) : Prop where
  pos : 0 < e
  cost : 0 < C
  valid : Valid g (G.A 0) (G.R 0) J a b e
  cont : ContinuousOn (G.A 0 e) (Icc a b)
  regular : ∀ x ∈ Icc a b, G.Regular J (0,e,x)
  bases : ∀ x ∈ Icc a b, Near (G.movingBasis J e x) (G.R 0 x) e C ∧
    Near (G.movingBasis J e x).inverse (G.R 0 x).inverse e C
  error : ∀ x ∈ Icc a b, ‖G.movedMatrix J e x - G.blocks J e x‖ ≤ C*e^(J+1)

namespace Short
variable (hs : G.Short k a b)
include hs

theorem near_bases (J : ℕ) :
    ∀ᶠ C in atTop, Small fun e => ∀ x ∈ Icc a b,
      Near (G.movingBasis J e x) (G.R 0 x) e C ∧
      Near (G.movingBasis J e x).inverse (G.R 0 x).inverse e C := by
  let T := fun q : Param => G.movingBasis J q.2
  have hT (x) (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ (Function.uncurry T) (0,x) :=
    ((hs.near hx J).self_of_nhds.2 J le_rfl).basis_smooth.comp ((0:Param),x)
      (f := fun p => (0,p.1.2,p.2)) (by fun_prop)
  have hi (x) (hx : x ∈ Icc a b) :
      ContDiffAt ℝ ∞ (Function.uncurry (fun q x => (T q x).inverse)) (0,x) :=
    ((hs.near hx J).self_of_nhds.2 J le_rfl).invertible.contDiffAt_map_inverse.comp
      ((0:Param),x) (f := Function.uncurry T) (hT x hx)
  have ht : Tendsto (fun e : ℝ => ((0:ℝ),e)) (𝓝[>] 0) approach :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds ScaleLimit.id_zero,ScaleLimit.pos⟩
  filter_upwards [near_strip hT,near_strip hi] with C hc hd
  filter_upwards [ht.eventually hc,ht.eventually hd] with e hu hv x hx
  simpa only [T,frozen,movingBasis,frameAt_zero] using And.intro (hu x hx) (hv x hx)

theorem order_data (J : ℕ) : ∀ᶠ C in atTop, Small fun e => G.OrderData J a b e C := by
  obtain ⟨L,_,hl⟩ := hs.window_scale
  have ht := chain_scales hl
  let ζ := 1/(k:ℝ)
  have ha : Small fun e => ContinuousOn (G.A 0 e) (Icc a b) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hA,_⟩ := hs.1
    obtain ⟨r,hr,hh⟩ := tube_args (P := fun p => ContDiffAt ℝ ∞ G.generator p)
      (fun _ hx => hA.eventually ⟨rfl,rfl,hx⟩)
    filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds hr)]
      with e he he' x hx
    have hu := (hh 0 (mem_ball_self hr) e ⟨he.le,he'.le⟩ x hx).self_of_nhds
    exact (hu.continuousAt.comp (x := x) (f := fun t => (0,e,t)) (by fun_prop)).continuousWithinAt
  filter_upwards [hs.near_bases J,hs.full_error J ζ L,eventually_gt_atTop (0:ℝ)] with C hc hd hC
  filter_upwards [ScaleLimit.pos,ha,hc,ht.eventually hd,ht.eventually (hs.reduce ζ L J),
    ht.eventually (hs.all_regular J ζ L)] with e he hA hb hr hv hu
  exact ⟨he,hC,hv,hA,fun x hx => hu x hx e ⟨he.le,le_rfl⟩,hb,hr⟩

end Short

end Graded
end ReturnLaws
