module

public import Statement
public import Proofs.PassageChart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## From slow displacement to elapsed physical time -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

structure Clock (a b : ℝ) (f : ℝ → ℝ) where
  time : ℝ → ℝ
  zero : time a = 0
  mono : StrictMono time
  slope : ∀ t ∈ Icc a b, HasDerivAt time (f t) t
  inverse : ∀ t ∈ Icc a b, HasDerivAt (Function.invFun time) (f t)⁻¹ (time t)

theorem build_clock {f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 < f t) : Nonempty (Clock a b f) := by
  let g := fun t => f (projIcc a b hab t)
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  let T := fun t => ∫ s in a..t, g s
  have hd (t) : HasDerivAt T (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have ht : ContDiff ℝ 1 T := contDiff_one_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,by rwa [show deriv T = g from funext fun t => (hd t).deriv]⟩
  have hm : StrictMono T := strictMono_of_deriv_pos (fun t => by
    rw [(hd t).deriv]
    exact hp _ (projIcc a b hab t).2)
  have hu (t) (hx : t ∈ Icc a b) : g t = f t := by simp only [g,projIcc_of_mem hab hx]
  refine ⟨⟨T,by simp [T],hm,fun t hx => (hu t hx) ▸ hd t,?_⟩⟩
  intro t hx
  have hv : HasStrictDerivAt T (f t) t := by
    rw [← hu t hx,← (hd t).deriv]
    exact ht.hasStrictDerivAt (by simp)
  have hf := (hp t hx).ne'
  apply (hv.to_localInverse hf).hasDerivAt.congr_of_eventuallyEq
  filter_upwards [hv.eventually_right_inverse hf] with y hy
  exact (congrArg (Function.invFun T) hy.symm).trans (Function.leftInverse_invFun hm.injective _)

namespace Clock
variable {f : ℝ → ℝ} (D : Clock a b f)

theorem value (ht : t ∈ Icc 0 (D.time b)) :
    Function.invFun D.time t ∈ Icc a b ∧ D.time (Function.invFun D.time t) = t := by
  have h : D.time a ≤ t := D.zero.le.trans ht.1
  have hab := D.mono.le_iff_le.mp (h.trans ht.2)
  have hc : ContinuousOn D.time (Icc a b) :=
    fun u hu => (D.slope _ hu).continuousAt.continuousWithinAt
  obtain ⟨x,hx,rfl⟩ := intermediate_value_Icc hab hc (show t ∈ Icc (D.time a) (D.time b) from ⟨h,ht.2⟩)
  rw [Function.leftInverse_invFun D.mono.injective x]
  exact ⟨hx,rfl⟩

end Clock

theorem path_chain {f : ℝ → Vec d → Vec d} {W : ℝ → Vec d} {v z : Vec d}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x,W x))
    (hx : HasDerivAt (fun t => f t (W x)) z x) (hw : HasDerivAt W v x) :
    HasDerivAt (fun t => f t (W t)) (z + fderiv ℝ (f x) (W x) v) x := by
  let L := fderiv ℝ (Function.uncurry f) (x,W x)
  have h₁ : HasDerivAt (fun t => f t (W x)) (L (1,0)) x :=
    hf.hasFDerivAt.comp_hasDerivAt x (l := Function.uncurry f) (l' := L)
      (f := fun t => (t,W x)) ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))
  have h₂ : HasFDerivAt (f x) (L.comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))) (W x) :=
    hf.hasFDerivAt.comp _ (f := fun u => (x,u))
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
  have he : z+fderiv ℝ (f x) (W x) v = L (1,v) := by
    rw [hx.unique h₁,h₂.fderiv]
    change L (1,0) + L (0,v) = L (1,v)
    rw [← map_add]
    simp
  rw [he]
  exact hf.hasFDerivAt.comp_hasDerivAt x (l := Function.uncurry f) (l' := L)
    (f := fun t => (t,W t)) ((hasDerivAt_id' x).prodMk hw)

theorem Chart.lift (h : P.Chart ρ) (hx : x ∈ Icc P.a P.v) (he : e ∈ Icc 0 ρ)
    {W : ℝ → Vec d} (hw : W x ∈ Metric.closedBall P.w₀ ρ)
    (hd : HasDerivAt W (P.G x (W x) y e) x) :
    HasDerivAt (fun t => P.Z t (W t) e)
      (P.k x (W x) y e • P.H x (P.Z x (W x) e) y e) x := by
  let f := fun t u => P.Z t u e
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (x,W x) :=
    (h.1.at_point (show (x,W x,e) ∈ _ from ⟨hx,hw,he⟩)).comp (x,W x)
      (f := fun z : ℝ × Vec d => (z.1,z.2,e)) (by fun_prop)
  have hs := (h.2 _ hw _ he)
  have ht := (hs.1.2 _ (Icc_subset_uIcc hx)).2
  have hm := path_chain (f := f) (hf.differentiableAt (by simp)) ht hd
  let L := fderiv ℝ (fun z => P.Z x z e) (W x)
  have hi : L * L.inverse = 1 := (hs.2 _ hx).1.1
  have hl (z) : L (L.inverse z) = z := by
    change (L*L.inverse) z = z
    rw [hi]
    rfl
  change HasDerivAt _ (P.reduced x (P.Z x (W x) e) e + L (L.inverse _)) x at hm
  rw [hl,add_sub_cancel] at hm
  exact hm

end Passage
end ReturnLaws
