module

public import Statement
public import Proofs.PassageOrbit
public import Proofs.Short

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Identification with the canonical reduced chart, including endpoints -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

namespace Atlas
variable {F : Atlas K D}

theorem ready.chartPath (h : F.ready i x w e) :
    (D i).ChartPath w e x (F.path i w e) := by
  refine ⟨F.flow.init _ _ _,fun t ht => ⟨?_,Flow.Solver.Valid.deriv h ht⟩⟩
  exact F.speed _ (h.mono ht).region

theorem ready.eq (h : F.ready i x w e) : (D i).Z x w e = F.path i w e x := by
  have ha := Classical.epsilon_spec (p := (D i).ChartPath w e x) ⟨F.path i w e,h.chartPath⟩
  exact Flow.Solver.Valid.identify h ha.1 (fun t ht => (ha.2 t ht).2) right_mem_uIcc

theorem ready_open (F : Atlas K D) (i : Vec q) :
    IsOpen {z : ℝ × Vec d × ℝ | F.ready i z.1 z.2.1 z.2.2} :=
  F.flow.valid_open.preimage (show Continuous
    (fun z : ℝ × Vec d × ℝ => ((i,z.2.2),(D i).a,z.2.1,z.1)) by fun_prop)

theorem ready.near (h : F.ready i x w e) :
    ∀ᶠ z : ℝ × Vec d × ℝ in 𝓝 (x,w,e), F.ready i z.1 z.2.1 z.2.2 :=
  (F.ready_open i).eventually_mem h

theorem ready.path_eq (h : F.ready i x w e) :
    (fun t => (D i).Z t w e) =ᶠ[𝓝 x] F.path i w e := by
  have ht : Tendsto (fun t => (t,w,e)) (𝓝 x) (𝓝 (x,w,e)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact (ht.eventually h.near).mono fun _ hu => hu.eq

theorem ready.deriv (h : F.ready i x w e) :
    HasDerivAt (fun t => (D i).Z t w e) ((D i).reduced x ((D i).Z x w e) e) x := by
  rw [h.eq]
  exact (h.chartPath.2 x right_mem_uIcc).2.congr_of_eventuallyEq h.path_eq

theorem ready.linear (h : F.ready i x w e) :
    fderiv ℝ (fun z => (D i).Z x z e) w =
      fderiv ℝ (F.flow.transfer (i,e) (D i).a x) w := by
  have ht : Tendsto (fun z => (x,z,e)) (𝓝 w) (𝓝 (x,w,e)) :=
    continuousAt_const.prodMk_nhds (continuousAt_id.prodMk_nhds continuousAt_const)
  exact EventuallyEq.fderiv_eq (𝕜 := ℝ)
    (show (fun z => (D i).Z x z e) =ᶠ[𝓝 w] F.flow.transfer (i,e) (D i).a x
      from (ht.eventually h.near).mono fun _ hu => hu.eq)

theorem ready.inverse (h : F.ready i x w e) :
    (fderiv ℝ (fun z => (D i).Z x z e) w).IsInvertible := by
  rw [h.linear]
  exact F.flow.invertible _ _ _ _

theorem smooth (F : Atlas K D) (i : Vec q) :
    ContDiff ℝ ∞ (fun z : ℝ × Vec d × ℝ => F.path i z.2.1 z.2.2 z.1) :=
  F.flow.cd (contDiff_const.prodMk contDiff_snd.snd) contDiff_const contDiff_snd.fst contDiff_fst

end Atlas

namespace Package
variable (F : Package K D γ ρ)
include F

theorem ready (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (hw : w ∈ closedBall (D i).w₀ ρ) (he : e ∈ Icc 0 ρ) :
    F.toAtlas.ready i x w e :=
  (F.prepared i hi w hw e ⟨(neg_nonpos.mpr F.radius.le).trans he.1,he.2⟩).mono
    (Icc_subset_uIcc hx)

theorem center (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v) :
    (D i).Z x (D i).w₀ 0 = (D i).z₀ x := by
  have ha := F.base.entry i hi
  have hh := F.ready hi (right_mem_Icc.mpr ha.order.le)
    (mem_closedBall_self F.radius.le) (left_mem_Icc.mpr F.radius.le)
  exact (hh.mono (Icc_subset_uIcc hx)).eq.trans (hh.match_axis ha hx).symm

theorem chart (hi : i ∈ K) : (D i).Chart ρ := by
  constructor
  · refine ⟨_,F.toAtlas.ready_open i,fun _ hz => F.ready hi hz.1 hz.2.1 hz.2.2,?_⟩
    exact (F.toAtlas.smooth i).contDiffOn.congr (fun _ hz => hz.eq)
  intro w hw e he
  have ha := F.base.entry _ hi
  have hh := F.ready hi (right_mem_Icc.mpr ha.order.le) hw he
  refine ⟨⟨?_,?_⟩,?_⟩
  · dsimp only
    rw [(hh.mono left_mem_uIcc).eq]
    exact F.flow.init _ _ _
  · intro t ht
    have ht' := hh.mono ht
    exact ⟨by dsimp only; rw [ht'.eq]; exact F.speed _ ht'.region,ht'.deriv⟩
  intro t ht
  have ht' := F.ready hi ht hw he
  refine ⟨inversePair_iff.mpr ht'.inverse,?_,?_,?_⟩
  · rintro rfl rfl
    exact F.center hi ht
  · rw [Passage.F,ht'.eq,F.zero _ hi _ _ _ he.1 ht'.region,smul_zero]
  · simp only [G,k,reduced,sub_self,map_zero]

end Package
end Passage
end ReturnLaws
