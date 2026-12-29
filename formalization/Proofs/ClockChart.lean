module

public import Statement
public import Proofs.ClockExit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The two clock observables on the same invariant graph -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

def observable (P : Timer s) (G : Graph s) (e x m : ℝ) := P.k x (G.Y e x m) e - P.k x 0 e

theorem Regular.center (hp : P.Regular D fromU) (hd : D.Admissible fromU) :
    ContDiffAt ℝ ∞ P.rate (D.P.b,0,0) := by
  have ha : (if fromU then D.P.u else D.P.b) ≤ D.P.b := by
    split
    · exact hd.regular.span.1.le
    exact le_rfl
  exact hp.1.at_point ⟨right_mem_Icc.mpr ha,rfl,rfl⟩

theorem slope_smooth (hp : P.Regular S.D S.fromU) (hd : S.D.Admissible S.fromU) :
    ContDiffAt ℝ ∞ (P.slope S) S.D.P.b := by
  have hh : ContDiffAt ℝ ∞ (fun z : ℝ × Vec s => P.k z.1 z.2 0) (S.D.P.b,0) :=
    (hp.center hd).comp (S.D.P.b,(0:Vec s)) (f := fun z => (z.1,z.2,0)) (by fun_prop)
  have hf : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun y => P.k x y 0) 0) S.D.P.b :=
    hh.fderiv contDiffAt_const (by simp)
  exact hf.clm_apply hd.column_smooth

variable (hp : P.Regular S.D S.fromU) (hd : S.D.Admissible S.fromU)
    (hy : S.D.Chart 6 Y)
include hd hy

theorem axis_coeff :
    ContDiffAt ℝ 4 (fun x => (cover S Y).coeff S 0 x 0) S.D.P.b := by
  have hc : ContDiffAt ℝ 5 (S.D.projection Y) (S.D.base,0) := hy.project_smooth hd
  have hv : ContDiffAt ℝ 4 (fun z => S.D.projection Y (frozen S z)) (S.D.P.b,0) :=
    ContDiffAt.comp _ (g := S.D.projection Y) (f := frozen S)
      (by rw [frozen_center]; exact hc.of_le (by norm_num)) ((frozen_smooth hd).of_le (by simp))
  have ht : ContDiffAt ℝ 4 (fun x : ℝ => (x,(0:ℝ))) S.D.P.b := by fun_prop
  apply (hv.comp S.D.P.b (f := fun x : ℝ => (x,(0:ℝ))) ht).congr_of_eventuallyEq
  exact ht.continuousAt.eventually (slab_zero (coeff_cover hd hy))

include hp

theorem quotient_smooth (hz : (cover S Y).Germ S) : ContDiffAt ℝ 4 (P.Q S (cover S Y)) S.D.P.b := by
  apply ((slope_smooth hp hd).of_le (m := 4) (by simp)).div (axis_coeff hd hy)
  rw [hz.leading]
  exact hd.leading

def model (P : Timer s) (Y : Feedback.Point s → Vec s) (q : Feedback.Point s × ℝ) :=
  P.k q.1.1.1.1 (Y q.1) q.1.1.1.2 - P.k q.1.1.1.1 0 q.1.1.1.2

theorem model_smooth :
    ContDiffAt ℝ 4 (P.model Y) ((S.D.base,0),0) := by
  have hh := (hp.center hd).of_le (m := 4) (by simp)
  have hc : ContDiffAt ℝ 4 (fun q : Feedback.Point s × ℝ =>
      (q.1.1.1.1,Y q.1,q.1.1.1.2)) ((S.D.base,0),0) :=
    contDiffAt_fst.fst.fst.fst.prodMk (((hy.smooth.of_le (m := 4) (by norm_num)).comp
      _ (f := Prod.fst) contDiffAt_fst).prodMk contDiffAt_fst.fst.fst.snd)
  have hn : ContDiffAt ℝ 4 (fun q : Feedback.Point s × ℝ =>
      (q.1.1.1.1,(0:Vec s),q.1.1.1.2)) ((S.D.base,0),0) := by fun_prop
  exact (ContDiffAt.comp ((S.D.base,(0:ℝ)),(0:ℝ)) (g := P.rate) (f := fun q =>
    (q.1.1.1.1,Y q.1,q.1.1.1.2)) (by simp only [hy.axis.self_of_nhds]; exact hh) hc).sub
    (hh.comp ((S.D.base,(0:ℝ)),(0:ℝ)) (f := fun q =>
      (q.1.1.1.1,(0:Vec s),q.1.1.1.2)) hn)


theorem observable_expanded :
    Expanded (P.observable (cover S Y)) 2 (S.D.P.b,0) :=
  expand (W := P.model Y) hd (model_smooth hp hd hy)
    (Eventually.of_forall fun _ => rfl)

theorem g_expanded (hz : (cover S Y).Germ S) :
    Expanded (P.g S (cover S Y)) 2 (S.D.P.b,0) := by
  have hc : ContDiffAt ℝ 5 (S.D.projection Y) (S.D.base,0) := hy.project_smooth hd
  apply expand (W := fun q =>
    P.model Y q - P.Q S (cover S Y) q.1.1.1.1*q.1.2*S.D.projection Y q.1) hd
  · exact (model_smooth hp hd hy).sub
      ((((quotient_smooth hp hd hy hz).comp ((S.D.base,(0:ℝ)),(0:ℝ))
        (f := fun q : Feedback.Point s × ℝ => q.1.1.1.1) contDiffAt_fst.fst.fst.fst).mul contDiffAt_fst.snd).mul
          ((hc.of_le (m := 4) (by norm_num)).comp ((S.D.base,(0:ℝ)),(0:ℝ))
            (f := Prod.fst) contDiffAt_fst))
  filter_upwards [coeff_cover hd hy] with z hh
  simp only [slice,g,hh]
  rfl

omit hd hy hp in
theorem exists_chart (hp : P.Regular D fromU) (hd : D.Admissible fromU) :
    ∃ G : Graph s, let S : Shot s := ⟨D,fromU,0,0⟩
      G.Germ S ∧ ContDiffAt ℝ 4 (P.Q S G) D.P.b ∧
      Expanded (P.observable G) 2 (D.P.b,0) ∧ Expanded (P.g S G) 2 (D.P.b,0) := by
  obtain ⟨Y,hy⟩ := hd.chart (order D) (by unfold order; omega)
  let S : Shot s := ⟨D,fromU,0,0⟩
  have hh := cover_germ (S := S) hd hy
  have ha : D.Chart 6 Y := hy.mono (by unfold order; omega)
  exact ⟨_,hh,quotient_smooth hp hd ha hh,observable_expanded (S := S) hp hd ha,
    g_expanded hp hd ha hh⟩

end Timer
end ReturnLaws
