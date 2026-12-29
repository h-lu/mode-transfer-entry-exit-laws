module

public import Statement
public import Proofs.PhysicalGap
public import Proofs.PhysicalTransit
public import Proofs.GradeFullJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds and superpolynomial decay for the entire lower block -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def principalRate (G : Graded n g 0) (J : ℕ) (e : ℝ) := absc ∘ G.star J 0 e

def bottom (G : Graded n g 0) (J : ℕ) (e x : ℝ) := G.lower J (0,e,x)
def blocks (G : Graded n g 0) (J : ℕ) (e x : ℝ) := G.fullPoly J (0,e,x)
def bottomFlow (G : Graded n g 0) (J : ℕ) (e : ℝ) :=
  normEvol (G.bottom J e) (G.principalRate J e) e
def blockFlow (G : Graded n g 0) (J : ℕ) (e : ℝ) :=
  normEvol (G.blocks J e) (G.principalRate J e) e

namespace Short
variable (hs : G.Short k a b)
include hs

theorem bottom_smooth (hx : x ∈ Icc a b) (J : ℕ) (e : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (G.bottom J)) (e,x) :=
  (((hs.near hx J).self_of_nhds.2 J le_rfl).lower_smooth e).comp (e,x)
    (f := fun p => ((0:Vec 0),p)) (by fun_prop)

theorem principal_cont (hx : x ∈ Icc a b) (J : ℕ) (e : ℝ) :
    ContinuousAt (Function.uncurry (G.principalRate J)) (e,x) :=
  (absc_continuous G.dim_pos).continuousAt.comp (x := (e,x))
    (f := Function.uncurry (G.star J 0)) ((hs.reduced_near hx J e).self_of_nhds.continuousAt.comp
      (f := fun p => ((0:Vec 0),p)) (x := (e,x)) (by fun_prop))

theorem star_rate_cont (J : ℕ) (e : ℝ) : ContinuousOn (G.principalRate J e) (Icc a b) :=
  (absc_continuous G.dim_pos).comp_continuousOn (hs.star_cont J e)

theorem blocks_cont (J : ℕ) (e : ℝ) : ContinuousOn (G.blocks J e) (Icc a b) := by
  intro x hx
  exact ((((hs.near hx J).self_of_nhds.2 J le_rfl).fullPoly_smooth e).continuousAt.comp
    (x := x) (f := fun y => (0,e,y)) (by fun_prop)).continuousWithinAt

theorem bottom_cont (J : ℕ) (e : ℝ) : ContinuousOn (G.bottom J e) (Icc a b) :=
  fun x hx => ((hs.bottom_smooth hx J e).continuousAt.comp (x := x)
    (f := fun y => (e,y)) (by fun_prop)).continuousWithinAt

theorem bottom_gap (hx : x ∈ Icc a b) (J : ℕ) :
    Below (G.bottom J 0 x - G.principalRate J 0 x • (1:Op (n-g))) 0 := by
  simp only [bottom,lower,fullPoly_zero,principalRate,Function.comp_apply,star_zero]
  intro z hz
  obtain ⟨w,hw,he⟩ := absc_attained G.dim_pos (groupBlock g (G.baseMat 0 x))
  have ht := (hs.2 x hx).2 w hw _ ((spectral_shift _ _ _).mp hz)
  rw [Complex.add_re,Complex.ofReal_re,he] at ht
  linarith only [ht]

theorem bottom_bound (J d : ℕ) (hh : 0 < h) :
    ∃ C > 0, Small fun e => (OnPairs a b fun s t => ‖G.bottomFlow J e t s‖ ≤ C) ∧
      ∀ u v, G.Ends a b h u v → ‖G.bottomFlow J e v u‖ ≤ e^d := by
  obtain ⟨C,hC,δ,hδ,hs'⟩ := decay_strip (F := G.bottom J) (μ := G.principalRate J)
    (a := a) (b := b) (fun _ hx => (hs.bottom_smooth hx J 0).continuousAt)
    (fun _ hx => hs.principal_cont hx J 0) (fun _ hx => hs.bottom_gap hx J)
    (fun e => ⟨hs.bottom_cont J e,hs.star_rate_cont J e⟩)
  refine ⟨C,hC,?_⟩
  filter_upwards [ScaleLimit.pos,hs',ScaleLimit.exponential (mul_pos hδ hh) C d] with e he hr hd
  constructor
  · intro s hs t ht
    exact (hr _ hs _ ht).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg hδ.le (sub_nonneg.mpr ht.1))) he.le)))
  intro u v hu
  rw [Real.rpow_natCast] at hd
  apply (hr u (hu.sub (left_mem_Icc.mpr (hu.lt hh).le)) v ⟨(hu.lt hh).le,hu.2.2⟩).trans
  apply le_trans _ hd.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hu.1.2,hu.2.1,hh]) hδ.le))
    he.le)) hC.le

end Short

end Graded
end ReturnLaws
