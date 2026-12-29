module

public import Statement
public import Proofs.ExteriorDomain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## All accumulation points of the exterior coefficients have a simple real leader -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open scoped Real
open Window

def compatible (m : ℕ) (c : ℝ) (u : Angle) : Prop :=
  Real.cos u.2.1 * (u.2.2-c) = u.1^m * Real.sin u.2.1

theorem sweep_compatible (m : ℕ) (c r t : ℝ) : compatible m c (sweep m c r t) := by
  simp only [compatible,sweep,Real.sin_arctan,Real.cos_arctan]
  ring

theorem incompatible_near {d : Angle} (h : ¬compatible m x d) :
    ∀ᶠ u in 𝓝 d, ¬compatible m x u := by
  have he : IsClosed {u : Angle | compatible m x u} :=
    isClosed_eq (f := fun u : Angle => Real.cos u.2.1 * (u.2.2-x))
      (g := fun u => u.1^m * Real.sin u.2.1) (by fun_prop) (by fun_prop)
  exact he.isOpen_compl.mem_nhds h

theorem angular_left (G : Graded n g 0) (k m J : ℕ) (r x : ℝ) :
    G.angular k m J (r,-(π/2),x) = -G.D₀ x := by
  simp [angular,Real.sin_neg,Real.cos_neg]
  ext v i; simp

theorem angular_right (G : Graded n g 0) (k m J : ℕ) (r x : ℝ) :
    G.angular k m J (r,π/2,x) = G.D₀ x := by
  simp [angular]

theorem Powers.angular_leader (hp : G.Powers k m J a b)
    (hw : Arrangement (G.modelLimit k m J) ws) (hy : (y,x) ∈ angles ws a b)
    (he : compatible m G.c (0,y,x)) :
    Leader (G.angular k m J (0,y,x)) (absc (G.angular k m J (0,y,x))) 0 := by
  have hx := (hp.short.2 _ hy.1.2).1
  rcases hy.1.1.1.eq_or_lt with h|hl
  · have hv := hx.2.2
    rw [show y = _ from h.symm,angular_left,hv.absc_eq]
    exact hv
  rcases hy.1.1.2.eq_or_lt with h|hr
  · have hv := hx.2.1
    rw [show y = _ from h,angular_right,hv.absc_eq]
    exact hv
  have hf : y ∈ Ioo (-(π/2)) (π/2) := ⟨hl,hr⟩
  have ht := Real.cos_pos_of_mem_Ioo hf
  simp only [compatible,zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul] at he
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht.ne')
  have ha := (Real.arctan_tan hf.1 hf.2).symm
  have hb := hw.leader (angle_outside hy ha)
  have hj : G.angular k m J (0,y,x) = Real.cos y • G.modelLimit k m J (Real.tan y) := by
    rw [hp.limit_eq,hc,angular,smul_add,smul_smul,Real.tan_eq_sin_div_cos,
      mul_div_cancel₀ _ ht.ne']
  rw [hj]
  exact leader_scale hb ht

end Graded
end ReturnLaws
