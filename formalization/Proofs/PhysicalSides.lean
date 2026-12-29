module

public import Statement
public import Proofs.PhysicalDirection
public import Proofs.PhysicalAxes
public import Proofs.PhysicalEntry

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Regular end intervals and the scalar extracted by their frozen projections -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

def groupLine (G : Graded n g 0) (u v : ℝ) := outer (G.ends 0 v).r (G.ends 0 u).l

theorem Short.band (hs : G.Short k a b) (hi : Icc s t ⊆ Icc a b) (hn : G.c ∉ Icc s t)
    (J : ℕ) : Band (G.star J 0) s t := by
  intro x hx
  have ht : ContinuousAt (fun p : ℝ × ℝ => ((0:Vec 0),p)) (0,x) := by fun_prop
  refine ⟨?_,hs.cold_leader (hi hx) (fun h => hn (h ▸ hx)) J⟩
  filter_upwards [ht.eventually (hs.reduced_near (hi hx) J 0)] with p hp
  exact hp.comp p (f := fun p => ((0:Vec 0),p)) (by fun_prop)

structure Sides (G : Graded n g 0) (k J : ℕ) (a b h u v C e : ℝ) : Prop where
  short : G.Short k a b
  ends : G.Ends a b h u v
  pos : 0 < h
  large : 1 ≤ C
  left : Direction (G.star J 0) u (u+h/2) e C
  right : Direction (G.star J 0) (v-h/2) v e C

theorem Short.sides (hs : G.Short k a b) (J : ℕ) (hh : 0 < h) :
    ∀ᶠ C : ℝ in atTop, Small fun e => ∀ u v, G.Ends a b h u v → G.Sides k J a b h u v C e := by
  have hl := hs.band (Icc_subset_Icc (le_refl a) (show G.c-h/2 ≤ b by linarith [hs.center.2]))
    (by intro he; linarith only [he.2,hh]) J
  have hr := hs.band (Icc_subset_Icc (show a ≤ G.c+h/2 by linarith [hs.center.1]) (le_refl b))
    (by intro he; linarith only [he.1,hh]) J
  filter_upwards [hl.direction (half_pos hh),hr.direction (half_pos hh),eventually_ge_atTop (1:ℝ)]
    with C hc hd hC
  filter_upwards [hc,hd] with e hi hj u v he
  exact ⟨hs,he,hh,hC,hi _ _ (Icc_subset_Icc he.1.1 (by linarith only [he.1.2])) (by linarith),
    hj _ _ (Icc_subset_Icc (by linarith only [he.2.1]) he.2.2) (by linarith)⟩

namespace Sides
variable (H : G.Sides k J a b h u v C e)
include H

theorem lines : G.Lines 0 u v := by
  have hi := H.ends.sub
  have ht := (H.ends.lt H.pos).le
  exact ⟨(H.short.cold (hi (left_mem_Icc.mpr ht)) (by linarith only [H.ends.1.2,H.pos])).1,
    (H.short.cold (hi (right_mem_Icc.mpr ht)) (by linarith only [H.ends.2.1,H.pos])).1⟩

theorem select (X : Op g) :
    projector (G.star J 0 0 v) * X * projector (G.star J 0 0 u) =
      mat X G.hi G.lo • G.groupLine u v := by
  have hu := H.ends.sub (left_mem_Icc.mpr (H.ends.lt H.pos).le)
  have hv := H.ends.sub (right_mem_Icc.mpr (H.ends.lt H.pos).le)
  have hl : u < G.c := by linarith only [H.ends.1.2,H.pos]
  have hr : G.c < v := by linarith only [H.ends.2.1,H.pos]
  rw [H.short.cold_projection hu hl.ne,H.short.cold_projection hv hr.ne',
    H.short.cold_left hu hl,H.short.cold_right hv hr,groupLine,mat_entry]
  apply ContinuousLinearMap.ext
  intro z
  simp only [mul_apply_eq_comp,outer,ContinuousLinearMap.smulRight_apply,map_smul,smul_apply]
  rw [smul_comm]
  rfl

theorem line_size : ‖G.groupLine u v‖ ≤ C*C := by
  have hh : ‖outer (axis G.hi) (coordinate G.lo)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [outer,ContinuousLinearMap.smulRight_apply,norm_smul,norm_axis,mul_one,one_mul,
      Real.norm_eq_abs]
    exact coord_le _ _
  have ht := Window.triple H.right.finish hh H.left.start
  rw [H.select,mat_entry,outer,ContinuousLinearMap.smulRight_apply] at ht
  simpa using ht

end Sides

end Graded
end ReturnLaws
