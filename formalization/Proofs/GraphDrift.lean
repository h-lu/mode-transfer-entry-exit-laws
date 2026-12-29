module

public import Statement
public import Proofs.GraphSolve

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform first corrections of the line and the adjoint -/

theorem JetClose.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {x : ℝ} {f₁ f₂ : ℝ → ℝ → E} {g₁ g₂ : ℝ → E}
    (h₁ : JetClose j f₁ g₁ x) (h₂ : JetClose j f₂ g₂ x) :
    JetClose j (fun e y => f₁ e y - f₂ e y) (fun y => g₁ y - g₂ y) x :=
  (h₁.pair h₂).map (H := fun z => z.1 - z.2) (by fun_prop)

theorem JetClose.compose {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {j : ℕ} {x : ℝ} {f : ℝ → ℝ → F →L[ℝ] G} {g : ℝ → F →L[ℝ] G}
    {A : ℝ → ℝ → E →L[ℝ] F} {B : ℝ → E →L[ℝ] F}
    (h₁ : JetClose j f g x) (h₂ : JetClose j A B x) :
    JetClose j (fun e y => (f e y).comp (A e y)) (fun y => (g y).comp (B y)) x :=
  (h₁.pair h₂).map (H := fun z => z.1.comp z.2) (by fun_prop)

set_option synthInstance.maxHeartbeats 180000
namespace Feedback
open Perron
variable {s j p i k : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
    {V : Data → Vec s}

def rightShift (D : Feedback s) (e x : ℝ) := e⁻¹ • (D.P.unit e x - D.r₀ x)

def leftShift (D : Feedback s) (e x : ℝ) := e⁻¹ • (D.P.dual e x - D.l₀ x)

namespace Admissible
variable (h : D.Admissible fromU)
include h

theorem right_shift (j : ℕ) : ∃ g, JetClose j D.rightShift g D.P.b := by
  have hr := h.unit_close j
  have hv := JetClose.fixed (h.column_smooth.of_le (m := j) (by simp))
  have hu := h.regular.drift_close h.controlled h.regular.span j
  have hA := JetClose.smooth (f := D.P.frame.H) (h.regular.perturb h.regular.center) j
  have hB := JetClose.fixed (h.resolvent_smooth.of_le (m := j) (by simp))
  have hC := hB.clm ((((h.unit_close (j+1)).diff).add (hu.smul hr)).sub (hA.clm hr))
  have hn : ⟪D.r₀ D.P.b + D.r₀ D.P.b, D.r₀ D.P.b⟫ ≠ 0 := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,(h.unitLine h.regular.center).2]
    norm_num
  have ht := ((hr.add hv).pair hv).map (H := fun z => ⟪z.1,z.2⟫) (contDiffAt_fst.inner ℝ contDiffAt_snd)
  have hs := ((hv.pair hr).pair hC).map
    (H := fun z => Solve.normalize z.1.1 z.1.2 z.2) (by
      unfold Solve.normalize
      have hh : ContDiff ℝ ∞ (fun z : (Vec s × Vec s) × Vec s => z.1.2 + z.1.1) := by fun_prop
      exact contDiffAt_snd.sub (((hh.contDiffAt.inner ℝ contDiffAt_snd).div
        (hh.contDiffAt.inner ℝ contDiffAt_fst.fst) hn).smul contDiffAt_fst.fst))
  refine ⟨_,hs.congr ?_ .rfl⟩
  filter_upwards [h.graph_data,ht.limit.eventually (eventually_ne_nhds hn)] with z hz hn'
  obtain ⟨hx,hl,hd,ha⟩ := hz
  have he := hl.direction_eq
  rw [ha,hd] at he
  exact (inv_smul_eq_iff₀ hl.pos.ne').mpr
    (Solve.right (h.regular.data hx).1 (h.unitLine hx) hl.norm hn' he).symm |>.symm


theorem left_shift (j : ℕ) : ∃ g, JetClose j D.leftShift g D.P.b := by
  obtain ⟨g,hg⟩ := h.right_shift j
  have hq := h.dual_close j
  have hv := JetClose.fixed (h.row_smooth.of_le (m := j) (by simp))
  have hu := h.regular.drift_close h.controlled h.regular.span j
  have hA := JetClose.smooth (f := D.P.frame.H) (h.regular.perturb h.regular.center) j
  have hB := JetClose.fixed (h.resolvent_smooth.of_le (m := j) (by simp))
  have hC := (((hu.smul hq).sub (hq.compose hA)).sub (h.dual_close (j+1)).diff).add
    ((hq.clm hg).smul hv)
  refine ⟨_,(hC.compose hB).congr ?_ .rfl⟩
  filter_upwards [h.graph_data] with z hz
  obtain ⟨hx,hl,hd,ha⟩ := hz
  have he := hl.test_eq
  rw [ha,hd] at he
  have hy : z.1 • D.rightShift z.1 z.2 = D.P.unit z.1 z.2 - D.r₀ z.2 :=
    smul_inv_smul₀ hl.pos.ne' _
  exact (inv_smul_eq_iff₀ hl.pos.ne').mpr
    (Solve.left (h.regular.data hx).1 (h.unitLine hx) hl.pair he hy).symm |>.symm

end Admissible
end Feedback
end ReturnLaws

