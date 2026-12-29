module

public import Statement
public import Proofs.LayerEnvelope
public import Proofs.LayerVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## All-time fast and slow bounds from the triangular estimates -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
variable {n d : ℕ} {μ C D L M B t s r a : ℝ} {w : ℝ → Vec d} {v : ℝ → Vec n} {A : Op n}
open Lyapunov


def cost (C r s : ℝ) (z : Vec d) := C*(1+‖z‖)*Real.exp (r*s)
def drive (M L C : ℝ) := L*(2*gain M*C) + C
def slowBound (μ M L C : ℝ) := Real.exp ((2*drive M L C+1)/μ)
def fastBound (μ M L C : ℝ) := 2*gain M*C*(1+slowBound μ M L C)

structure Coupled (A : Op n) (w : ℝ → Vec d) (v : ℝ → Vec n) (M L C r : ℝ) : Prop where
  init_w : w 0 = 0
  init_v : v 0 = 0
  slow : ∀ t ≥ 0, ∃ u, HasDerivAt w u t ∧ ‖u‖ ≤ L*‖v t‖ + cost C r t (w t)
  fast : ∀ t ≥ 0, ∃ u, HasDerivAt v u t ∧
    ‖u - A (v t)‖ ≤ tolerance M * ‖v t‖ + cost C r t (w t)

namespace Coupled
variable (h : Coupled A w v M L C r) (hm : Frozen (A - a • 1) M)
include h hm

theorem fast_given (hr : a ≤ r) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hb : ∀ s ∈ Icc 0 t, ‖w s‖ ≤ B) :
    ‖v t‖ ≤ 2*gain M*C*(1+B) * Real.exp (r*t) := by
  have hh : ‖v t‖ ≤ response M 0 (C*(1+B)) * Real.exp (r*t) := by
    apply hm.weighted ht hr le_rfl (by positivity) (by simp [h.init_v])
    intro s hs
    obtain ⟨u,hu,hu'⟩ := h.fast _ hs.1
    exact ⟨u,hu,hu'.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (hb _ hs) _) hC) (Real.exp_pos _).le) _)⟩
  simpa only [response,mul_zero,zero_add,mul_assoc] using hh

theorem bound_w (hr : a ≤ r) (hs : r ≤ -μ) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (ht : 0 ≤ t) :
    ‖w t‖ ≤ slowBound μ M L C := by
  have hg := gain_pos hm.pos
  have hd : 0 ≤ drive M L C := by unfold drive; positivity
  apply envelope_control hμ hd h.init_w _ ht
  intro s hs'
  obtain ⟨u,hu,hu'⟩ := h.slow s hs'
  refine ⟨u,hu,fun B hB hb => ?_⟩
  have hh := h.fast_given hm hr hC hs' hB hb
  have h₁ := mul_le_mul_of_nonneg_left hh hL
  have h₂ : cost C r s (w s) ≤ C * (1+B) * Real.exp (r*s) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (hb _ (right_mem_Icc.mpr hs')) _) hC) (Real.exp_pos _).le
  apply (hu'.trans (add_le_add h₁ h₂)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hs'))
    (show 0 ≤ drive M L C * (1+B) from by positivity))
  exact le_of_eq (by unfold drive; ring)

theorem bound_v (hr : a ≤ r) (hs : r ≤ -μ) (hμ : 0 < μ) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (ht : 0 ≤ t) :
    ‖v t‖ ≤ fastBound μ M L C * Real.exp (r*t) :=
  h.fast_given hm hr hC ht (Real.exp_pos _).le
    (fun _ hx => h.bound_w hm hr hs hμ hL hC hx.1)

end Coupled

theorem coupled_rates {ι : Type} {S : Zone ι} {A : ι → Op n} {a : ι → ℝ}
    {W : Field ι (Vec d)} {Y : Field ι (Vec n)}
    (hμ : 0 < μ) (hM : 0 < M) (hL : 0 ≤ L)
    (ha : ∀ i ∈ S.family, a i ≤ -(2*μ))
    (hm : ∀ i ∈ S.family, Frozen (A i - a i • 1) M)
    (h : ∀ τ > 0, ∃ C > 0, ∀ i ∈ S.family, ∀ e ∈ S.params,
      Coupled (A i) (fun t => W i t e) (fun t => Y i t e) M L C (a i+τ)) :
    Bound S W ∧ Rate S a Y := by
  constructor
  · obtain ⟨C,hC,hc⟩ := h _ hμ
    refine ⟨slowBound μ M L C,Real.exp_pos _,fun i hi t ht e he => ?_⟩
    exact (hc _ hi _ he).bound_w (hm i hi) (le_add_of_nonneg_right hμ.le)
      (by linarith only [ha i hi]) hμ hL hC.le ht
  intro τ hτ
  have hg := gain_pos hM
  have hr := lt_min hτ hμ
  obtain ⟨C,hC,hc⟩ := h _ hr
  have hf : 0 < fastBound μ M L C := by unfold fastBound slowBound; positivity
  refine ⟨fastBound μ M L C,hf,fun i hi t ht e he => ?_⟩
  exact ((hc _ hi _ he).bound_v (hm i hi) (le_add_of_nonneg_right hr.le)
    (by linarith only [ha i hi,min_le_right τ μ]) hμ hL hC.le ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (add_le_add_right (min_le_left τ μ) _) ht)) hf.le)

end Layer
end ReturnLaws
