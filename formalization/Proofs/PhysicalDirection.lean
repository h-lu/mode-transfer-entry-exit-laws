module

public import Statement
public import Proofs.PhysicalBand
public import Proofs.WindowProduct

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Error after applying the order-zero projection at either end of a regular interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

variable {δ₀ : ℝ}

theorem Section.fix (h : Section f s t p) (hs : s ≤ t) :
    transport p t s * projector (f s) = transport p t s ∧
    projector (f t) * transport p t s = transport p t s := by
  have ha := left_mem_Icc.mpr hs
  have hb := right_mem_Icc.mpr hs
  rw [h.proj ha,h.proj hb]
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    simp only [transport,mul_apply_eq_comp,smul_apply,outer,
      ContinuousLinearMap.smulRight_apply,map_smul,h.test ha,one_smul]
    rw [smul_comm]
  apply ContinuousLinearMap.ext
  intro v
  simp only [transport,mul_apply_eq_comp,smul_apply,outer,
    ContinuousLinearMap.smulRight_apply,map_smul,h.test hb,mul_one,smul_smul]

def directionCost (C : ℝ) := C + 2*(C+C)*(C+C)

structure Direction (F : ℝ → ℝ → Op n) (s t e C : ℝ) : Prop where
  start : ‖projector (F 0 s)‖ ≤ C
  finish : ‖projector (F 0 t)‖ ≤ C
  input : ‖flow (F e) e t s - flow (F e) e t s * projector (F 0 s)‖ ≤ directionCost C * e
  output : ‖flow (F e) e t s - projector (F 0 t) * flow (F e) e t s‖ ≤ directionCost C * e

theorem Band.direction (H : Band F a b) (hd : 0 < δ₀) :
    ∀ᶠ C : ℝ in atTop, Small fun e => ∀ s t, Icc s t ⊆ Icc a b → δ₀ ≤ t-s →
      Direction F s t e C := by
  filter_upwards [H.plain hd,H.line,eventually_gt_atTop (0:ℝ)] with C hc hl hC
  filter_upwards [hc,hl,ScaleLimit.pos,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with e hh hm he hu s t hi ht
  have ha := left_mem_Icc.mpr (sub_pos.mp (hd.trans_le ht)).le
  have hb := right_mem_Icc.mpr (sub_pos.mp (hd.trans_le ht)).le
  have hf := hh s t hi ht
  obtain ⟨p,hp⟩ := hf.choice
  have hv := hf.action p hp
  have hy := hf.bound s ha t hb
  have hX : Near (flow (F e) e t s) (transport p t s) e (C+C) :=
    (Near.of_base he hu hy hC.le (by rw [norm_sub_rev]; exact hv)).symm
  have hs := hm s (hi ha)
  have hg := hm t (hi hb)
  have hP := (Near.of_base he hu hs.1 hC.le hs.2).symm
  have hQ := (Near.of_base he hu hg.1 hC.le hg.2).symm
  obtain ⟨h₁,h₂⟩ := hp.fix (sub_pos.mp (hd.trans_le ht)).le
  refine ⟨hs.1,hg.1,?_,?_⟩
  · have hw := (hX.mul hP).symm.diff
    rw [h₁] at hw
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv hw)).trans_eq
      (by rw [directionCost,add_mul])
  have hw := (hQ.mul hX).symm.diff
  rw [h₂] at hw
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hv hw)).trans_eq
    (by rw [directionCost,add_mul])

end Window
end ReturnLaws
