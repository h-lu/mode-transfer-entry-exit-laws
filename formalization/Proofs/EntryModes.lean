module

public import Statement
public import Proofs.EntryMetric
public import Proofs.LineDerivative

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform control of both orientations of a simple leading line -/

set_option synthInstance.maxHeartbeats 180000
open Lyapunov
variable {n : ℕ} {A : Op n} {l γ η L M C δ t d r : ℝ} {v : Vec n} {w : Row n}


open Polynomial in
theorem Leader.damped_shift (h : Leader A l γ) (hv : EigenLine A l v w)
    (hg : 0 ≤ γ) (hη : η ≤ γ) (hs : η < 1) :
    Below (damp A l v w - (-η) • 1) 0 := by
  intro z hz
  rw [spectral_shift,damp,spectral_shift] at hz
  have he := congrArg (eval (z+(-η:ℝ)+l)) hv.shift_cp
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  rcases mul_eq_zero.mp he.symm with hu|hu
  · have hn : z+(-η:ℝ)+l ≠ (l:ℂ) := by
      intro ht
      rw [ht] at hz
      exact (h.weaken hg).shift_nonzero hv hz
    have hh := h.2 _ hu hn
    simp only [Complex.add_re,Complex.ofReal_re] at hh
    linarith only [hh,hη]
  have hh := congrArg Complex.re hu
  simp at hh
  linarith

namespace Layer
def transverse (v : Vec n) (w : Row n) := 1 - outer v w

theorem transverse_apply (v : Vec n) (w : Row n) (y : Vec n) :
    transverse v w y = y - w y • v := rfl

structure Modes (A : Op n) (l : ℝ) (v : Vec n) (w : Row n) (η L M : ℝ) : Prop where
  line : UnitLine A l v w
  row : ‖w‖ ≤ L
  proj : ‖transverse v w‖ ≤ L
  metric : Frozen (damp A l v w - (-η) • 1) M

theorem modes {E : Type} [TopologicalSpace E] [T2Space E] {S : Set E} {B : E → Op n} {g : E → ℝ}
    (hs : IsCompact S) (hB : ContinuousOn B S) (hc : ContinuousOn g S)
    (hg : 0 ≤ γ) (hη : η ≤ γ) (hr : η < 1)
    (hl : ∀ z ∈ S, Leader (B z) (g z) γ ∧ ∃ v w, EigenLine (B z) (g z) v w) :
    ∃ L ≥ 1, ∃ M ≥ 1, ∀ z ∈ S, ∀ v w, UnitLine (B z) (g z) v w → Modes (B z) (g z) v w η L M := by
  let U := unitLines S B g
  have hu : IsCompact U := compact_unitLines hs hB hc
    (fun _ hz => ⟨(hl _ hz).1.weaken hg,(hl _ hz).2⟩)
  have he := hB.comp (continuous_fst.continuousOn (s := U)) (fun _ hz => hz.1)
  have hd := hc.comp (continuous_fst.continuousOn (s := U)) (fun _ hz => hz.1)
  have ht : ContinuousOn (fun z : E × Vec n × Row n => transverse z.2.1 z.2.2) U :=
    continuousOn_const.sub
      (((ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)).continuous.comp_continuousOn
        continuousOn_snd.snd).clm_apply continuousOn_snd.fst)
  obtain ⟨C,hC⟩ := hu.exists_bound_of_continuousOn (continuousOn_snd.snd.prodMk ht)
  have hm := (UnitLine.cont_damp he hd continuousOn_snd.fst continuousOn_snd.snd).sub
    (continuousOn_const (c := (-η) • (1:Op n)))
  obtain ⟨M,hM,hb⟩ := compact_frozen hu hm
    (fun z hz => (hl _ hz.1).1.damped_shift hz.2.1 hg hη hr)
  refine ⟨max 1 C,le_max_left _ _,M,hM,fun z hz v w h => ?_⟩
  have hp := (hC (z,v,w) ⟨hz,h⟩).trans (le_max_right 1 C)
  rw [Prod.norm_def,max_le_iff] at hp
  exact ⟨h,hp.1,hp.2,hb (z,v,w) ⟨hz,h⟩⟩

namespace Modes
variable (h : Modes A l v w η L M)
include h

theorem left (y : Vec n) : w (A y) = l * w y :=
  DFunLike.congr_fun h.line.1.2.1 y

theorem kill (y : Vec n) : w (A y - l • y) = 0 := by
  rw [map_sub,h.left,map_smul,smul_eq_mul,sub_self]

theorem projected (y : Vec n) :
    transverse v w (A y - l • y) = damp A l v w (transverse v w y) := by
  rw [transverse_apply,transverse_apply,h.kill,zero_smul,sub_zero]
  change _ = A (y - w y • v) - w (y - w y • v) • v - l • (y - w y • v)
  rw [map_sub,map_sub,map_smul,map_smul,h.line.1.1,h.line.1.2.2,smul_eq_mul,mul_one,
    sub_self,zero_smul,sub_zero,smul_sub,smul_comm l (w y),sub_sub_sub_cancel_right]

theorem row_bound (y : Vec n) : ‖w y‖ ≤ L*‖y‖ :=
  (w.le_opNorm _).trans (mul_le_mul_of_nonneg_right h.row (norm_nonneg _))

theorem proj_bound (y : Vec n) : ‖transverse v w y‖ ≤ L*‖y‖ :=
  ((transverse v w).le_opNorm _).trans (mul_le_mul_of_nonneg_right h.proj (norm_nonneg _))

end Modes
end Layer
end ReturnLaws
