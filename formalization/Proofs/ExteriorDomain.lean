module

public import Statement
public import Proofs.ExteriorVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Closed angle intervals of real leadership including their two ends -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open scoped Real
variable {ws : List (Window n)}

def Outside (ws : List (Window n)) (t : ℝ) := ∀ W ∈ ws, t ∉ Ioo W.a W.b

def angles (ws : List (Window n)) (a b : ℝ) : Set (ℝ × ℝ) :=
  {z ∈ Icc (-(π/2)) (π/2) ×ˢ Icc a b |
    ∀ W ∈ ws, z.1 ∉ Ioo (Real.arctan W.a) (Real.arctan W.b)}

theorem compact_angles (ws : List (Window n)) (a b : ℝ) : IsCompact (angles ws a b) := by
  have hd : IsClosed {z : ℝ × ℝ | ∀ W ∈ ws, z.1 ∉ Ioo (Real.arctan W.a) (Real.arctan W.b)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun W => isClosed_iInter fun _ =>
      isOpen_Ioo.isClosed_compl.preimage continuous_fst
  exact (isCompact_Icc.prod isCompact_Icc).inter_right hd

theorem angle_mem (ht : Outside ws t) (hx : x ∈ Icc a b) :
    (Real.arctan t,x) ∈ angles ws a b := by
  refine ⟨⟨⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩,hx⟩,?_⟩
  intro W hw hu
  exact ht W hw ⟨Real.arctan_strictMono.lt_iff_lt.mp hu.1,Real.arctan_strictMono.lt_iff_lt.mp hu.2⟩

theorem angle_outside (hy : (y,x) ∈ angles ws a b) (ht : y = Real.arctan t) : Outside ws t := by
  intro W hw hu
  apply hy.2 W hw
  rw [ht]
  exact ⟨Real.arctan_strictMono hu.1,Real.arctan_strictMono hu.2⟩

theorem Arrangement.leader (h : Arrangement f ws) (ht : Outside ws t) :
    Leader (f t) (absc (f t)) 0 := by
  apply h.2.2
  intro W hw hu
  have ht' := (h.2.1 W hw).1
  exact ht W hw ⟨ht'.1.trans_le hu.1,hu.2.trans_lt ht'.2.2.1⟩

theorem Arrangement.span (h : Arrangement f ws) (hw : W ∈ ws) : W.a < W.b :=
  let hh := (h.2.1 W hw).1
  hh.1.trans (hh.2.1.trans hh.2.2.1)

end Window
end ReturnLaws
