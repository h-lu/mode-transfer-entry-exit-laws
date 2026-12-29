module

public import Statement
public import Proofs.MixedFlow
public import Proofs.TerminalIndependent
public import Proofs.TerminalContinue

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Characterizing the initial column of the terminal reference by closed conditions -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
  {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
  {X : ℝ → ℝ} {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge} {Z : R.Forward id}

namespace Shooting
variable (T : R.Shooting i)

def Fits (T : R.Shooting i) (δ e c : ℝ) (y : Vec n) :=
  let U := (D i).incoming δ e
  let Y := fun x => (T.run e (U.w (D i).u) y x).2
  (D i).proj y = (D i).proj (U.y (D i).u) ∧ (D i).l (D i).v (Y (D i).v) = 0 ∧
    ∀ x ∈ Icc (D i).u (D i).v, ‖Y x‖ ≤ c

theorem fits (h : R.EndBox i δ e χ c M) :
    T.Fits δ e c (((D i).reference δ e χ).2 (D i).u) := by
  let y := ((D i).reference δ e χ).2 (D i).u
  let w := ((D i).incoming δ e).w (D i).u
  let f := T.run e w y
  obtain ⟨_,hw,hp,ht,hy⟩ := h.chosen
  have hs := T.path e h.step w y
  have he (x : ℝ) (hx : x ∈ Icc (D i).u (D i).v) : (f x).2 = ((D i).reference δ e χ).2 x :=
    (hs.unique h.extends_reference h.step
      ((congrArg Prod.fst (T.init e w y)).trans hw.symm)
      (congrArg Prod.snd (T.init e w y)) hx).2
  change (D i).proj y = _ ∧ (D i).l (D i).v (f (D i).v).2 = 0 ∧ ∀ x ∈ Icc (D i).u (D i).v, ‖(f x).2‖ ≤ c
  rw [he _ h.side.v_mem]
  exact ⟨hp,ht,fun x hx => by rw [he _ hx]; exact (hy x hx).trans (h.weight x hx)⟩

theorem determined (h : R.EndBox i δ e χ c M) (hy : T.Fits δ e c y) :
    y = ((D i).reference δ e χ).2 (D i).u := by
  let w := ((D i).incoming δ e).w (D i).u
  let f := T.run e w y
  let A : EntryPath n d := (fun x => (f x).1,fun x => (f x).2)
  have hw : A.1 (D i).u = w := congrArg Prod.fst (T.init e w y)
  have hv : A.2 (D i).u = y := congrArg Prod.snd (T.init e w y)
  have hs : R.Segment i e (D i).u (D i).v A.1 A.2 := T.path e h.step w y
  have ht : ∀ x ∈ Icc (D i).u (D i).v, ‖A.2 x‖ ≤ c := hy.2.2
  have hn (x : ℝ) (hx : x ∈ Icc (D i).u (D i).v) : (A.1 x,A.2 x) ∈ (D i).nearby ρ := by
    have hu := (hs.moved h.field h.frame.width (U := 2*c)
      (fun t hu => (ht t hu).trans (by linarith only [h.tag])) hx).trans h.term
    have hh := norm_sub_le_norm_sub_add_norm_sub (A.1 x) (A.1 (D i).u) (D i).w₀
    rw [hw] at hu hh
    refine ⟨mem_ball.mpr ?_,mem_ball.mpr ?_⟩
    · rw [dist_eq_norm]
      exact (hh.trans (add_le_add hu h.slow)).trans_lt (by linarith only [h.margin])
    rw [dist_zero_right]
    exact ((ht x hx).trans (by linarith only [h.tag,h.twice] : c ≤ e)).trans_lt
      (h.room.trans_lt h.margin)
  have hf := (segment_iff h.mem h.epsilon (h.subset h.side.v_mem) hn).mp hs
  have hh := h.same (Z := A) hf hw (by rw [hv]; exact hy.1) hy.2.1 ht
  exact hv.symm.trans (hh.2 h.side.u_mem)

end Shooting

end Plant
end Passage
end ReturnLaws
