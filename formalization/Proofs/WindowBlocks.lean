module

public import Statement
public import Proofs.WindowSmooth
public import Proofs.GradeFullJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The full third-order reduction in pair and complementary coordinates -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded

def frame3 (W : Window n) (f : ℝ → Op n) := Reduction.basis 2 (fun _ => f) (W.basis f) 3
def raw (W : Window n) (f : ℝ → Op n) := Reduction.full 2 (fun _ => f) (W.basis f) 3
def blocks (W : Window n) (f : ℝ → Op n) (η x : ℝ) :=
  trunc 3 (fun i => coeff i (fun e => W.raw f e x)) η
def rest (W : Window n) (f : ℝ → Op n) (η x : ℝ) := lowerBlock 2 (W.blocks f η x)

def embed (u : Site) : Args 1 := (includeParam u.1.1,u.1.2,u.2)
theorem embed_cd : ContDiff ℝ ∞ embed :=
  (cd_include.comp contDiff_fst.fst).prodMk (contDiff_fst.snd.prodMk contDiff_snd)

theorem embed_zero (t : ℝ) : embed (0,t) = (0,0,t) := by simp [embed,includeParam]

theorem frame3_bundle (W : Window n) (F : ℝ → ℝ → Op n) (u : Site) :
    (W.bundle F).frameAt 3 (embed u) = W.frame3 (F u.1.1) u.1.2 u.2 := by
  change W.frame3 (F (coordinate 0 (includeParam u.1.1))) u.1.2 u.2 = _
  rw [readParam]

theorem raw_bundle (W : Window n) (F : ℝ → ℝ → Op n) (u : Site) :
    (W.bundle F).transformed 3 (embed u) = W.raw (F u.1.1) u.1.2 u.2 := by
  change W.raw (F (coordinate 0 (includeParam u.1.1))) u.1.2 u.2 = _
  rw [readParam]

theorem blocks_bundle (W : Window n) (F : ℝ → ℝ → Op n) (u : Site) :
    (W.bundle F).fullPoly 3 (embed u) = W.blocks (F u.1.1) u.1.2 u.2 := by
  change W.blocks (F (coordinate 0 (includeParam u.1.1))) u.1.2 u.2 = _
  rw [readParam]

theorem frame3_zero (W : Window n) (f : ℝ → Op n) (x : ℝ) :
    W.frame3 f 0 x = W.basis f x := (W.bundle (fun _ => f)).frameAt_zero 3 0 x

theorem blocks_zero (W : Window n) (f : ℝ → Op n) (x : ℝ) :
    W.blocks f 0 x = (W.basis f x).inverse*f x*W.basis f x :=
  (W.bundle (fun _ => f)).fullPoly_zero 3 0 x

theorem group_blocks (W : Window n) (f : ℝ → Op n) (η x : ℝ) :
    groupBlock 2 (W.blocks f η x) = W.M f η x :=
  (W.bundle (fun _ => f)).fullPoly_group 3 (0,η,x)

theorem diagonal_blocks (hv : Reduction.Valid 2 (fun _ => f) (W.basis f) 3 W.a W.b η)
    (hx : x ∈ Icc W.a W.b) : blockPart 2 (W.blocks f η x) = W.blocks f η x :=
  fullPoly_block (G := W.bundle (fun _ => f)) (ξ := 0) hv hx η

end Window
end ReturnLaws
