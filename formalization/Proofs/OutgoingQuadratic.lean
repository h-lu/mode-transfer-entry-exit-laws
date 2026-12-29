module

public import Statement
public import Proofs.EntryQuadratic
public import Proofs.EntryCost
public import Proofs.OutgoingMap
public import Proofs.SecondaryFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth second divided difference of the true fast field -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable (R : Plant K D γ ρ)
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}

abbrev Launch (q n d : ℕ) := Site q d × ℝ × Vec n

def defect (x : Launch q n d) :=
  let a := (x.1,x.2.1 • x.2.2)
  let b := (x.1,(0:Vec n))
  (Layer.mean R.average (a,b) (0,x.2.2) (0,x.2.2)).2

theorem defect_cd : ContDiff ℝ ∞ R.defect := by
  have ha : ContDiff ℝ ∞ (fun x : Launch q n d =>
      ((x.1,x.2.1 • x.2.2),(x.1,(0:Vec n)))) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun x : Launch q n d => ((0:Site q d),x.2.2)) := by fun_prop
  exact ((((Layer.mean_cd R.average_cd).comp ha).clm_apply hb).clm_apply hb).snd


theorem second_mean {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → E →L[ℝ] F} (h : ContDiff ℝ ∞ f) {a b v : E} {s : ℝ} (he : a-b = s • v) :
    (s^2) • Layer.mean f (a,b) v v = f a (s • v) - f b (s • v) := by
  have hm := Layer.mean_apply (E := E) (F := E →L[ℝ] F) (φ := f) h a b
  rw [he,map_smul] at hm
  rw [← sub_apply,← hm,smul_apply,map_smul,smul_smul,sq]

theorem defect_mul (p : Site q d) (z : ℝ) (v : Vec n) :
    (z^2) • R.defect (p,z,v) =
      (R.pulse (p,z • v)).2 - R.matrix (p,0) (z • v) := by
  have he : (p,z • v) - (p,(0:Vec n)) = z • ((0:Site q d),v) := by
    simp [Prod.smul_mk]
  have hm := second_mean (E := Site q d × Vec n) (F := Phase n d)
    (f := R.average) R.average_cd he
  rw [Prod.smul_mk z (0:Site q d) v,smul_zero,R.average_apply] at hm
  have h := congrArg Prod.snd hm
  rw [Prod.smul_snd,Prod.snd_sub,R.average_zero] at h
  exact h

def block (x : Launch q n d) := x.2.1 • R.matrix (x.1,0) - (2:ℝ) • (1:Op n)

def feed (z : Launch q n d × ℝ × Vec n) :=
  z.1.2.1 • R.defect (z.1.1,z.2.1,z.1.2.2 + z.2.1 • z.2.2)

theorem block_cd : ContDiff ℝ ∞ R.block :=
  (contDiff_snd.fst.smul (R.matrix_cd.comp (contDiff_fst.prodMk contDiff_const))).sub
    contDiff_const

theorem feed_cd : ContDiff ℝ ∞ R.feed :=
  contDiff_fst.snd.fst.smul (R.defect_cd.comp
    (f := fun z : Launch q n d × ℝ × Vec n =>
      (z.1.1,z.2.1,z.1.2.2 + z.2.1 • z.2.2)) (by fun_prop))

def mechanism : Model (Launch q n d) n where
  B := R.block
  N := R.feed
  linear_cd := R.block_cd
  nonlinear_cd := R.feed_cd
  flat := by intro p v; simp [feed]

def pin (D : Vec q → Passage n d m) (i : Vec q) (x : ℝ) (v : Vec n) : Launch q n d :=
  (point D i x 0 (D i).w₀,((D i).lam x)⁻¹,v)

theorem block_at (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v) (v : Vec n) :
    R.mechanism.B (pin D i x v) =
      ((D i).lam x)⁻¹ • (D i).A₀ x - (2:ℝ) • (1:Op n) := by
  rw [R.base_eq hi hx]
  rfl

theorem mechanism_stable (hi : i ∈ K) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v) (v : Vec n) :
    Below (R.mechanism.B (pin D i x v)) 0 := by
  have hn := ha.entry.1
  have hp := ha.lam_pos hx
  rw [R.block_at hi (ha.entry.finish hx).1, Below.iff_absc hn, absc_shift hn,absc_scale hn _
    (inv_pos.mpr hp),show absc ((D i).A₀ x) = (D i).lam x by rfl,inv_mul_cancel₀ hp.ne']
  norm_num

end Plant
end Passage
end ReturnLaws
