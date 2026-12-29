module

public import Statement
public import Proofs.TerminalWeight

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The scalar and complementary equations along an inhomogeneous terminal solution -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

variable {f : ℝ → Vec n} {B : ℝ → Op n}

def rowError (P : Passage n d m) (e : ℝ) (Y f : ℝ → Vec n) (x : ℝ) :=
  e * deriv P.l x (Y x) + P.l x (f x)

def colError (P : Passage n d m) (e : ℝ) (Y f : ℝ → Vec n) (x : ℝ) :=
  f x - P.rowError e Y f x • P.r x - (e * P.l x (Y x)) • deriv P.r x

structure EndRun (P : Passage n d m) (γ e b : ℝ) (Y f : ℝ → Vec n) : Prop where
  side : P.Admissible γ
  last : b ∈ Icc P.u P.v
  pos : 0 < e
  forced : Driven P.A₀ e P.u b Y f

namespace EndRun
variable (h : P.EndRun γ e b Y f)
include h

theorem sub : Icc P.u b ⊆ Icc P.u P.v := Icc_subset_Icc_right h.last.2

theorem vector (ht : t ∈ Icc P.u b) : ContDiffAt ℝ ∞ P.r t :=
  h.side.entry.vec.at_point (h.side.entry.finish (h.sub ht))

theorem dual (ht : t ∈ Icc P.u b) : ContDiffAt ℝ ∞ P.l t :=
  h.side.entry.row.at_point (h.side.entry.finish (h.sub ht))

theorem lam : ContinuousOn P.lam (Icc P.u b) := by
  have hc : ContinuousOn P.l (Icc P.u b) :=
    fun _ hx => (h.dual hx).continuousAt.continuousWithinAt
  have hd : ContinuousOn P.r (Icc P.u b) :=
    fun _ hx => (h.vector hx).continuousAt.continuousWithinAt
  apply (hc.clm_apply (h.forced.1.clm_apply hd)).congr
  intro x hx
  have hl := (h.side.spectral (h.sub hx)).2.1
  simp only [hl.1,map_smul,hl.2.2,smul_eq_mul,mul_one]

theorem row_deriv (ht : t ∈ Icc P.u b) :
    HasDerivAt (fun x => P.l x (Y x))
      ((P.lam t * P.l t (Y t) + P.rowError e Y f t)/e) t := by
  apply ((((h.dual ht).differentiableAt (by simp)).hasDerivAt).clm_apply
    (h.forced.2.2 _ ht)).congr_deriv
  have hh := DFunLike.congr_fun (h.side.spectral (h.sub ht)).2.1.2.1 (Y t)
  change P.l t (P.A₀ t (Y t)) = P.lam t * P.l t (Y t) at hh
  rw [map_smul,smul_eq_mul,map_add,hh,rowError]
  have he := h.pos
  field_simp
  ring

theorem per_deriv (ht : t ∈ Icc P.u b) (hB : B t (P.complement t (Y t)) =
    P.A₀ t (P.complement t (Y t))) :
    HasDerivAt (P.remainderCol Y)
      ((1/e) • (B t (P.remainderCol Y t) + P.colError e Y f t)) t := by
  apply ((h.forced.2.2 _ ht).fun_sub ((h.row_deriv ht).fun_smul
    ((h.vector ht).differentiableAt (by simp)).hasDerivAt)).congr_deriv
  rw [remainderCol,hB]
  simp only [complement,colError,map_sub,map_smul,
    (h.side.spectral (h.sub ht)).2.1.1]
  have he := h.pos
  match_scalars <;> field_simp
  ring

theorem per_driven (hc : ContinuousOn B (Icc P.u P.v))
    (hB : ∀ x ∈ Icc P.u P.v, ∀ y, B x (P.complement x y) = P.A₀ x (P.complement x y)) :
    Driven B e P.u b (P.remainderCol Y) (P.colError e Y f) := by
  refine ⟨hc.mono h.sub,?_,fun _ ht => h.per_deriv ht (hB _ (h.sub ht) _)⟩
  have hl : ContinuousOn P.l (Icc P.u b) :=
    fun _ ht => (h.dual ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn P.r (Icc P.u b) :=
    fun _ ht => (h.vector ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv P.l) (Icc P.u b) :=
    fun _ ht => (cd_deriv (m := 0) (h.dual ht) (by simp)).continuousAt.continuousWithinAt
  have hr : ContinuousOn (deriv P.r) (Icc P.u b) :=
    fun _ ht => (cd_deriv (m := 0) (h.vector ht) (by simp)).continuousAt.continuousWithinAt
  have hf := h.forced.2.1
  have hy := h.forced.cont
  exact (hf.sub ((((hd.clm_apply hy).const_mul e).add (hl.clm_apply hf)).smul hv)).sub
    (((hl.clm_apply hy).const_mul e).smul hr)

theorem comp_deriv (ht : t ∈ Icc P.u b) :
    HasDerivWithinAt (P.component e χ Y)
      (((P.lam t-P.ν t)*P.component e χ Y t + P.inverseWeight e χ t*P.rowError e Y f t)/e)
      (Icc P.u b) t := by
  apply (((h.side.inverse_deriv (χ := χ) (e := e) (h.sub ht)).mono h.sub).fun_mul
    (h.row_deriv ht).hasDerivWithinAt).congr_deriv
  unfold component
  ring

end EndRun
end Passage
end ReturnLaws
