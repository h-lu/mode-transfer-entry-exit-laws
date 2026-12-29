module

public import Statement
public import Proofs.ExteriorPoint
public import Proofs.VariableStable
public import Proofs.ScalarTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Variable-speed dynamics of an isolated line and its complement -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Spectral
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open Lyapunov
variable {g : ℝ → Op n} {ν : ℝ → ℝ} {Y : ℝ → Vec n} {v : Vec n} {D N L : ℝ}

structure Road (f g : ℝ → Op n) (p : ℝ → Line n) (ν : ℝ → ℝ) (a b K : ℝ) : Prop where
  large : 1 ≤ K
  smooth : ContinuousOn f (Icc a b)
  line : Section f a b p
  time : ∀ x ∈ Icc a b, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ g x = c • f x
  control : Control (stable ∘ g) a b K
  speed : ContinuousOn ν (Icc a b)
  limit : ∀ x ∈ Icc a b, 0 ≤ ν x ∧ ν x ≤ 2
  total : OnPairs a b fun s t => (∫ x in s..t, ν x) ≤ K
  dual : ∀ x ∈ Icc a b, ‖(p x).l‖ ≤ K
  dcol : ∀ x ∈ Icc a b, ‖deriv (right p) x‖ ≤ K*ν x
  drow : ∀ x ∈ Icc a b, ‖deriv (left p) x‖ ≤ K*ν x

def drift (p : ℝ → Line n) (x : ℝ) := -(p x).l (deriv (right p) x)
def amp (p : ℝ → Line n) (Y : ℝ → Vec n) (x : ℝ) := (p x).l (Y x)
def offset (p : ℝ → Line n) (Y : ℝ → Vec n) (x : ℝ) := Y x - amp p Y x • (p x).r

def Runs (f : ℝ → Op n) (η a b : ℝ) (Y : ℝ → Vec n) :=
  ∀ x ∈ Icc a b, HasDerivWithinAt Y
    ((1/η) • ((f x - absc (f x) • 1) (Y x))) (Icc a b) x

namespace Road
variable (h : Road f g p ν a b K)
include h

theorem pos : 0 < K := one_pos.trans_le h.large

theorem sub (hs : Icc s t ⊆ Icc a b) (hst : s ≤ t) : Road f g p ν s t K :=
  ⟨h.large,h.smooth.mono hs,h.line.restrict hs,fun _ hx => h.time _ (hs hx),h.control.sub hs,
    h.speed.mono hs,fun _ hx => h.limit _ (hs hx),fun _ hx _ hy =>
      h.total _ (hs hx) _ ⟨hy.1,hy.2.trans (hs (right_mem_Icc.mpr hst)).2⟩,
    fun _ hx => h.dual _ (hs hx),fun _ hx => h.dcol _ (hs hx),fun _ hx => h.drow _ (hs hx)⟩

theorem speed_pos (hx : x ∈ Icc a b) : 0 ≤ ν x := (h.limit x hx).1

theorem rate : ContinuousOn (absc ∘ f) (Icc a b) :=
  fun _ hx => (absc_continuous (h.line.2 _ hx).1.dim).continuousAt.comp_continuousWithinAt
    (h.smooth _ hx)

theorem drift_cont : ContinuousOn (drift p) (Icc a b) := by
  intro x hx
  obtain ⟨hr,hl⟩ := h.line.smooth hx
  exact (hl.continuousAt.clm_apply (hr.derivWithin (m := 1) (by simp)).continuousAt).neg.continuousWithinAt

theorem row_null (hx : x ∈ Icc a b) (z : Vec n) :
    (p x).l ((f x - absc (f x) • 1) z) = 0 := by
  have hh : (p x).l (f x z) = absc (f x) • (p x).l z :=
    DFunLike.congr_fun (h.line.unit hx).1.2.1 z
  rw [sub_apply,smul_apply,one_apply_eq_self,map_sub,hh,map_smul,sub_self]

theorem amp_deriv (hy : Runs f η a b Y) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (amp p Y) (deriv (left p) x (Y x)) (Icc a b) x := by
  have hr : DifferentiableAt ℝ (left p) x := (h.line.smooth hx).2.differentiableAt (by simp)
  have hv := hr.hasDerivAt.hasDerivWithinAt.clm_apply (hy x hx)
  simp only [left,map_smul,h.row_null hx,smul_zero,add_zero] at hv
  exact hv

theorem tangent (hab : a < b) (hx : x ∈ Icc a b) :
    deriv (left p) x (p x).r = drift p x := by
  have hr : DifferentiableAt ℝ (right p) x := (h.line.smooth hx).1.differentiableAt (by simp)
  have hl : DifferentiableAt ℝ (left p) x := (h.line.smooth hx).2.differentiableAt (by simp)
  have hv := (hl.hasDerivAt.clm_apply hr.hasDerivAt).hasDerivWithinAt (s := Icc a b)
  have hh := hv.congr (f₁ := fun _ => 1) (fun _ hy => (h.line.test hy).symm) (h.line.test hx).symm
  have ht := hh.derivWithin (uniqueDiffOn_Icc hab _ hx)
  rw [(hasDerivWithinAt_const x (Icc a b) (1:ℝ)).derivWithin (uniqueDiffOn_Icc hab _ hx)] at ht
  exact eq_neg_of_add_eq_zero_left ht.symm

end Road

end Window
end ReturnLaws
