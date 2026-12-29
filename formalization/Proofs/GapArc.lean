module

public import Statement
public import Proofs.GapGeometry
public import Proofs.StableBox
public import Proofs.LeaderChoice

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Simple leading lines on a closed subinterval and their stable complements -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}

open Plant

def clear (y : Triple n) : Op n :=
  damp y.1 (y.2.2 (y.1 y.2.1)) y.2.1 y.2.2

theorem clear_cd : ContDiff ℝ ∞ (clear (n := n)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (contDiffAt_fst.sub (cd_outer contDiffAt_snd.snd contDiffAt_snd.fst)).sub
    ((contDiffAt_snd.snd.clm_apply (contDiffAt_fst.clm_apply contDiffAt_snd.fst)).smul
      contDiffAt_const)

structure Arc (P : Passage n d m) (a b : ℝ) where
  z : ℝ → Triple n
  span : a < b
  domain : Icc a b ⊆ Icc P.a P.v
  cd : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 z t
  matrix : ∀ t ∈ Icc a b, (z t).1 = P.A₀ t
  line : ∀ t ∈ Icc a b, UnitLine (P.A₀ t) (P.lam t) (z t).2.1 (z t).2.2

namespace Arc
variable (J : P.Arc a b)

def V (x : ℝ) := (J.z x).2.1
def L (x : ℝ) := (J.z x).2.2
def B : ℝ → Op n := clear ∘ J.z
def c (δ x : ℝ) := J.L x (P.A₁ δ x (J.V x)) - J.L x (deriv J.V x)
def Q (x : ℝ) (y : Vec n) := y - J.L x y • J.V x

def Bounds (M : ℝ) :=
  Control J.B a b M ∧ ∀ x ∈ Icc a b, ‖J.z x‖ ≤ M ∧ ‖deriv J.z x‖ ≤ M

theorem unit (ht : t ∈ Icc a b) : UnitLine (P.A₀ t) (P.lam t) (J.V t) (J.L t) :=
  J.line _ ht

theorem block (ht : t ∈ Icc a b) : J.B t = damp (P.A₀ t) (P.lam t) (J.V t) (J.L t) := by
  have hv := (J.unit ht).1
  change damp (J.z t).1 (J.L t ((J.z t).1 (J.V t))) _ _ = _
  rw [J.matrix t ht,hv.1,map_smul,hv.2.2,smul_eq_mul,mul_one]
  rfl

theorem vcd (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 J.V t := (J.cd _ ht).snd.fst
theorem lcd (ht : t ∈ Icc a b) : ContDiffAt ℝ 1 J.L t := (J.cd _ ht).snd.snd

theorem vv (ht : t ∈ Icc a b) : HasDerivAt J.V (deriv J.V t) t :=
  ((J.vcd ht).differentiableAt (by simp)).hasDerivAt

theorem ll (ht : t ∈ Icc a b) : HasDerivAt J.L (deriv J.L t) t :=
  ((J.lcd ht).differentiableAt (by simp)).hasDerivAt

theorem tangent (ht : t ∈ Icc a b) :
    deriv J.L t (J.V t) + J.L t (deriv J.V t) = 0 := by
  have hd := ((J.ll ht).clm_apply (J.vv ht)).hasDerivWithinAt (s := Icc a b)
  have hu := uniqueDiffOn_Icc J.span t ht
  exact ((hd.congr (f₁ := fun _ => (1:ℝ)) (fun _ hx => (J.unit hx).1.2.2.symm)
    (J.unit ht).1.2.2.symm).derivWithin hu).symm.trans
      ((hasDerivWithinAt_const _ _ _).derivWithin hu)

theorem transport_cont (ha : ContinuousOn (P.A₁ δ) (Icc P.a P.v)) :
    ContinuousOn (J.c δ) (Icc a b) := by
  have hv : ContinuousOn J.V (Icc a b) :=
    fun _ ht => (J.vcd ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn J.L (Icc a b) :=
    fun _ ht => (J.lcd ht).continuousAt.continuousWithinAt
  have hp : ContinuousOn (deriv J.V) (Icc a b) := fun _ ht =>
    (((J.vcd ht).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
  exact (hw.clm_apply ((ha.mono J.domain).clm_apply hv)).sub (hw.clm_apply hp)

variable {J}
theorem Bounds.mono (h : J.Bounds C) (hc : C ≤ M) : J.Bounds M :=
  ⟨h.1.mono hc,fun _ ht => ⟨((h.2 _ ht).1.trans hc),((h.2 _ ht).2.trans hc)⟩⟩

theorem Bounds.data (h : J.Bounds M) (ht : t ∈ Icc a b) :
    ‖J.L t‖ ≤ M ∧ ‖deriv J.V t‖ ≤ M ∧ ‖deriv J.L t‖ ≤ M := by
  have hd := ((J.cd _ ht).differentiableAt (by simp)).hasDerivAt
  have h₀ := h.2 _ ht
  simp only [Prod.norm_def,max_le_iff] at h₀
  have hv : deriv J.V t = (deriv J.z t).2.1 :=
    (ReturnLaws.Flow.fst_deriv (ReturnLaws.Flow.snd_deriv hd)).deriv
  have hl : deriv J.L t = (deriv J.z t).2.2 :=
    (ReturnLaws.Flow.snd_deriv (ReturnLaws.Flow.snd_deriv hd)).deriv
  rw [hv,hl]
  exact ⟨h₀.1.2.2,h₀.2.2⟩

end Arc
end Passage
end ReturnLaws
