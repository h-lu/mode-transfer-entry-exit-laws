module

public import Statement
public import Proofs.LineDerivative
public import Proofs.Jets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Unique normalized correction to a dual row at one order -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}


def correct (A : Op n) (l : ℝ) (v : Vec n) (w z : Row n) :=
  (z v • w - z).comp (damp A l v w).inverse

def Equation (A : Op n) (l : ℝ) (v : Vec n) (w z u : Row n) (b : ℝ) :=
  u v = 0 ∧ z + (u.comp A - l • u - b • w) = 0

theorem damp_v (hv : UnitLine A l v w) : damp A l v w v = -v := by
  change A v - w v • v - l • v = _
  rw [hv.1.1,hv.1.2.2,one_smul]
  abel

theorem damp_left (hu : u v = 0) : u.comp (damp A l v w) = u.comp A - l • u := by
  ext y
  change u (A y - w y • v - l • y) = u (A y) - l • u y
  rw [map_sub,map_sub,map_smul,map_smul,hu,smul_zero,sub_zero]

theorem correct_comp (hl : Leader A l 0) (hv : UnitLine A l v w) (z : Row n) :
    (correct A l v w z).comp (damp A l v w) = z v • w - z := by
  ext y
  have hi := (hl.damped hv.1).invertible
  rw [correct,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    hi.inverse_apply_eq.mpr rfl]

theorem correct_valid (hl : Leader A l 0) (hv : UnitLine A l v w) (z : Row n) :
    Equation A l v w z (correct A l v w z) (z v) := by
  have hh := correct_comp hl hv z
  have h₁ := DFunLike.congr_fun hh v
  rw [ContinuousLinearMap.comp_apply,damp_v hv,map_neg,sub_apply,smul_apply,hv.1.2.2,
    smul_eq_mul,mul_one,sub_self,neg_eq_zero] at h₁
  rw [damp_left h₁] at hh
  refine ⟨h₁,?_⟩
  rw [hh]
  abel

theorem Equation.unique (h : Equation A l v w z u b) (hl : Leader A l 0)
    (hv : UnitLine A l v w) : u = correct A l v w z ∧ b = z v := by
  have hh := h.2
  rw [← damp_left h.1] at hh
  have he := DFunLike.congr_fun hh v
  rw [add_apply,sub_apply,ContinuousLinearMap.comp_apply,damp_v hv,map_neg,h.1,
    smul_apply,hv.1.2.2,smul_eq_mul,mul_one,zero_apply] at he
  have hb : b = z v := by linarith
  refine ⟨?_,hb⟩
  rw [hb] at hh
  have hl' : u.comp (damp A l v w) = z v • w - z := by
    rw [add_comm,sub_add_eq_add_sub] at hh
    exact eq_sub_of_add_eq (sub_eq_zero.mp hh)
  ext y
  obtain ⟨x,rfl⟩ := (hl.damped hv.1).invertible.surjective y
  exact DFunLike.congr_fun (hl'.trans (correct_comp hl hv z).symm) x

theorem correct_cd {A : ℝ → Op n} {l : ℝ → ℝ} {v : ℝ → Vec n} {w z : ℝ → Row n}
    (hA : ContDiffAt ℝ ∞ A x) (hl : ContDiffAt ℝ ∞ l x) (hv : ContDiffAt ℝ ∞ v x)
    (hw : ContDiffAt ℝ ∞ w x) (hz : ContDiffAt ℝ ∞ z x)
    (hd : (damp (A x) (l x) (v x) (w x)).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => correct (A y) (l y) (v y) (w y) (z y)) x := by
  have hh : ContDiffAt ℝ ∞ (fun y => damp (A y) (l y) (v y) (w y)) x :=
    (hA.sub (cd_outer hw hv)).sub (hl.smul (contDiffAt_const (c := (1:Op n))))
  exact (((hz.clm_apply hv).smul hw).sub hz).clm_comp (hd.contDiffAt_map_inverse.comp x
    (g := fun B : Op n => B.inverse) hh)

end Adjoint
end ReturnLaws
