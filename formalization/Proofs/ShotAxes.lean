module

public import Statement
public import Proofs.ShotRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact amplitude and complementary equations, including the logarithmic input variation -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}

def source (S : Shot s) (e d x : ℝ) := S.D.nonlin x e (S.y e d x)

def tangentSource (S : Shot s) (e d x : ℝ) :=
  S.D.current x e (S.y e d x) (S.variation e d x)

theorem rhs_deriv (hf : DifferentiableAt ℝ (S.D.nonlin x e) (S.y e d x)) :
    fderiv ℝ (S.rhs e 0 x) (S.y e d x) =
      (1/e) • (S.D.P.A e x + S.D.current x e (S.y e d x)) := by
  exact (((S.D.P.A e x).hasFDerivAt.add hf.hasFDerivAt).const_smul (1/e)).fderiv

structure Axes (S : Shot s) (e d x : ℝ) : Prop where
  line : S.D.P.Line e x
  col : HasDerivAt (S.y e d) ((1/e) • (S.D.P.A e x (S.y e d x) + S.source e d x)) x
  vari : HasDerivAt (S.variation e d)
    ((1/e) • (S.D.P.A e x (S.variation e d x) + S.tangentSource e d x)) x

theorem Model.Valid.axes {F : S.Model e} (hv : F.Valid d x) (hl : S.D.P.Line e x)
    (hf : DifferentiableAt ℝ (S.D.nonlin x e) (S.y e d x)) : S.Axes e d x := by
  refine ⟨hl,hv.deriv,?_⟩
  simpa only [rhs_deriv hf,smul_apply,add_apply,tangentSource] using hv.linear

theorem Model.Valid.initial {F : S.Model e} (hv : F.Valid d x) :
    S.y e d S.start = S.data e d ∧ S.variation e d S.start = S.data e d := by
  have hs := hv.mono left_mem_uIcc
  exact ⟨hs.eq.trans (F.init d),hs.variation_eq.trans (F.tangent_init d)⟩

namespace Axes
variable (h : S.Axes e d x)
include h

theorem m_deriv : HasDerivAt (S.m e d)
    ((1/e) * (S.D.P.linearRate e x * S.m e d x + S.D.P.dual e x (S.source e d x))) x :=
  h.line.amplitude h.col

theorem j_deriv : HasDerivAt (S.j e d)
    ((1/e) * (S.D.P.linearRate e x * S.j e d x + S.D.P.dual e x (S.tangentSource e d x))) x :=
  h.line.amplitude h.vari

theorem z_deriv : HasDerivAt (S.z e d)
    ((1/e) • (S.D.P.damper e x (S.z e d x) + S.D.P.proj e x (S.source e d x))) x :=
  h.line.damped h.col

theorem z₁_deriv : HasDerivAt (S.z₁ e d)
    ((1/e) • (S.D.P.damper e x (S.z₁ e d x) + S.D.P.proj e x (S.tangentSource e d x))) x :=
  h.line.damped h.vari


theorem m_eq : e * deriv (S.m e d) x =
    S.D.P.linearRate e x * S.m e d x + S.D.P.dual e x (S.source e d x) := by
  rw [h.m_deriv.deriv,← mul_assoc,mul_one_div_cancel h.line.pos.ne',one_mul]

theorem j_eq : e * deriv (S.j e d) x =
    S.D.P.linearRate e x * S.j e d x + S.D.P.dual e x (S.tangentSource e d x) := by
  rw [h.j_deriv.deriv,← mul_assoc,mul_one_div_cancel h.line.pos.ne',one_mul]

theorem z_eq : e • deriv (S.z e d) x =
    S.D.P.A e x (S.z e d x) + S.D.P.proj e x (S.source e d x) := by
  rw [h.z_deriv.deriv,smul_smul,mul_one_div_cancel h.line.pos.ne',one_smul]
  rw [show S.z e d x = S.D.P.proj e x (S.y e d x) from rfl,h.line.damp_eq]

theorem m_log (hm : 0 < S.m e d x) :
    e * deriv (fun t => Real.log (S.m e d t)) x - S.D.P.linearRate e x =
      S.D.P.dual e x (S.source e d x) / S.m e d x := by
  rw [(h.m_deriv.log hm.ne').deriv,← h.m_deriv.deriv,← mul_div_assoc,h.m_eq,add_div,
    mul_div_cancel_right₀ _ hm.ne',add_sub_cancel_left]

theorem j_log (hj : 0 < S.j e d x) :
    e * deriv (fun t => Real.log (S.j e d t)) x - S.D.P.linearRate e x =
      S.D.P.dual e x (S.tangentSource e d x) / S.j e d x := by
  rw [(h.j_deriv.log hj.ne').deriv,← h.j_deriv.deriv,← mul_div_assoc,h.j_eq,add_div,
    mul_div_cancel_right₀ _ hj.ne',add_sub_cancel_left]

end Axes

theorem decomp (S : Shot s) (e d x : ℝ) :
    S.y e d x = S.m e d x • S.D.P.unit e x + S.z e d x := by
  unfold z
  abel

theorem var_decomp (S : Shot s) (e d x : ℝ) :
    S.variation e d x = S.j e d x • S.D.P.unit e x + S.z₁ e d x := by
  unfold z₁
  abel


theorem Model.direct (F : S.Model e) (hs : S.Stage) (hu : S.fromU = false)
    (hl : S.D.P.Line e S.left) (hp : 0 < S.M e d S.left)
    (hm : S.M e d S.left < S.δ) (hC : 0 ≤ C) (ξ : ℝ) :
    S.Entrance e d C ξ ∧ S.z e d S.left = 0 ∧ S.z₁ e d S.left = 0 := by
  have hi : S.start = S.left := by simp [start,hu]
  have hd : S.data e d = S.M e d S.left • S.D.P.unit e S.left := by simp [data,hu]
  have h₀ : S.NoHit e d (-S.T₁) := by
    apply F.no_hit hs (left_mem_Icc.mpr hs.endpoints)
    intro x hx
    change x ∈ Icc S.start S.left at hx
    rw [← hi,Icc_self,mem_singleton_iff] at hx
    rw [hx,F.init,hd,norm_smul,Real.norm_eq_abs,abs_of_pos hp,hl.norm,mul_one]
    exact hm
  have hv := (F.of_clear hs h₀).initial
  rw [hi,hd] at hv
  have h₁ : S.m e d S.left = S.M e d S.left := by
    rw [m,hv.1,map_smul,hl.pair,smul_eq_mul,mul_one]
  have h₂ : S.j e d S.left = S.M e d S.left := by
    rw [j,hv.2,map_smul,hl.pair,smul_eq_mul,mul_one]
  have h₃ : S.z e d S.left = 0 := by rw [z,h₁,hv.1,sub_self]
  have h₄ : S.z₁ e d S.left = 0 := by rw [z₁,h₂,hv.2,sub_self]
  refine ⟨⟨h₀,?_,fun _ => ⟨h₁,h₂,h₃,h₄⟩,by simp [hu]⟩,h₃,h₄⟩
  rw [h₁,h₂,div_self hp.ne',sub_self,abs_zero,zero_add]
  exact mul_nonneg hC (Real.exp_pos _).le

end Shot
end ReturnLaws
