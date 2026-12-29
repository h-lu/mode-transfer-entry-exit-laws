module

public import Statement
public import Proofs.LateVariation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Sensitivity of the exact first-hit height, including both endpoints -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
variable {s : ℕ} {S : Shot s} {t u T e d a b x C K L r tol η : ℝ}
    {ω₀ : ℝ → ℝ}

def sphere (S : Shot s) (e d : ℝ) (z : ℝ × ℝ) := ‖S.y e (d*Real.exp z.1) z.2‖
def speedAt (S : Shot s) (e d x : ℝ) :=
  radial (S.y e d x) (S.D.field x (S.y e d x) e)
def responseAt (S : Shot s) (e d x : ℝ) :=
  radial (S.y e d x) (S.variation e d x)

namespace Hit
variable (h : S.Hit e d t) (hs : S.Stage)
include h hs

theorem sphere_diff : DifferentiableAt ℝ (S.sphere e d) (0,S.D.X t) := by
  have hc := h.2.1.2.2.2.at_point (x := ((0:ℝ),S.D.X t))
    ⟨rfl,right_mem_Icc.mpr h.ordered.le⟩
  exact (hc.differentiableAt (by simp)).norm ℝ
    (norm_pos_iff.mp (by simpa using h.norm_pos hs))

theorem sphere_input : fderiv ℝ (S.sphere e d) (0,S.D.X t) (1,0) =
    S.responseAt e d (S.D.X t) := by
  have hd : HasDerivAt (fun y => S.sphere e d (y,S.D.X t))
      (fderiv ℝ (S.sphere e d) (0,S.D.X t) (1,0)) 0 :=
    (h.sphere_diff hs).hasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun y => (y,S.D.X t))
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  exact hd.deriv.symm.trans (h.input_eq hs)

theorem sphere_space : fderiv ℝ (S.sphere e d) (0,S.D.X t) (0,1) =
    (1/e)*S.speedAt e d (S.D.X t) := by
  have hd : HasDerivAt (fun x => S.sphere e d (0,x))
      (fderiv ℝ (S.sphere e d) (0,S.D.X t) (0,1)) (S.D.X t) :=
    (h.sphere_diff hs).hasFDerivAt.comp_hasDerivAt (S.D.X t) (f := fun x => (0,x))
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  simp only [sphere,Real.exp_zero,mul_one] at hd
  have hy := h.2.1.2.1.2 _ right_mem_uIcc
  have hn := norm_derivative hy (h.norm_pos hs)
  rw [radial_smul] at hn
  exact hd.unique hn

end Hit


namespace Shooting
variable (h : S.Shooting T e)
include h

theorem log_within (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => Real.log (S.target e y)) (-S.sensitivity T e t) (Icc 0 T) t := by
  rw [sensitivity,neg_neg]
  exact (((h.smooth _ ht).differentiableWithinAt (by simp)).log (h.target_pos ht).ne').hasDerivWithinAt

theorem implicit_eq (hs : S.Stage) (ht : t ∈ Icc 0 T) :
    let d := S.target e t
    let x := S.D.X t
    e * S.sensitivity T e t * S.responseAt e d x =
      deriv S.D.X t * S.speedAt e d x := by
  let d := S.target e t
  let ζ (y : ℝ) := (Real.log (S.target e y) - Real.log d, S.D.X y)
  have hz : ζ t = (0,S.D.X t) := by simp [ζ,d]
  have hsph (y : ℝ) (hy : y ∈ Icc 0 T) : S.sphere e d (ζ y) = S.δ := by
    have hd := h.target_pos ht
    unfold sphere ζ
    dsimp
    rw [Real.exp_sub,Real.exp_log (h.target_pos hy),Real.exp_log hd,mul_div_cancel₀ _ hd.ne']
    exact (h.hit hy).size
  have hh := h.hit ht
  have hx := ((hs.coord.1.at_point (Ioc_subset_Icc_self hh.1)).differentiableAt (by simp)).hasDerivAt
  have hu : HasDerivWithinAt ζ (-S.sensitivity T e t,deriv S.D.X t) (Icc 0 T) t :=
    ((h.log_within ht).sub_const _).prodMk hx.hasDerivWithinAt
  have hf : DifferentiableAt ℝ (S.sphere e d) (ζ t) := by rw [hz]; exact hh.sphere_diff hs
  have hl := hf.hasFDerivAt.comp_hasDerivWithinAt t hu
  have hi := uniqueDiffOn_Icc h.length t ht
  have hw := (hl.congr (f₁ := fun _ => S.δ) (fun _ hy => (hsph _ hy).symm)
    (hsph t ht).symm).derivWithin hi
  rw [(hasDerivAt_const t S.δ).hasDerivWithinAt.derivWithin hi,hz,
    show (-S.sensitivity T e t,deriv S.D.X t) =
      -S.sensitivity T e t • ((1:ℝ),(0:ℝ)) + deriv S.D.X t • ((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hh.sphere_input hs,hh.sphere_space hs] at hw
  have he := h.pos
  field_simp at hw
  dsimp only
  linarith only [hw]

end Shooting
end Shot
end ReturnLaws
