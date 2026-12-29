module

public import Statement
public import Proofs.MovingBranch
public import Proofs.TerminalRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Quadratic remainder at the displaced reference state -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {a₀ : Launch q n d} {u : Launch q n d × ℝ} {v : Vec n}
variable {w' wₛ : Vec d} {y' Y : Vec n} {B p : ℝ}

def quick (R : Plant K D γ ρ) (i : Vec q) (x e : ℝ) (w : Vec d) (y : Vec n) :=
  (R.values i e x w y).2.2

def tangentAt (R : Plant K D γ ρ) (i : Vec q) (x e : ℝ) (w : Vec d) :=
  R.linear (address D i x w 0 e)

theorem quick_split (R : Plant K D γ ρ) (i : Vec q) (x e : ℝ) (w : Vec d) (z : ℝ) (v : Vec n) :
    R.quick i x e w (z • v) =
      R.tangentAt i x e w (z • v) + z^2 • R.defect (point D i x e w,z,v) :=
  (eq_add_of_sub_eq' (R.defect_mul (point D i x e w) z v).symm)

theorem Bounds.quick_sum (h : R.Bounds M) (i : Vec q) (x e : ℝ) (w : Vec d) (y v : Vec n) :
    ‖R.quick i x e w (y+v) - R.quick i x e w y - R.quick i x e w v‖ ≤ M*‖v‖*‖y‖ := by
  let f := fun y => address D i x w y e
  let u : Input q n d := (0,0,0,v,0)
  have hh := translate_bound (R.smooth.differentiable (by simp)) h.slope (f y) (f 0) u
  have hu : ‖u‖ = ‖v‖ := by simp [u,Prod.norm_def]
  have he (t) : f t + u = f (t+v) := by simp [f,u,address,Prod.mk_add_mk]
  have hd : ‖f y-f 0‖ = ‖y‖ := by rw [← dist_eq_norm]; simp [f,address,Prod.dist_eq]
  rw [hu,hd,he,he,zero_add] at hh
  change ‖((R.φ (f (y+v))).2.2 - (R.φ (f 0)).2.2) - ((R.φ (f y)).2.2 -
    (R.φ (f 0)).2.2) - ((R.φ (f v)).2.2 - (R.φ (f 0)).2.2)‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  exact (norm_snd_le _).trans ((norm_snd_le _).trans hh)

theorem Bounds.tangent_gap (h : R.Bounds M) (i : Vec q) (x e : ℝ) (w w' : Vec d) :
    ‖R.tangentAt i x e w - R.tangentAt i x e w'‖ ≤ M*‖w-w'‖ := by
  apply (h.jac (address D i x w 0 e) (address D i x w' 0 e)).trans_eq
  rw [← dist_eq_norm,← dist_eq_norm]
  simp [address,Prod.dist_eq]

theorem Branch.size_bend (h : R.Branch r M) (hu : (a₀,z) ∈ window K D r) :
    ‖R.bend (a₀,z)‖ ≤ M*z^2 := by
  rw [bend,norm_smul,Real.norm_of_nonneg (sq_nonneg _),mul_comm M]
  exact mul_le_mul_of_nonneg_left (h.curve.size _ hu) (sq_nonneg _)

theorem Branch.size_beam (h : R.Branch r M) (hu : (a₀,z) ∈ window K D r) :
    ‖R.beam (a₀,z)‖ ≤ 2*|z| := by
  rw [Plant.beam,norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (h.usable hu).high.le (abs_nonneg _)

theorem point_gap (D : Vec q → Passage n d m) (i : Vec q) (x e : ℝ) (w : Vec d) :
    ‖point D i x e w - (axis D i x).1‖ = max |e| ‖w-(D i).w₀‖ := by
  rw [← dist_eq_norm,← dist_eq_norm]
  simp [point,axis,pin,Prod.dist_eq]

theorem Branch.change (h : R.Branch r M) (hl : R.Bounds M)
    (hu : (axis D i x,z) ∈ window K D r)
    (he : 0 < e) (ht : M*e ≤ 1)
    (hw : ‖w'-(D i).w₀‖ ≤ M*e) (hs : ‖w'-wₛ‖ ≤ e^2) :
    let b := R.beam (axis D i x,z)
    let A := R.tangentAt i x e wₛ
    let A₀ := R.tangentAt i x 0 (D i).w₀
    ‖R.quick i x e w' b - R.quick i x 0 (D i).w₀ b - (A-A₀) b‖ ≤
      (M*e^2)*(2*|z|) + z^2*(M*(M*e)) := by
  let a := axis D i x
  let v := R.direction (a,z)
  let b := R.beam (a,z)
  have hm := hl.pos
  have hp : ‖point D i x e w' - a.1‖ ≤ M*e := by
    rw [point_gap,abs_of_pos he]
    exact max_le (le_mul_of_one_le_left he.le h.large) hw
  have hc := h.defect_change hu.1 (abs_le.mpr hu.2) (hp.trans ht)
  have hb := (hl.tangent_gap i x e w' wₛ).trans (mul_le_mul_of_nonneg_left hs hm.le)
  let U := R.tangentAt i x e w' - R.tangentAt i x e wₛ
  let V := R.defect (point D i x e w',z,v)-R.defect (a.1,z,v)
  have hj : ‖U b + z^2 • V‖ ≤ _ := (norm_add_le ..).trans (add_le_add
    ((U.le_of_opNorm_le hb b).trans
      (mul_le_mul_of_nonneg_left (h.size_beam hu) (by positivity : 0 ≤ M*e^2)))
    (show ‖z^2 • V‖ ≤ z^2*(M*(M*e)) from by
      rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left hp hm.le)) (sq_nonneg _)))
  apply le_trans _ hj
  change ‖R.quick i x e w' (z • v) - R.quick i x 0 (D i).w₀ (z • v) -
    (R.tangentAt i x e wₛ-R.tangentAt i x 0 (D i).w₀) (z • v)‖ ≤ _
  rw [quick_split,quick_split,sub_apply]
  change _ ≤ ‖(R.tangentAt i x e w' - R.tangentAt i x e wₛ) (z • v) +
    z^2 • (R.defect (point D i x e w',z,v)-R.defect (point D i x 0 (D i).w₀,z,v))‖
  rw [sub_apply,smul_sub]
  exact le_of_eq (congrArg norm (by abel))

end Plant
end Passage
end ReturnLaws
