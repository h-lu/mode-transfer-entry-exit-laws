module

public import Statement
public import Proofs.ShotVelocity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Euclidean norm tests at a genuine first hit -/

theorem slope_at_arrival {f : ℝ → ℝ} {a x d : ℝ} (hf : HasDerivAt f d x)
    (ha : a < x) (hb : ∀ t ∈ Ico a x, f t < f x) : 0 ≤ d := by
  apply ge_of_tendsto (hf.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x))
  filter_upwards [eventually_mem_set.mpr (Ico_mem_nhdsLT ha)] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hb _ ht).le) (sub_nonpos.mpr ht.2.le)

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}
variable {H B η ρ : ℝ}
open Lyapunov Feedback
variable {ω₀ : ℝ → ℝ} {R Q A : ℝ}
variable {v w u₀ : Vec s} {f : ℝ → Vec s}

def radial (v w : Vec s) := ⟪v,w⟫ / ‖v‖

theorem norm_derivative (hf : HasDerivAt f w x) (hp : 0 < ‖f x‖) :
    HasDerivAt (fun t => ‖f t‖) (radial (f x) w) x := by
  have hh := hf.norm_sq.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hh
  apply hh.congr_deriv
  unfold radial
  field_simp

theorem radial_smul (v w : Vec s) (r : ℝ) : radial v (r • w) = r * radial v w := by
  rw [radial,real_inner_smul_right,radial,mul_div_assoc]

theorem radial_abs (hp : 0 < ‖v‖) (w : Vec s) : |radial v w| ≤ ‖w‖ := by
  rw [radial,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm,← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem radial_close (hp : 0 < ‖v‖) (w u₀ : Vec s) (r : ℝ) :
    |radial v w - r * radial v u₀| ≤ ‖w - r • u₀‖ := by
  rw [← radial_smul,radial,radial,← sub_div,← inner_sub_right]
  exact radial_abs hp _

theorem directional (hp : 0 < ‖v‖) (hm : 0 < M) (hu : ‖u₀‖ = 1)
    (hv : ‖v - M • u₀‖ ≤ M/4) : radial v u₀ ∈ Icc (1/2) 1 := by
  have h₀ := (norm_inner_le_norm (𝕜 := ℝ) (v - M • u₀) u₀)
  rw [Real.norm_eq_abs,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    hu,one_pow,mul_one,mul_one] at h₀
  have h₁ := norm_le_norm_add_norm_sub' v (M • u₀)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm,hu,mul_one] at h₁
  refine ⟨?_,((le_abs_self _).trans (radial_abs hp _)).trans_eq hu⟩
  rw [radial,le_div_iff₀ hp]
  linarith only [(abs_le.mp h₀).1,h₁,hv,hm]


theorem radial_lower (hp : 0 < ‖v‖) (hu : radial v u₀ ∈ Icc (1/2) 1)
    (hr : 0 < r) (hw : ‖w - r • u₀‖ ≤ r/4) : radial v w ∈ Icc (r/4) (2*r) := by
  have h₀ := abs_le.mp ((radial_close hp _ _ _).trans hw)
  constructor
  · linarith only [h₀.1,mul_le_mul_of_nonneg_left hu.1 hr.le]
  linarith only [h₀.2,hr,mul_le_mul_of_nonneg_left hu.2 hr.le]

theorem radial_negative (hp : 0 < ‖v‖) (hu : radial v u₀ ∈ Icc (1/2) 1)
    (hr : r < 0) (hw : ‖w - r • u₀‖ ≤ -r/4) : radial v w < 0 := by
  have h₀ := (abs_le.mp ((radial_close hp _ _ _).trans hw)).2
  linarith only [h₀,hr,mul_le_mul_of_nonpos_left hu.1 hr.le]

namespace Hit
variable (h : S.Hit e d t)
include h

theorem size : ‖S.y e d (S.D.X t)‖ = S.δ := h.2.2.1.2.1

theorem ordered : S.start < S.D.X t := h.2.2.1.1

theorem norm_pos (hs : S.Stage) : 0 < ‖S.y e d (S.D.X t)‖ := hs.pos.trans_eq h.size.symm

theorem radial_nonneg (hs : S.Stage) (ha : S.Axes e d (S.D.X t)) :
    0 ≤ radial (S.y e d (S.D.X t)) (e • deriv (S.y e d) (S.D.X t)) := by
  rw [radial_smul]
  apply mul_nonneg ha.line.pos.le
  apply slope_at_arrival (norm_derivative ha.col.differentiableAt.hasDerivAt
    (h.norm_pos hs)) h.ordered
  intro x hx
  rw [h.size]
  exact h.2.2.1.2.2 x hx

theorem input : HasDerivAt (fun w => S.y e (d*Real.exp w) (S.D.X t)) (S.variation e d (S.D.X t)) 0 := by
  have hc := h.2.1.2.2.2.at_point (x := ((0:ℝ),S.D.X t))
    (show ((0:ℝ),S.D.X t) ∈ {0} ×ˢ Icc S.start (S.D.X t) from ⟨rfl,right_mem_Icc.mpr h.ordered.le⟩)
  exact ((hc.comp (f := fun w : ℝ => (w,S.D.X t)) 0 (by fun_prop)).differentiableAt
    (by simp)).hasDerivAt

theorem input_eq (hs : S.Stage) :
    deriv (fun w => ‖S.y e (d*Real.exp w) (S.D.X t)‖) 0 =
      radial (S.y e d (S.D.X t)) (S.variation e d (S.D.X t)) := by
  have he := (norm_derivative h.input (by simpa using h.norm_pos hs)).deriv
  simpa only [Real.exp_zero,mul_one] using he

theorem time_eq (hs : S.Stage) (ha : S.Axes e d (S.D.X t)) :
    e * deriv (fun u => ‖S.y e d (S.D.X u)‖) t =
      radial (S.y e d (S.D.X t)) (e • deriv (S.y e d) (S.D.X t)) * deriv S.D.X t := by
  have ht := ((hs.coord.1.at_point (Ioc_subset_Icc_self h.1)).differentiableAt (by simp)).hasDerivAt
  have hn := norm_derivative ha.col.differentiableAt.hasDerivAt (h.norm_pos hs)
  rw [radial_smul,mul_assoc]
  exact congrArg (fun w => e*w) (hn.comp t ht).deriv

end Hit
end Shot
end ReturnLaws
