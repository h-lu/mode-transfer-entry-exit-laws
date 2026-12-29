module

public import Statement
public import Proofs.LateDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The frozen prefactor, including the exact contact value -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}

namespace Strip
variable (h : G.Strip S r T)
include h

theorem transport_integrable :
    IntervalIntegrable S.D.P.transport volume S.D.P.b (S.D.X T) :=
  h.stage.regular.transport_integrable h.stage.regular.center
    (Ioo_subset_Icc_self (h.stage.coord.mem (h.time (right_mem_Icc.mpr h.pos.le))))

theorem transport_cont :
    ContinuousOn (fun t => ∫ x in S.D.P.b..S.D.X t, S.D.P.transport x) (Icc 0 T) := by
  have hh := intervalIntegral.continuousOn_primitive_interval' h.transport_integrable left_mem_uIcc
  rw [uIcc_of_le h.right.le] at hh
  exact hh.comp h.X_cont (fun _ ht => h.coord ht)

theorem deriv_cont : ContinuousOn (deriv S.D.X) (Icc 0 T) :=
  fun _ ht => (cd_deriv (m := 0) (h.stage.coord.1.at_point (h.time ht))
    (by simp)).continuousAt.continuousWithinAt

theorem level_cont : ContinuousOn (fun t => G.level S (S.D.X t)) (Icc 0 T) :=
  fun _ ht => (h.level _ (h.coord ht)).continuousAt.comp_continuousWithinAt (h.X_cont _ ht)

theorem field_cont :
    ContinuousOn (fun t => G.f S 0 (S.D.X t) (G.level S (S.D.X t))) (Icc 0 T) :=
  fun _ ht => (h.field (h.coord ht) (h.levels _ (h.coord ht)).mem).continuousAt.tendsto.comp
    ((h.X_cont _ ht).prodMk_nhds (h.level_cont _ ht))

theorem positive_field (ht : t ∈ Icc (0:ℝ) T) :
    0 < G.f S 0 (S.D.X t) (G.level S (S.D.X t)) :=
  (h.column _ (h.coord ht)).above (h.levels _ (h.coord ht)).lt.le (h.below _ (h.coord ht))

theorem J_zero (m : ℝ) :
    G.f S 0 S.D.P.b m = m^(S.D.p+1) * G.coeff S 0 S.D.P.b m := by
  rw [f_zero,growth,h.stage.regular.stationary,zero_add,pow_succ']
  ring

theorem divided_base (hm : 0 < m) :
    G.divided S (G.h S) S.D.P.b m =
      deriv (G.coeff S 0 S.D.P.b) m / G.coeff S 0 S.D.P.b m := by
  rw [divided,branch_zero G S le_rfl,ite_eq_right (fun hh => hm.ne' hh.1),h_zero,sub_zero,
    h.J_zero,Graph.h,mul_div_mul_left _ _ (pow_ne_zero _ hm.ne')]

end Strip

namespace Rates
variable (h : G.Rates S (G.h S) r T K)
include h

theorem log_coeff :
    G.L S (G.h S) 0 = Real.log (G.coeff S 0 S.D.P.b (G.level S S.D.P.b)) - Real.log S.D.c := by
  have hs := h.strip
  have hb := left_mem_Icc.mpr hs.right.le
  have hc := hs.column _ hb
  have hl := hs.levels _ hb
  have hi : Icc 0 (G.level S S.D.P.b) ⊆ Icc 0 r := Icc_subset_Icc_right hl.lt.le
  have hd (m) (hm : m ∈ Icc (0:ℝ) (G.level S S.D.P.b)) :=
    ((hc.cd (hi hm)).differentiableAt (by simp)).hasDerivAt.log (hc.coeff_pos (hi hm)).ne'
  have hu := h.integral hb
  rw [branch_zero G S le_rfl] at hu
  rw [L,hs.stage.coord.2.1,intervalIntegral.integral_same,add_zero,U,branch_zero G S le_rfl,
    ← hs.shape.germ.leading]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun m => Real.log (G.coeff S 0 S.D.P.b m)) hl.pos.le
    (fun _ hm => (hd _ hm).continuousAt.continuousWithinAt) _ hu
  intro m hm
  rw [hs.divided_base hm.1]
  exact hd m (Ioo_subset_Icc_self hm)

theorem prefactor_zero : G.B S 0 = 1/(S.D.p:ℝ) := by
  have hs := h.strip
  have hb := left_mem_Icc.mpr hs.right.le
  have hl := hs.levels _ hb
  have hc := (hs.column _ hb).coeff_pos hl.mem
  have hm := hl.pos
  have hp := hs.stage.p_cast
  have hv := hs.shape.pos
  rw [B,h.log_coeff,hs.stage.coord.2.1,hs.stage.coord.2.2.1,intervalIntegral.integral_same,
    one_mul,mul_zero,zero_sub,neg_sub,Real.exp_sub,Real.exp_log hv,Real.exp_log hc,hs.J_zero]
  field_simp

theorem prefactor : G.Prefactor S T := by
  have hs := h.strip
  have hp := hs.stage.p_cast
  have hc := hs.shape.pos
  have hd (t) (ht : t ∈ Icc (0:ℝ) T) :
      0 < (S.D.p:ℝ)*S.D.c*G.level S (S.D.X t)^(S.D.p+1) :=
    mul_pos (mul_pos hp hc) (pow_pos (hs.levels _ (hs.coord ht)).pos _)
  refine ⟨h.division,?_,?_,h.prefactor_zero⟩
  · have hv := ((hs.deriv_cont.mul hs.field_cont).div
      ((continuousOn_const (c := (S.D.p:ℝ)*S.D.c)).mul (hs.level_cont.pow _))
      (fun t ht => (hd t ht).ne'))
    exact hv.mul (((continuousOn_const.mul hs.transport_cont).sub h.L_continuous).rexp)
  intro t ht
  exact mul_pos (div_pos (mul_pos (hs.stage.coord.2.2.2.2 _ (hs.time ht)).2.1
    (hs.positive_field ht)) (hd _ ht)) (Real.exp_pos _)

end Rates
end Graph
end ReturnLaws
