module

public import Statement
public import Proofs.GraphLog

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Quantitative control of the nonlinear tracking errors -/

namespace VectorTaylor.Data
variable {n p : ℕ} {r K m : ℝ} {f : Vec n → Vec n} {v w : Vec n}
    (h : Data (p+1) f r K) (hp : 1 ≤ p)
include h

theorem differential_lip (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖fderiv ℝ f v - fderiv ℝ f w‖ ≤ K * ‖v-w‖ := by
  apply (convex_closedBall (0:Vec n) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y hy => h.slope.diff (by simpa using hy)) _ (by simpa using hw) (by simpa using hv)
  intro y hy
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
  exact h.bound 2 (by omega) y (by simpa using hy)

include hp

theorem differential (hv : ‖v‖ ≤ r) :
    ‖fderiv ℝ f v‖ ≤ K*‖v‖ := by
  have h₀ : fderiv ℝ f 0 = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_one,h.vanish 1 (by omega),norm_zero]
  simpa only [h₀,sub_zero] using h.differential_lip hv (v := v) (w := 0)
    (by rw [norm_zero]; exact h.pos.le)

theorem pair_lip (hm : 2*m ≤ r) (hv : ‖v‖ ≤ 2*m) (hw : ‖w‖ ≤ 2*m) :
    ‖f v - f w‖ ≤ 2*K*m * ‖v-w‖ := by
  have hh {z} (hz : z ∈ Metric.closedBall (0:Vec n) (2*m)) : ‖z‖ ≤ 2*m := by simpa using hz
  apply (convex_closedBall (0:Vec n) (2*m)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun y hy => h.diff ((hh hy).trans hm)) _ (by simpa using hw) (by simpa using hv)
  intro y hy
  exact (h.differential hp ((hh hy).trans hm)).trans
    ((mul_le_mul_of_nonneg_left (hh hy) h.positive.le).trans_eq (by ring))

end VectorTaylor.Data

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov

namespace Meeting
variable (h : G.Meeting S e d x r K L H J)
include h

theorem col : ‖S.y e d x‖ ≤ 2 * S.m e d x := h.loose.size h.station.box.line
theorem vari : ‖S.variation e d x‖ ≤ 2 * S.j e d x := h.loose.tangent h.station.box.line

theorem initial : ‖G.offset S e d x‖ ≤ 4 * S.m e d x :=
  (norm_sub_le _ _).trans ((add_le_add h.col h.size).trans_eq (by ring))

theorem initial₁ : ‖G.offset₁ S e d x‖ ≤ 4 * S.j e d x := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.j]
  exact (add_le_add h.vari (mul_le_mul_of_nonneg_left h.site.bounded.slope h.j.le)).trans_eq (by ring)

theorem err_bound : ‖G.err S e d x‖ ≤ 2*K*S.m e d x * ‖G.offset S e d x‖ :=
  h.station.box.data.pair_lip h.station.box.order h.safe h.col h.size

omit h in
theorem err_decomp (G : Graph s) (S : Shot s) (e d x : ℝ) :
    G.err₁ S e d x = S.D.current x e (S.y e d x) (G.offset₁ S e d x) +
      S.j e d x • (S.D.current x e (S.y e d x) - S.D.current x e (G.onGraph S e d x))
        (G.onTangent S e d x) := by
  rw [err₁,offset₁,map_sub,map_smul,sub_apply,smul_sub]
  unfold Graph.source onGraph onTangent Shot.tangentSource
  abel


theorem err_bound₁ : ‖G.err₁ S e d x‖ ≤ 2*K*S.m e d x * ‖G.offset₁ S e d x‖ +
    2*K*S.j e d x * ‖G.offset S e d x‖ := by
  have hh := h.station.box.data
  have hd : ‖S.D.current x e (S.y e d x)‖ ≤ 2*K*S.m e d x :=
    (hh.differential h.station.box.order (h.col.trans h.safe)).trans
      ((mul_le_mul_of_nonneg_left h.col hh.positive.le).trans_eq (by ring))
  have hl : ‖S.D.current x e (S.y e d x) - S.D.current x e (G.onGraph S e d x)‖ ≤
      K * ‖G.offset S e d x‖ :=
    hh.differential_lip (h.col.trans h.safe) (h.size.trans h.safe)
  rw [err_decomp]
  apply (norm_add_le _ _).trans
  refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h.j]
  have ht : ‖G.onTangent S e d x‖ ≤ 2 := h.site.bounded.slope
  have hb := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul hl ht (norm_nonneg _) ((norm_nonneg _).trans hl))
  exact (mul_le_mul_of_nonneg_left hb h.j.le).trans_eq (by ring)

theorem proj (v : Vec s) :
    ‖v - S.D.P.dual e x v • G.onTangent S e d x‖ ≤ (1+2*K) * ‖v‖ := by
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  have hc : ‖G.onTangent S e d x‖ ≤ 2 := h.site.bounded.slope
  have hk := h.station.box.pos
  exact (add_le_add le_rfl (mul_le_mul (h.station.box.test v) hc (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

theorem drive_bound : ‖G.drive S e d x‖ ≤
    ((1+2*K)*(2*K))*S.m e d x*‖G.offset S e d x‖ := by
  have hk := h.station.box.pos
  exact (h.proj _).trans ((mul_le_mul_of_nonneg_left h.err_bound
    (by positivity : 0 ≤ 1+2*K)).trans_eq (by ring))

theorem drive_bound₁ : ‖G.drive₁ S e d x‖ ≤
    ((1+2*K)*(2*K))*S.m e d x*‖G.offset₁ S e d x‖ +
    (((1+2*K)*(2*K))+K*(2*K)*J)*S.j e d x*‖G.offset S e d x‖ := by
  have hk := h.station.box.pos
  have hm := h.m
  have hj := h.j
  apply (norm_sub_le _ _).trans
  have h₁ := (h.proj (G.err₁ S e d x)).trans (mul_le_mul_of_nonneg_left h.err_bound₁ (by positivity))
  have hb : ‖G.onBend S e d x‖ ≤ J := h.site.bounded.bend
  have h₂ := (h.station.box.test (G.err S e d x)).trans
    (mul_le_mul_of_nonneg_left (h.err_bound.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity : 0 ≤ 2*K)
        h.small) (norm_nonneg _))) hk.le)
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hj]
  exact (add_le_add h₁ (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hj.le)
    hb (norm_nonneg _) (by positivity))).trans_eq (by ring)

end Meeting
end Graph
end ReturnLaws

