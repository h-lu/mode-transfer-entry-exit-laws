module

public import Statement
public import Proofs.FeedbackBounds

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Differentiating the actual transported direction and its normalized dual -/

set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}
variable {s t u z M K L ξ tol : ℝ}

structure Line (P : Contact d) (e x : ℝ) : Prop where
  pos : 0 < e
  size : 0 < ‖P.Y e x‖
  back : P.back e x (P.unit e x) ≠ 0
  pair : P.dual e x (P.unit e x) = 1
  norm : ‖P.unit e x‖ = 1
  size_deriv : HasDerivAt (fun t => ‖P.Y e t‖)
    ((1/e) * (P.linearRate e x * ‖P.Y e x‖)) x
  direction : HasDerivAt (P.unit e)
    ((1/e) • (P.A e x (P.unit e x) - P.linearRate e x • P.unit e x)) x
  test : HasDerivAt (P.dual e)
    ((1/e) • (P.linearRate e x • P.dual e x - (P.dual e x).comp (P.A e x))) x

theorem Linear.direction (hl : P.Linear e) (he : 0 < e) (hx : x ∈ Icc P.u P.v)
    (hp : 0 < ‖P.Y e x‖) :
    HasDerivAt (P.unit e)
      ((1/e) • (P.A e x (P.unit e x) - P.linearRate e x • P.unit e x)) x := by
  have hy := hl.2.2 x hx
  have hn := (hy.differentiableAt.norm ℝ (norm_pos_iff.mp hp)).hasDerivAt
  apply ((hn.inv hp.ne').fun_smul hy).congr_deriv
  simp only [unit,Pi.inv_apply,linearRate,map_smul,smul_sub,smul_smul]
  match_scalars <;> field_simp


theorem Regular.line_at (h : P.Regular n) (he : 0 < e)
    (hl : P.Linear e) (hA : ContinuousOn (P.A e) (Icc P.u P.v))
    (hx : x ∈ Ioo P.u P.v) (hp : 0 < ‖P.Y e x‖)
    (hk : P.back e x (P.unit e x) ≠ 0) (hd : P.dual e x (P.unit e x) = 1) :
    P.Line e x := by
  have hm := Ioo_subset_Icc_self hx
  have hu := hl.direction he hm hp
  refine ⟨he,hp,hk,hd,?_,?_,hu,?_⟩
  · rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · have hy := hl.2.2 x hm
    apply ((hy.differentiableAt.norm ℝ (norm_pos_iff.mp hp)).hasDerivAt).congr_deriv
    unfold linearRate
    field_simp
  have hb := (h.back_deriv hA hm).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hpair : HasDerivAt (fun y => P.back e y (P.unit e y))
      ((P.lam x - P.linearRate e x)/e * P.back e x (P.unit e x)) x := by
    apply (hb.clm_apply hu).congr_deriv
    simp only [smul_apply,ContinuousLinearMap.comp_apply,
      sub_apply,one_apply_eq_self,map_sub,map_smul,smul_eq_mul]
    ring
  apply ((hpair.inv hk).fun_smul hb).congr_deriv
  ext v
  simp only [dual,Pi.inv_apply,smul_apply,ContinuousLinearMap.comp_apply,
    sub_apply,add_apply,one_apply_eq_self,
    map_sub,map_smul,smul_eq_mul]
  field_simp
  ring

theorem Regular.line (h : P.Regular n) (hc : P.Controlled) (hx : x ∈ Ioo P.u P.v) :
    ∀ᶠ z in tube x, P.Line z.1 z.2 := by
  filter_upwards [h.positive hc hx,tube_pos x,Eventually.prod_inl h.linear (𝓝 x),
    Eventually.prod_inl h.coeff_cont (𝓝 x),
    Eventually.prod_inr (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hx)) (𝓝[>] (0:ℝ))]
    with z hp he hl hA hz
  exact h.line_at he hl hA hz hp.2.1 hp.2.2.1 hp.2.2.2

def proj (P : Contact d) (e x : ℝ) (v : Vec d) :=
  v - P.dual e x v • P.unit e x

def damper (P : Contact d) (e x : ℝ) :=
  P.A e x - outer (P.unit e x) (P.dual e x)

namespace Line
variable (h : P.Line e x) {y : ℝ → Vec d} {v : Vec d}
include h

theorem annihilate (w : Vec d) : P.dual e x (P.proj e x w) = 0 := by
  rw [proj,map_sub,map_smul,smul_eq_mul,h.pair,mul_one,sub_self]

theorem damp_eq (w : Vec d) :
    P.damper e x (P.proj e x w) = P.A e x (P.proj e x w) := by
  simp [damper,outer,h.annihilate]

theorem amplitude (hy : HasDerivAt y ((1/e) • (P.A e x (y x) + v)) x) :
    HasDerivAt (fun t => P.dual e t (y t))
      ((1/e) * (P.linearRate e x * P.dual e x (y x) + P.dual e x v)) x := by
  apply (h.test.clm_apply hy).congr_deriv
  simp only [smul_apply,sub_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,map_smul,map_add]
  ring

theorem complement (hy : HasDerivAt y ((1/e) • (P.A e x (y x) + v)) x) :
    HasDerivAt (fun t => P.proj e t (y t))
      ((1/e) • (P.A e x (P.proj e x (y x)) + P.proj e x v)) x := by
  apply (hy.sub ((h.amplitude hy).fun_smul h.direction)).congr_deriv
  simp only [proj,map_sub,map_smul,smul_add,smul_sub,smul_smul]
  module


theorem damped (hy : HasDerivAt y ((1/e) • (P.A e x (y x) + v)) x) :
    HasDerivAt (fun t => P.proj e t (y t))
      ((1/e) • (P.damper e x (P.proj e x (y x)) + P.proj e x v)) x := by
  rw [h.damp_eq]
  exact h.complement hy

theorem direction_eq : e • deriv (P.unit e) x =
    P.A e x (P.unit e x) - P.linearRate e x • P.unit e x := by
  rw [h.direction.deriv,smul_smul,mul_one_div_cancel h.pos.ne',one_smul]

theorem test_eq : e • deriv (P.dual e) x =
    P.linearRate e x • P.dual e x - (P.dual e x).comp (P.A e x) := by
  rw [h.test.deriv,smul_smul,mul_one_div_cancel h.pos.ne',one_smul]

end Line
end Contact
end ReturnLaws
