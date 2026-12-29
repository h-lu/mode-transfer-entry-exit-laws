module

public import Statement
public import Proofs.ContactTransport
public import Proofs.Evolution
public import Proofs.Scalar

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The actual Picard column on the closed contact interval -/

theorem widen_interval {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, P y) :
    ∃ l < a, ∃ r > b, ∀ x ∈ Icc l r, P x := by
  obtain ⟨u,hu,hu'⟩ := Metric.mem_nhds_iff.mp (h a (left_mem_Icc.mpr hab))
  obtain ⟨v,hv,hv'⟩ := Metric.mem_nhds_iff.mp (h b (right_mem_Icc.mpr hab))
  rw [Real.ball_eq_Ioo] at hu' hv'
  refine ⟨a-u/2,by linarith,b+v/2,by linarith,?_⟩
  rintro x ⟨hl,hr⟩
  rcases lt_or_ge x a with h₁|h₁
  · exact hu' (a := x) ⟨by linarith,by linarith⟩
  rcases lt_or_ge b x with h₂|h₂
  · exact hv' (a := x) ⟨by linarith,by linarith⟩
  · exact (h _ ⟨h₁,h₂⟩).self_of_nhds

theorem Moving.Frame.Flow.scale {n : ℕ} {F : Moving.Frame n} {Y : ℝ → Vec n} {a b d e : ℝ}
    (h : F.Flow Y a b d e) (c : ℝ) :
    F.Flow (fun t => c • Y t) a b d e := by
  intro x hx
  have hp : F.perp (fun t => c • Y t) x = c • F.perp Y x := by
    simp only [Moving.Frame.perp,Moving.Frame.amp,map_smul,smul_eq_mul,smul_sub,smul_smul]
  rw [hp,map_smul,map_smul,smul_comm (d/e) c,← smul_add]
  exact (h _ hx).const_smul c

open Moving
set_option synthInstance.maxHeartbeats 160000
namespace Contact
variable {d n j : ℕ} {P : Contact d} {e a b x T δ C : ℝ}

def scaled (P : Contact d) (e x : ℝ) := (P.D e)⁻¹ • P.Z e x
def reverseCol (P : Contact d) (e x : ℝ) := (Moving.pair d).symm (P.back e x)

namespace Regular
variable (h : P.Regular n)
include h

theorem coeff_near : Small fun e => ∀ x ∈ Icc P.u P.v, ∀ᶠ y in 𝓝 x,
    ContinuousAt (P.A e) y := by
  apply compact_tube isCompact_Icc
  intro x hx
  apply tube_local (P := fun e y => ContinuousAt (P.A e) y)
  filter_upwards [((h.matrix_at hx).of_le (m := 0)
    (by simp)).eventually (by simp) |>.filter_mono (tube_le x)] with z hz
  exact hz.continuousAt.comp (f := fun y => (z.1,y)) (by fun_prop)

theorem coeff_cont : Small fun e => ContinuousOn (P.A e) (Icc P.u P.v) := by
  filter_upwards [h.coeff_near] with e he
  exact fun _ hx => (he _ hx).self_of_nhds.continuousWithinAt

theorem linear : Small fun e => P.Linear e := by
  filter_upwards [h.coeff_near,h.coeff_cont] with e he hc
  obtain ⟨l,hl,r,hr,ht⟩ := widen_interval h.uv.le he
  have ht' : ContinuousOn (P.A e) (Icc l r) := fun _ hx => (ht _ hx).continuousWithinAt
  have hu : P.u ∈ Icc l r := ⟨hl.le,h.uv.le.trans hr.le⟩
  obtain ⟨hi,hd⟩ := evol_vector (e := e) ht' hu (P.input e)
  refine ⟨evolves_of_continuous hc e,hi,?_⟩
  intro x hx
  have h₀ := Icc_subset_Ioo hl hr hx
  exact (hd _ (Ioo_subset_Icc_self h₀)).hasDerivAt (Icc_mem_nhds h₀.1 h₀.2)

theorem lam_cont : ContinuousOn P.lam (Icc P.u P.v) := by
  refine ContinuousOn.congr (f := deriv P.S) ?_ (fun x hx => (h.data hx).2.2.deriv.symm)
  exact fun _ hx => (cd_deriv (m := 0) (h.action.at_point hx)
    (by simp)).continuousAt.continuousWithinAt

theorem perturb_identity : Small fun e => ∀ x ∈ Icc P.u P.v,
    e • P.frame.H e x = P.A e x - P.A 0 x :=
  compact_tube isCompact_Icc fun x hx => (quotient₀_near (h.matrix_at hx)).filter_mono (tube_le x)


theorem normalized : Small fun e => ∀ x ∈ Icc P.u P.v, HasDerivAt (P.Z e)
    ((1/e) • (P.A e x (P.Z e x) - P.lam x • P.Z e x)) x := by
  filter_upwards [h.linear] with e he
  intro x hx
  have hd := (((h.data hx).2.2.neg.div_const e).exp).fun_smul (he.2.2 _ hx)
  apply hd.congr_deriv
  unfold Z
  rw [map_smul,smul_sub]
  simp only [smul_smul,Pi.neg_apply]
  match_scalars <;> ring

theorem generator : Small fun e => ∀ x ∈ Icc P.u P.v,
    P.frame.B x + outer (P.frame.V x) (P.frame.L x) + e • P.frame.H e x =
      P.A e x - P.lam x • (1:Op d) := by
  filter_upwards [h.perturb_identity] with e he
  intro x hx
  rw [he _ hx]
  apply ContinuousLinearMap.ext
  intro z
  simp only [add_apply,sub_apply,smul_apply,one_apply_eq_self,outer,
    ContinuousLinearMap.smulRight_apply,h.block_act hx]
  abel

theorem Z_flow : Small fun e => P.frame.Flow (P.Z e) P.u P.v 1 e := by
  filter_upwards [ScaleLimit.pos,h.generator,h.normalized] with e he hg hn
  intro x hx
  apply (hn _ hx).hasDerivWithinAt.congr_deriv
  have hh := DFunLike.congr_fun (hg _ hx) (P.Z e x)
  simp only [add_apply,sub_apply,smul_apply,one_apply_eq_self,outer,
    ContinuousLinearMap.smulRight_apply] at hh
  rw [← hh,smul_add,← mul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  simp only [Moving.Frame.perp,Moving.Frame.amp,map_sub,map_smul,h.right_block hx,
    smul_neg,sub_neg_eq_add]

theorem scaled_flow : Small fun e => P.frame.Flow (P.scaled e) P.u P.v 1 e := by
  filter_upwards [h.Z_flow] with e he
  exact he.scale _

end Regular

theorem fixed_end (P : Contact d) (he : P.D e ≠ 0) :
    P.frame.amp (P.scaled e) P.v = 1 := by
  rw [Moving.Frame.amp,scaled,frame_end,map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ he

end Contact
end ReturnLaws
