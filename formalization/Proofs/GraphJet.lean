module

public import Statement
public import Proofs.GraphPatch
public import Proofs.ShotPoint

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Differentiating the graph equation in the amplitude variable -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}

def jac (G : Graph s) (e x m : ℝ) := fderiv ℝ (slice G.Y e) (x,m)
def jac₂ (G : Graph s) (e x m : ℝ) :=
  (fderiv ℝ (fderiv ℝ (slice G.Y e)) (x,m)).flip ((0:ℝ),1)

def source (G : Graph s) (S : Shot s) (e x m : ℝ) :=
  S.D.current x e (G.Y e x m) (G.tangentY e x m)

theorem jac_x (hd : DifferentiableAt ℝ (slice G.Y e) (x,m)) :
    HasDerivAt (fun u => G.Y e u m) (G.jac e x m (1,0)) x :=
  hd.hasFDerivAt.comp_hasDerivAt x (f := fun u => (u,m))
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x m))

theorem jac_m (hd : DifferentiableAt ℝ (slice G.Y e) (x,m)) :
    HasDerivAt (G.Y e x) (G.jac e x m (0,1)) m :=
  partial_eq hd

theorem jac_tangent (hd : ContDiffAt ℝ 2 (slice G.Y e) (x,m)) :
    HasFDerivAt (slice G.tangentY e) (G.jac₂ e x m) (x,m) := by
  have h₁ := (hd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₂ := h₁.hasFDerivAt.clm_apply (hasFDerivAt_const ((0:ℝ),(1:ℝ)) (x,m))
  rw [ContinuousLinearMap.comp_zero,zero_add] at h₂
  apply h₂.congr_of_eventuallyEq
  filter_upwards [hd.eventually (by simp)] with ⟨y,t⟩ hy
  exact (jac_m (hy.differentiableAt (by simp))).deriv

namespace Site
variable (h : G.Site S e x m J)
include h

theorem y_deriv : HasDerivAt (G.Y e x) (G.tangentY e x m) m :=
  (jac_m (h.smooth.differentiableAt (by simp))).differentiableAt.hasDerivAt

theorem tangent_eq : G.tangentY e x m = G.jac e x m (0,1) :=
  (jac_m (h.smooth.differentiableAt (by simp))).deriv

theorem bend_eq : G.bend e x m = G.jac₂ e x m (0,1) :=
  ((jac_tangent h.smooth).comp_hasDerivAt m (f := fun u => (x,u))
    ((hasDerivAt_const m x).prodMk (hasDerivAt_id' m))).deriv

theorem tangent_pair :
    dual S e x (G.tangentY e x m) = 1 := by
  have he : (fun u => dual S e x (G.Y e x u)) =ᶠ[𝓝 m] id :=
    h.invariant.mono fun _ hv => hv.2.1
  exact (((dual S e x).hasFDerivAt.comp_hasDerivAt m h.y_deriv).congr_of_eventuallyEq
    he.symm).unique (hasDerivAt_id m)

theorem vector : G.jac e x m (e,G.f S e x m) = S.D.field x (G.Y e x m) e := by
  have h₁ := h.smooth.differentiableAt (by simp)
  have he := h.invariant.self_of_nhds.2.2
  rw [(jac_x h₁).deriv,(jac_m h₁).deriv,← map_smul,← map_smul,← map_add] at he
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,add_zero,zero_add] using he


theorem vector_near :
    ∀ᶠ u in 𝓝 m, G.jac e x u (e,G.f S e x u) = S.D.field x (G.Y e x u) e := by
  filter_upwards [h.invariant,((continuousAt_const (y := x)).prodMk
    (continuousAt_id (x := m))).eventually (h.smooth.eventually (by simp))] with u hu hd
  simp only [id_eq] at hd
  have h₁ := hd.differentiableAt (by simp)
  have he := hu.2.2
  rw [(jac_x h₁).deriv,(jac_m h₁).deriv,← map_smul,← map_smul,← map_add] at he
  simpa only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,add_zero,zero_add] using he

variable (hm : 0 < m) (hn : DifferentiableAt ℝ (S.D.nonlin x e) (G.Y e x m))

omit h hn in
theorem f_eq (hm : 0 < m) :
    G.f S e x m = rate S e x*m + dual S e x (S.D.N x (G.Y e x m) e) := by
  rw [Graph.f,mul_add,mul_comm m (rate S e x),← mul_assoc,← pow_succ',
    Graph.coeff,ite_eq_right hm.ne',mul_div_cancel₀ _ (pow_ne_zero _ hm.ne')]

include hn in
theorem n_deriv :
    HasDerivAt (fun u => S.D.N x (G.Y e x u) e) (G.source S e x m) m :=
  hn.hasFDerivAt.comp_hasDerivAt m h.y_deriv

include hn hm

theorem f_deriv : HasDerivAt (G.f S e x)
    (rate S e x + dual S e x (G.source S e x m)) m := by
  have hd := ((hasDerivAt_id' m).const_mul (rate S e x)).add
    ((dual S e x).hasFDerivAt.comp_hasDerivAt m (h.n_deriv hn))
  rw [mul_one] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hm] with u hu
  exact f_eq hu

theorem differentiated :
    G.jac₂ e x m (e,G.f S e x m) +
      (rate S e x + dual S e x (G.source S e x m)) • G.tangentY e x m =
    S.D.P.A e x (G.tangentY e x m) + G.source S e x m := by
  have hf := (hasDerivAt_const m e).prodMk (h.f_deriv hm hn)
  have ha := (h.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := (ha.hasFDerivAt.comp_hasDerivAt m (f := fun u => (x,u))
    ((hasDerivAt_const m x).prodMk (hasDerivAt_id' m))).clm_apply hf
  have hb := ((S.D.P.A e x).hasFDerivAt.comp_hasDerivAt m h.y_deriv).add (h.n_deriv hn)
  have he := hd.unique (hb.congr_of_eventuallyEq h.vector_near)
  let T := rate S e x + dual S e x (G.source S e x m)
  change fderiv ℝ (fderiv ℝ (slice G.Y e)) (x,m) (0,1) (e,G.f S e x m) +
    G.jac e x m (0,T) = _ at he
  rw [(h.smooth.isSymmSndFDerivAt (by simp)).eq,
    show ((0:ℝ),T) = T • ((0:ℝ),(1:ℝ)) by simp [Prod.smul_mk],map_smul,
    ← h.tangent_eq] at he
  exact he


theorem projected :
    dual S e x (G.source S e x m) =
      ((S.D.p:ℝ)+1)*m^S.D.p * G.coeff S e x m + G.h S e x m := by
  have hc : DifferentiableAt ℝ (G.coeff S e x) m :=
    (partial_eq (h.coeff.differentiableAt (by simp))).differentiableAt
  have hd := ((hasDerivAt_id' m).pow (S.D.p+1)).fun_mul hc.hasDerivAt
  have hm' : (fun u => dual S e x (S.D.N x (G.Y e x u) e)) =ᶠ[𝓝 m]
      fun u => u^(S.D.p+1)*G.coeff S e x u := by
    filter_upwards [lt_mem_nhds hm] with u hu
    rw [Graph.coeff,ite_eq_right (ne_of_gt hu),mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hu))]
  have he := ((dual S e x).hasFDerivAt.comp_hasDerivAt m (h.n_deriv hn)).unique
    (hd.congr_of_eventuallyEq hm')
  simpa only [Graph.h,Nat.cast_succ,Nat.add_sub_cancel,mul_one,Pi.pow_apply] using he

end Site
end Graph
end ReturnLaws

