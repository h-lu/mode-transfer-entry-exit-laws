module

public import Statement
public import Proofs.GraphJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exact tracking equations on the pre-hit interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov

def onGraph (G : Graph s) (S : Shot s) (e d x : ℝ) := G.Y e x (S.m e d x)
def onTangent (G : Graph s) (S : Shot s) (e d x : ℝ) := G.tangentY e x (S.m e d x)
def onBend (G : Graph s) (S : Shot s) (e d x : ℝ) := G.bend e x (S.m e d x)

def offset (G : Graph s) (S : Shot s) (e d x : ℝ) := S.y e d x - G.onGraph S e d x
def offset₁ (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  S.variation e d x - S.j e d x • G.onTangent S e d x

def err (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  S.source e d x - S.D.nonlin x e (G.onGraph S e d x)
def err₁ (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  S.tangentSource e d x - S.j e d x • G.source S e x (S.m e d x)

def drive (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  G.err S e d x - S.D.P.dual e x (G.err S e d x) • G.onTangent S e d x
def drive₁ (G : Graph s) (S : Shot s) (e d x : ℝ) :=
  G.err₁ S e d x - S.D.P.dual e x (G.err₁ S e d x) • G.onTangent S e d x -
    (S.j e d x * S.D.P.dual e x (G.err S e d x)) • G.onBend S e d x

structure Meeting (G : Graph s) (S : Shot s) (e d x r K L H J : ℝ) : Prop where
  station : S.Station e d x r K L
  thin : Narrow S.D.p S.δ r K L H
  loose : S.Loose e d x
  m : 0 < S.m e d x
  j : 0 < S.j e d x
  site : G.Site S e x (S.m e d x) J

namespace Meeting

variable (h : G.Meeting S e d x r K L H J)
include h

theorem pos : 0 < e := h.station.box.line.pos
theorem size : ‖G.onGraph S e d x‖ ≤ 2 * S.m e d x := by
  simpa only [abs_of_pos h.m] using! h.site.bounded.size
theorem safe : 2 * S.m e d x ≤ r :=
  (mul_le_mul_of_nonneg_left h.station.ceiling (by norm_num : (0:ℝ) ≤ 2)).trans h.thin.ball
theorem small : S.m e d x ≤ 1 := h.station.ceiling.trans h.thin.small
theorem in_ball : DifferentiableAt ℝ (S.D.nonlin x e) (G.onGraph S e d x) :=
  h.station.box.data.diff (h.size.trans h.safe)
theorem tangent : S.D.P.dual e x (G.onTangent S e d x) = 1 := by
  simpa only [dual,ite_eq_right h.pos.ne'] using! h.site.tangent_pair
theorem pair : S.D.P.dual e x (G.onGraph S e d x) = S.m e d x := by
  simpa only [dual,ite_eq_right h.pos.ne'] using! h.site.invariant.self_of_nhds.2.1

theorem complementary : S.D.P.damper e x (G.offset S e d x) =
    S.D.P.A e x (G.offset S e d x) := by
  have he : S.D.P.dual e x (G.offset S e d x) = 0 := by
    rw [offset,map_sub,h.pair,Shot.m,sub_self]
  simp [Contact.damper,outer,he]

theorem complementary₁ : S.D.P.damper e x (G.offset₁ S e d x) =
    S.D.P.A e x (G.offset₁ S e d x) := by
  have he : S.D.P.dual e x (G.offset₁ S e d x) = 0 := by
    rw [offset₁,map_sub,map_smul,h.tangent,smul_eq_mul,mul_one,Shot.j,sub_self]
  simp [Contact.damper,outer,he]

theorem m_eq : e * deriv (S.m e d) x - G.f S e x (S.m e d x) =
    S.D.P.dual e x (G.err S e d x) := by
  rw [h.station.axes.m_eq,Site.f_eq h.m,rate,dual,ite_eq_right h.pos.ne',
    ite_eq_right h.pos.ne',err,map_sub,add_sub_add_left_eq_sub]
  rfl


theorem composed {U : Plane → Vec s} {B : Plane →L[ℝ] Vec s}
    (hu : HasFDerivAt U B (x,S.m e d x)) :
    HasDerivAt (fun t => U (t,S.m e d t)) ((1/e) •
      (B (e,G.f S e x (S.m e d x)) + S.D.P.dual e x (G.err S e d x) • B (0,1))) x := by
  have hm := h.station.axes.m_deriv.differentiableAt.hasDerivAt
  apply (hu.comp_hasDerivAt x (f := fun t => (t,S.m e d t))
    ((hasDerivAt_id' x).prodMk hm)).congr_deriv
  rw [← map_smul,← map_add,← map_smul,← h.m_eq]
  congr 1
  ext <;> simp [h.pos.ne']

theorem derivative : HasDerivAt (G.offset S e d)
    ((1/e) • (S.D.P.damper e x (G.offset S e d x) + G.drive S e d x)) x := by
  have hd := h.composed (h.site.smooth.differentiableAt (by simp)).hasFDerivAt
  change HasDerivAt (G.onGraph S e d) ((1/e) •
    (G.jac e x (S.m e d x) (e,G.f S e x (S.m e d x)) +
      S.D.P.dual e x (G.err S e d x) • G.jac e x (S.m e d x) (0,1))) x at hd
  rw [h.site.vector,← h.site.tangent_eq] at hd
  apply (h.station.axes.col.sub hd).congr_deriv
  rw [h.complementary,offset,drive,err,map_sub,← smul_sub]
  simp only [Feedback.field,onGraph,onTangent,Feedback.nonlin,map_sub]
  congr 1
  abel

theorem tangent_deriv : HasDerivAt (G.onTangent S e d) ((1/e) •
    (S.D.P.A e x (G.onTangent S e d x) + G.source S e x (S.m e d x) -
      (S.D.P.linearRate e x + S.D.P.dual e x (G.source S e x (S.m e d x))) •
        G.onTangent S e d x +
      S.D.P.dual e x (G.err S e d x) • G.onBend S e d x)) x := by
  have hd := h.composed (jac_tangent h.site.smooth)
  have ht := h.site.differentiated h.m h.in_ball
  rw [rate,dual,ite_eq_right h.pos.ne',ite_eq_right h.pos.ne'] at ht
  rw [eq_sub_of_add_eq ht,← h.site.bend_eq] at hd
  exact hd

theorem derivative₁ : HasDerivAt (G.offset₁ S e d)
    ((1/e) • (S.D.P.damper e x (G.offset₁ S e d x) + G.drive₁ S e d x)) x := by
  apply (h.station.axes.vari.sub (h.station.axes.j_deriv.fun_smul h.tangent_deriv)).congr_deriv
  rw [h.complementary₁,offset₁,drive₁,err₁,map_sub,map_smul,map_sub,map_smul,smul_eq_mul]
  module

end Meeting
end Graph
end ReturnLaws

