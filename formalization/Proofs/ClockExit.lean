module

public import Statement
public import Proofs.ClockTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## State and time at any allowed first hit, for odd and even contact -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}

def Exits (P : Timer s) (S : Shot s) (G : Graph s) (T : ℝ) : Prop :=
  ∀ ω₀, Allowance ω₀ → ∃ C > 0, Small fun e =>
    ∀ d, Wide ω₀ e d → ∀ t ≤ T, S.Hit e d t → -T < t ∧ P.Exit S G e d t C

structure Zone (P : Timer s) (S : Shot s) (G : Graph s) (r R Q : ℝ) : Prop where
  layout : G.Layout S r
  tube : P.Tube S.start S.right R Q
  small : S.δ ≤ R
  timed : S.Inner fun T => S.Timed T

namespace Zone
variable (h : P.Zone S G r R Q)
include h

theorem stage : S.Stage := h.layout.stage

theorem exits : S.Inner fun T => P.Exits S G T := by
  filter_upwards [h.timed,ScaleLimit.pos,h.stage.admissible.near h.layout.level] with T ht hT hl
  refine ⟨ht.1,?_⟩
  intro ω₀ hω
  obtain ⟨C,ξ,K,L,B,A,hu⟩ := ht.2 _ hω
  obtain ⟨H,_,M,hM,σ,hσ,hh⟩ := h.layout.localGraph.traces h.stage hω
  have hs : T < S.T₁ := by linarith only [ht.1,hT]
  have hi : Icc (-T) T ⊆ Icc (-S.T₁) S.T₁ := Icc_subset_Icc (neg_le_neg hs.le) hs.le
  have hn := neg_le_self hT.le
  have ha := hi (left_mem_Icc.mpr hn)
  have hb := hi (right_mem_Icc.mpr hn)
  have hx : S.left < S.D.X (-T) :=
    h.stage.mono (left_mem_Icc.mpr h.stage.endpoints) ha (neg_lt_neg hs)
  obtain ⟨N,hN,hv⟩ := h.layout.localGraph.alignment hM hσ hx
  refine ⟨max N (Q*S.clockCost K B A),lt_max_of_lt_left hN,?_⟩
  filter_upwards [hu,hh,hv,ScaleLimit.id_zero.eventually (gt_mem_nhds h.tube.radius)]
    with e he hh' hv' hr d hd t hle hit
  have hw := he d hd
  have h₀ := hw.sample.signs.1.before h.stage ha hit
  have h₁ := Ioc_subset_Icc_self hit.1
  have h₂ := h.stage.mono.monotoneOn ha h₁ h₀.le
  have h₃ := h.stage.mono.monotoneOn h₁ hb hle
  have hi' := hv' d H t (hh' d hd) hit h₂ (hl _ ⟨h₂,h₃⟩)
  have hread : P.Reading S R Q e d t :=
    ⟨h.stage,h.tube,h.small,⟨hw.eps,hr.le⟩,hit⟩
  exact ⟨h₀,hread.exit hi'.2.1 (hw.duration hit) (hw.duration_pos t)⟩

end Zone

theorem zones (hp : P.Regular D fromU) (hg : G.Germ ⟨D,fromU,0,0⟩) (hc : 0 < D.c) :
    ∃ R > 0, ∃ Q ≥ 1, Small fun r => Outer D fromU fun S => P.Zone S G r R Q := by
  have ha : D.Admissible fromU := hg.admissible
  obtain ⟨R,hR,Q,hQ,ht⟩ := hp.tubes ha
  refine ⟨R,hR,Q,hQ,?_⟩
  filter_upwards [hg.layouts hc] with r hr
  filter_upwards [ht,hr,Shot.setups ha hc] with T ht' hr' hs
  refine ⟨ht'.1,ht'.2.1,?_⟩
  filter_upwards [ht'.2.2,hr'.2.2,hs.2.2] with δ hδ hl hw
  obtain ⟨_,_,_,_,_,hm⟩ := hw
  obtain ⟨_,_,hy⟩ := hl.route
  exact ⟨hl,hδ.2,hδ.1,hm.timed hy⟩

end Timer
end ReturnLaws
