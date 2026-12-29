module

public import Statement
public import Proofs.LateMeasured

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Choosing the graph radius before the shooting and observation sections -/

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
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem Positive.recast (h : G.Positive S r x) (T δ : ℝ) :
    G.Positive ⟨S.D,S.fromU,T,δ⟩ r x :=
  ⟨h.radius,h.order,h.pos,h.smooth,h.coeff,h.strength⟩

theorem Column.recast (h : G.Column S r x) (T δ : ℝ) :
    G.Column ⟨S.D,S.fromU,T,δ⟩ r x :=
  ⟨h.toPositive.recast T δ,h.mem,h.nonneg,h.vanishes,h.eigen⟩

theorem Vanishing.recast (h : Vanishing S V r K x) (T δ : ℝ) :
    Vanishing ⟨S.D,S.fromU,T,δ⟩ V r K x :=
  ⟨h.pos,h.zero,h.first_zero,h.smooth,h.lead,h.bound⟩

structure Setup (G : Graph s) (S : Shot s) (r : ℝ) : Prop where
  stage : S.Stage
  germ : G.Germ S
  localGraph : G.Local S r
  route : ∃ R Q, S.Route R Q
  mass : S.Inner fun T => ∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀
  positive : ∀ᶠ x in 𝓝 S.D.P.b, G.Positive S r x
  level : ∀ᶠ x in 𝓝 S.D.P.b, G.Level S r x
  vanish : ∃ K, ∀ x ∈ Icc S.left S.right, Vanishing S (G.h S) r K x
  lam : ∀ x ∈ Icc S.left S.right, ContDiffAt ℝ 2 S.D.P.lam x

theorem Setup.shape (h : G.Setup S r) (hn : Even S.D.n) : G.Shape S r :=
  ⟨h.stage,hn,h.germ,h.positive,h.level⟩

theorem Germ.setups (h : G.Germ S) (hc : 0 < S.D.c) :
    Small fun r => Outer S.D S.fromU fun P => G.Setup P r := by
  obtain ⟨K,_,hk⟩ := h.vanish_h
  have ha := h.admissible
  have hl := (ha.lam_smooth.of_le (m := 2) (by simp)).eventually (by simp)
  filter_upwards [h.preparation,h.positive hc,h.increasing,hk] with r hp hr hi hv
  filter_upwards [hp,routes ha,Shot.setups ha hc,ha.near hv,ha.near hl] with T hT hh hm hV hL
  refine ⟨hT.1,hT.2.1,?_⟩
  filter_upwards [hT.2.2,hh.2.2,hm.2.2] with δ hs hy hw
  obtain ⟨hd,b,k,l,u,ρ,B,J,hz⟩ := hs
  obtain ⟨_,_,_,_,_,hm'⟩ := hw
  refine ⟨hz.stage,h.recast T δ,hz.local_graph,hy,hm'.law,
    hr.mono (fun _ hx => hx.recast T δ),?_,⟨K,fun _ hx => (hV _ hx).recast T δ⟩,hL⟩
  filter_upwards [hi] with x hx
  exact level_of_increasing hx.1 hx.2 hz.stage.pos hd

structure Layout (G : Graph s) (S : Shot s) (r : ℝ) : Prop extends G.Setup S r where
  columns : Even S.D.n → ∀ x ∈ Icc S.left S.right, ∀ᶠ y in 𝓝 x, G.Column S r y
  continuous : Even S.D.n → ∀ x ∈ Icc S.left S.right, ContinuousAt (G.branch S) x

theorem Germ.layouts (h : G.Germ S) (hc : 0 < S.D.c) :
    Small fun r => Outer S.D S.fromU fun P => G.Layout P r := by
  filter_upwards [h.setups hc] with r hr
  by_cases hn : Even S.D.n
  · obtain ⟨W,hw⟩ := hr.exists
    obtain ⟨d,hd⟩ := hw.2.2.exists
    have hs := hd.shape hn
    have ha := h.admissible
    filter_upwards [hr,ha.near hs.columns.eventually_nhds,ha.near hs.continuous] with T ht hy hz
    refine ⟨ht.1,ht.2.1,?_⟩
    filter_upwards [ht.2.2] with δ hδ
    exact ⟨hδ,fun _ _ hx => (hy _ hx).mono (fun _ hu => hu.recast T δ),fun _ => hz⟩
  filter_upwards [hr] with T ht
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with δ hδ
  exact ⟨hδ,fun h' => (hn h').elim,fun h' => (hn h').elim⟩


theorem Layout.channels (h : G.Layout S r) (hn : Even S.D.n) (hH : 0 < H) :
    Small fun T => G.Channel S r T H := by
  have hs := h.shape hn
  filter_upwards [hs.strips,h.stage.right_near (hs.steep hH)] with T ht hh
  have hi := Icc_subset_Icc_right (h.stage.span (ht.time (right_mem_Icc.mpr ht.pos.le))).2
    (b := S.left)
  exact ⟨ht,hH,hh,fun _ hx => h.columns hn _ (hi hx),
    fun _ hx => h.continuous hn _ (hi hx),fun _ hx => h.lam _ (hi hx)⟩

theorem Channel.response (h : G.Channel S r T H) (hg : G.Local S r)
    (hv : ∀ x ∈ Icc S.left (S.D.X T), Vanishing S V r K x)
    (he : ∃ ρ > 0, ∃ C > 0, Expansion V 2 S.left (S.D.X T) r ρ C) :
    G.Response S V r T H K := by
  obtain ⟨ρ,_,B,_,hh⟩ := hg.2.1
  refine ⟨h,hv,?_,he⟩
  intro x hx m hm
  have hx' := Icc_subset_Icc_right h.upper hx
  have hm' := Icc_subset_Icc_left (neg_nonpos.mpr hg.1.le) hm
  exact (hh.2.2.1 (x,m) ⟨hx',hm'⟩).2.1.continuousAt

theorem Layout.response (h : G.Layout S r) (hc : G.Channel S r T H) :
    ∃ K, G.Response S (G.h S) r T H K := by
  obtain ⟨K,hk⟩ := h.vanish
  obtain ⟨ρ,hρ,C,hC,hv⟩ := h.localGraph.2.1
  refine ⟨K,hc.response h.localGraph (fun _ hx => hk _ (Icc_subset_Icc_right hc.upper hx))
    ⟨ρ,hρ,C,hC,?_⟩⟩
  exact fun z hz => hv.2.2.2.1 z ⟨Icc_subset_Icc_right hc.upper hz.1,hz.2⟩

theorem Layout.tracked (h : G.Layout S r) (hn : Even S.D.n) :
    ∃ H > 0, Small fun T => G.Tracked S r T H := by
  obtain ⟨H,hH,C,hC,ξ,hξ,ht⟩ := h.localGraph.traces h.stage allowed
  obtain ⟨A,_,ha⟩ := (h.shape hn).actions
  refine ⟨H,hH,?_⟩
  filter_upwards [h.channels hn hH,h.mass,(h.shape hn).branch,ha] with T hc hm hb ha'
  obtain ⟨K,hr⟩ := h.response hc
  exact Graph.tracked h.localGraph ⟨h.stage,hn,hc.strip.pos,hm.2,hb,
    hr.rates.prefactor,_,ha'⟩ hr hC hξ ht

theorem Layout.late (h : G.Layout S r) (hn : Even S.D.n) :
    S.Inner fun T => G.Levels S r T ∧ G.LateLaw S r T := by
  obtain ⟨R,Q,hr⟩ := h.route
  obtain ⟨_,_,ht⟩ := h.tracked hn
  filter_upwards [ht,h.mass,levels h.stage.admissible h.stage.pos h.level] with T hh hm hl
  exact ⟨hm.1,hl,hh.late hr⟩

end Graph
end ReturnLaws
