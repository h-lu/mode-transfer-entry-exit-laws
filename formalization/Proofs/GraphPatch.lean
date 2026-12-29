module

public import Statement
public import Proofs.GraphFrozen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform bounds and a common graph rectangle -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}

def tangentY (G : Graph s) (e x m : ℝ) := deriv (G.Y e x) m
def bend (G : Graph s) (e x m : ℝ) := deriv (G.tangentY e x) m

structure Bounded (G : Graph s) (e x m J : ℝ) : Prop where
  size : ‖G.Y e x m‖ ≤ 2 * |m|
  slope : ‖G.tangentY e x m‖ ≤ 2
  bend : ‖G.bend e x m‖ ≤ J

structure Site (G : Graph s) (S : Shot s) (e x m J : ℝ) : Prop where
  bounded : G.Bounded e x m J
  smooth : ContDiffAt ℝ 2 (slice G.Y e) (x,m)
  coeff : ContDiffAt ℝ 3 (slice (G.coeff S) e) (x,m)
  invariant : ∀ᶠ u in 𝓝 m, G.Invariant S e x u

variable (h : S.D.Admissible S.fromU) (hy : S.D.Chart (order S.D) Y)
include h hy

theorem cover_bounds : ∃ J > 0, ∀ᶠ z in slab (S.D.P.b,(0:ℝ)),
    (cover S Y).Bounded z.1 z.2.1 z.2.2 J := by
  have hh : S.D.Chart (1+1) Y := hy.mono (by unfold order; omega)
  have hv := factor_smooth hh.smooth
  have hd := Surface.partial_smooth hh.smooth
  have hd' := Surface.partial_smooth (j := 0) hd
  have hn : ‖partial₂ Y (S.D.base,0)‖ < 2 := by
    rw [tangent h hy,(h.unitLine h.regular.center).2]; norm_num
  have hm : ‖factor Y (S.D.base,0)‖ < 2 := by rw [factor_zero]; exact hn
  let J := ‖partial₂ (partial₂ Y) (S.D.base,0)‖+1
  refine ⟨J,by unfold J; positivity,?_⟩
  have ht := cover_limit h
  filter_upwards [ht.eventually hh.normalized,ht.eventually
    (hh.smooth.eventually (by simp)).eventually_nhds,ht.eventually (hd.eventually (by simp)),
    ht.eventually (hv.continuousAt.norm.eventually (gt_mem_nhds hm)),
    ht.eventually (hd.continuousAt.norm.eventually (gt_mem_nhds hn)),
    ht.eventually (hd'.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _)))]
    with ⟨e,x,m⟩ hz hq hs h₁ h₂ h₃
  dsimp only at *
  have he : (cover S Y).tangentY e x =ᶠ[𝓝 m] (fun u => partial₂ Y (panel S e x,u)) := by
    filter_upwards [((continuousAt_const (y := panel S e x)).prodMk
      (continuousAt_id (x := m))).eventually hq] with u hu
    exact (cover_m (S := S) (e := e) (x := x) (m := u) (hu.differentiableAt (by simp))).deriv
  constructor
  · change ‖Y (panel S e x,m)‖ ≤ _
    rw [← hz,norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right h₁.le (abs_nonneg _)
  · rw [he.eq_of_nhds]
    exact h₂.le
  rw [Graph.bend,he.deriv_eq,(partial_eq (hs.differentiableAt (by simp))).deriv]
  exact h₃.le


structure Packet (G : Graph s) (S : Shot s) (w : ℝ × Plane) (C J : ℝ) : Prop where
  graph : Good G.Y 2 C w
  coeff : Good (G.coeff S) 3 C w
  field : Good (G.f S) 2 C w
  rate : Good (G.h S) 2 C w
  tangent : ‖G.Y 0 w.2.1 w.2.2 - w.2.2 • S.D.r₀ w.2.1‖ ≤ C * |w.2.2|^(S.D.p+1)
  site : G.Site S w.1 w.2.1 w.2.2 J

theorem packet : ∃ C > 0, ∃ J > 0, ∀ᶠ w in slab (S.D.P.b,(0:ℝ)),
    (cover S Y).Packet S w C J := by
  obtain ⟨J,hJ,hb⟩ := cover_bounds h hy
  obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hc⟩,⟨K,hK,hk⟩,⟨L,hL,hl⟩⟩ :=
    four h (hy.mono (by unfold order; omega))
  obtain ⟨M,hM,hm⟩ := (deviation_equation h hy).bound
  let C := A+B+K+L+M
  have hv := slab_local (P := fun e (z : Plane) => (cover S Y).Invariant S e z.1 z.2)
    (cover_invariant h hy (by unfold order; omega))
  refine ⟨C,by unfold C; positivity,J,hJ,?_⟩
  filter_upwards [hb,ha,hc,hk,hl,hv,hm.prod_inr (𝓝[≥] (0:ℝ))]
    with ⟨e,x,m⟩ hb ha hc hk hl hv hm
  have hh : A ≤ C ∧ B ≤ C ∧ K ≤ C ∧ L ≤ C ∧ M ≤ C := by unfold C; grind
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  exact ⟨ha.mono h₁ le_rfl,hc.mono h₂ le_rfl,hk.mono h₃ le_rfl,hl.mono h₄ le_rfl,
    hm.trans (mul_le_mul_of_nonneg_right h₅ (by positivity)),
    hb,ha.2.2.1,hc.2.2.1,
    ((continuousAt_const (y := x)).prodMk (continuousAt_id (x := m))).eventually hv⟩

structure Patch (G : Graph s) (S : Shot s) (r ρ C J : ℝ) : Prop where
  radius : 0 < r
  width : 0 < ρ
  pos : 0 < C
  bound : 0 < J
  leading : G.coeff S 0 S.D.P.b 0 = S.D.c
  packet : ∀ x ∈ Icc S.left (S.D.X S.T₁), ∀ m ∈ Icc (-r) r, ∀ e ∈ Icc 0 ρ,
    G.Packet S (e,x,m) C J

omit h hy in
theorem Patch.valid (hp : G.Patch S r ρ C J) : G.Valid S r ρ C := by
  have hz : (0:ℝ) ∈ Icc 0 ρ := ⟨le_rfl,hp.width.le⟩
  refine ⟨?_,?_,?_,?_,hp.leading,?_⟩
  · rintro ⟨x,m⟩ ⟨hx,hm⟩
    have hh := hp.packet x hx m hm
    exact ⟨(hh 0 hz).graph.1,(hh 0 hz).graph.2.1,fun e he => (hh e he).graph.2.2⟩
  · rintro ⟨x,m⟩ ⟨hx,hm⟩
    have hh := hp.packet x hx m hm
    exact ⟨(hh 0 hz).coeff.1,(hh 0 hz).coeff.2.1,fun e he => (hh e he).coeff.2.2⟩
  · rintro ⟨x,m⟩ ⟨hx,hm⟩
    have hh := hp.packet x hx m hm
    exact ⟨(hh 0 hz).field.1,(hh 0 hz).field.2.1,fun e he => (hh e he).field.2.2⟩
  · rintro ⟨x,m⟩ ⟨hx,hm⟩
    have hh := hp.packet x hx m hm
    exact ⟨(hh 0 hz).rate.1,(hh 0 hz).rate.2.1,fun e he => (hh e he).rate.2.2⟩
  intro x hx m hm
  exact ⟨(hp.packet x hx m hm 0 hz).tangent,
    fun e he => (hp.packet x hx m hm e he).site.invariant.self_of_nhds⟩


omit h hy in
theorem patches (hd : D.Admissible fromU) :
    ∃ G : Graph s, ∃ r ρ C J, ∃ u > 0, ∀ T δ : ℝ,
      Icc (D.X (-T)) (D.X T) ⊆ Icc (D.P.b-u) (D.P.b+u) →
      G.Patch ⟨D,fromU,T,δ⟩ r ρ C J := by
  let S : Shot s := ⟨D,fromU,0,0⟩
  obtain ⟨Y,hY⟩ := hd.chart (order D) (by unfold order; omega)
  obtain ⟨C,hC,J,hJ,hh⟩ := packet (S := S) hd hY
  obtain ⟨u,hu,r,hr,ρ,hρ,hp⟩ := slab_rectangle hh
  refine ⟨cover S Y,r,ρ,C,J,u,hu,?_⟩
  intro T δ ht
  refine ⟨hr,hρ,hC,hJ,leading (S := S) hd hY,?_⟩
  intro x hx m hm e he
  obtain ⟨ha,hb,hf,hg,ht',hs⟩ := hp x (ht hx) m hm e he
  exact ⟨ha,hb,hf,hg,ht',hs.bounded,hs.smooth,hs.coeff,hs.invariant⟩

end Graph
end ReturnLaws

