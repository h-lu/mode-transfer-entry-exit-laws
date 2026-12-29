module

public import Statement
public import Proofs.ClockChart

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Cancellation of the clock's linear term on the oriented axis -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

structure Origin (P : Timer s) (S : Shot s) (G : Graph s) : Prop where
  regular : P.Regular S.D S.fromU
  germ : G.Germ S
  quotient : ContDiffAt ℝ 4 (P.Q S G) S.D.P.b
  observable : Expanded (P.observable G) 2 (S.D.P.b,0)
  expansion : Expanded (P.g S G) 2 (S.D.P.b,0)

theorem origins (hp : P.Regular D fromU) (hd : D.Admissible fromU) :
    ∃ G, P.Origin ⟨D,fromU,0,0⟩ G := by
  obtain ⟨G,hg,hq,ho,he⟩ := exists_chart hp hd
  exact ⟨G,hp,hg,hq,ho,he⟩

namespace Origin
variable (h : P.Origin S G)
include h

theorem recast (T δ : ℝ) : P.Origin ⟨S.D,S.fromU,T,δ⟩ G :=
  ⟨h.regular,h.germ.recast T δ,h.quotient,h.observable,h.expansion⟩

theorem axis :
    ∀ᶠ x in 𝓝 S.D.P.b, HasDerivAt (P.observable G 0 x) (P.slope S x) 0 := by
  have ht : ContinuousAt (fun y : ℝ => (y,(0:ℝ))) S.D.P.b := continuousAt_id.prodMk continuousAt_const
  have hz : ContinuousAt (fun y : ℝ => (y,(0:Vec s),(0:ℝ))) S.D.P.b :=
    continuousAt_id.prodMk continuousAt_const
  have hr := (h.regular.center h.germ.admissible).of_le (m := 1) (by simp)
  filter_upwards [ht.eventually (h.germ.graph.eventually (by simp)),
    hz.eventually (hr.eventually (by simp)),h.germ.axis,h.germ.tangent] with x hy hk ha hb
  have hd : HasDerivAt (G.Y 0 x) (S.D.r₀ x) 0 := by
    rw [← hb]
    exact (vertical_deriv (hy.differentiableAt (by simp))).differentiableAt.hasDerivAt
  have hc : DifferentiableAt ℝ (fun v => P.k x v 0) (G.Y 0 x 0) := by
    rw [ha]
    exact ((hk.comp (f := fun v => (x,v,0)) (0:Vec s) (by fun_prop))).differentiableAt one_ne_zero
  have hh := hc.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [ha] at hh
  exact hh.sub_const _

theorem g_axis : ∀ᶠ x in 𝓝 S.D.P.b, HasDerivAt (P.g S G 0 x) 0 0 := by
  have ht : ContinuousAt (fun y : ℝ => (y,(0:ℝ))) S.D.P.b := continuousAt_id.prodMk continuousAt_const
  have hn : slice (G.coeff S) 0 (S.D.P.b,0) ≠ 0 := h.germ.leading.trans_ne h.germ.admissible.leading
  filter_upwards [h.axis,ht.eventually (h.germ.coefficient.eventually (by simp)),
    ht.eventually (h.germ.coefficient.continuousAt.eventually_ne hn)] with x ha hc hz
  have hv := (vertical_deriv (hc.differentiableAt (by simp))).differentiableAt.hasDerivAt
  have hj := ((hasDerivAt_id' (0:ℝ)).const_mul (P.Q S G x)).fun_mul hv
  refine (ha.sub hj).congr_deriv ?_
  simp only [mul_zero,zero_mul,add_zero,mul_one,Q]
  change G.coeff S 0 x 0 ≠ 0 at hz
  rw [div_mul_cancel₀ _ hz,sub_self]

theorem zero :
    ∀ᶠ x in 𝓝 S.D.P.b, P.g S G 0 x 0 = 0 ∧ first (P.g S G) x 0 = 0 := by
  obtain ⟨C,_,J,_,hh⟩ := h.germ.packet
  have ht : ContinuousAt (fun y : ℝ => (y,(0:ℝ))) S.D.P.b := continuousAt_id.prodMk continuousAt_const
  filter_upwards [ht.eventually (across (slab_iff.mp hh).1),h.germ.axis] with x hv ha
  have hz : P.g S G 0 x 0 = 0 := by simp [g,ha]
  refine ⟨hz,zero_first ?_ hz⟩
  filter_upwards [hv] with e he
  have he' : G.Y e x 0 = 0 := he.site.invariant.self_of_nhds.1
  simp [g,he']


theorem vanish_g (hp : S.D.p = 1) :
    ∃ K > 0, Small fun r => ∀ᶠ x in 𝓝 S.D.P.b, Vanishing S (P.g S G) r K x := by
  apply vanishing_of_bounds h.expansion h.zero
  obtain ⟨_,_,hh⟩ := h.expansion
  have hd := v_smooth (j := 1) (V := P.g S G) (slab_at hh).2.2.1
  obtain ⟨L,W,hw,hl⟩ := hd.exists_lipschitzOnWith
  have ht : ContinuousAt (fun z : Plane => (z.1,(0:ℝ))) (S.D.P.b,0) :=
    continuousAt_fst.prodMk continuousAt_const
  refine ⟨L+1,by positivity,?_⟩
  filter_upwards [eventually_mem_set.mpr hw,ht.eventually (eventually_mem_set.mpr hw),
    continuousAt_fst.eventually h.g_axis] with ⟨x,m⟩ hx hz ha hm
  have hi := hl.dist_le_mul _ hx _ hz
  have hv : |deriv (P.g S G 0 x) m| ≤ L*m := by
    simpa [Real.dist_eq,Prod.dist_eq,ha.deriv,abs_of_nonneg hm,max_eq_right hm] using hi
  rw [hp,pow_one]
  exact hv.trans (mul_le_mul_of_nonneg_right (lt_add_one _).le hm)

end Origin
end Timer
end ReturnLaws
