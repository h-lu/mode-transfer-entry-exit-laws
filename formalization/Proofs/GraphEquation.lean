module

public import Statement
public import Proofs.Slab
public import Proofs.GraphDrift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Invariance in the actual moving row, up to and including ε = 0 -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

def panel (S : Shot s) (e x : ℝ) : Panel s := ((x,e),dual S e x)

def cover (S : Shot s) (Y : Point s → Vec s) : Graph s where
  Y := fun e x m => Y (panel S e x,m)

theorem panel_limit (h : S.D.Admissible S.fromU) :
    Tendsto (fun z => panel S z.1 z.2) (slab S.D.P.b) (𝓝 S.D.base) := by
  refine ((slab_snd _).prodMk_nhds (slab_eps _)).prodMk_nhds (slab_tendsto ?_ ?_)
  · apply h.dual_limit.congr'
    filter_upwards [tube_pos _] with z hz
    exact (ite_eq_right hz.ne').symm
  · simpa only [dual,ite_true] using! h.row_smooth.continuousAt.tendsto

theorem cover_limit (h : S.D.Admissible S.fromU) :
    Tendsto (fun z => (panel S z.1 z.2.1,z.2.2)) (slab (S.D.P.b,(0:ℝ))) (𝓝 (S.D.base,0)) :=
  ((panel_limit h).comp (slab_fst _ _)).prodMk_nhds
    (continuousAt_snd.tendsto.comp (slab_snd _))

theorem dual_data (h : S.D.Admissible S.fromU) :
    ∀ᶠ z in slab S.D.P.b, DifferentiableAt ℝ (dual S z.1) z.2 ∧
      z.1 • deriv (dual S z.1) z.2 =
        rate S z.1 z.2 • dual S z.1 z.2 - (dual S z.1 z.2).comp (S.D.P.A z.1 z.2) := by
  apply slab_iff.mpr
  constructor
  · filter_upwards [h.line] with z hz
    rw [show dual S z.1 = S.D.P.dual z.1 by ext x; simp [dual,hz.pos.ne'],
      rate,ite_eq_right hz.pos.ne']
    exact ⟨hz.test.differentiableAt,hz.test_eq⟩
  filter_upwards [eventually_mem_set.mpr (Icc_mem_nhds h.regular.span.1 h.regular.span.2),
    (h.row_smooth.of_le (m := 1) (by simp)).eventually (by simp)] with x hx hr
  rw [show dual S 0 = S.D.l₀ by ext x; simp [dual],rate,ite_eq_left rfl,zero_smul,
    (h.unitLine hx).1.2.1,sub_self]
  exact ⟨hr.differentiableAt one_ne_zero,rfl⟩

theorem nonlinear_eq (h : G.Y e x 0 = 0) (hz : S.D.N x 0 e = 0) (m : ℝ) :
    m^(S.D.p+1) * G.coeff S e x m = dual S e x (S.D.N x (G.Y e x m) e) := by
  by_cases hm : m = 0
  · simp [hm,h,hz]
  rw [coeff,ite_eq_right hm,mul_div_cancel₀ _ (pow_ne_zero _ hm)]

theorem rate_eq (h : G.Y e x 0 = 0) (hz : S.D.N x 0 e = 0)
    (hp : dual S e x (G.Y e x m) = m)
    (hd : e • deriv (dual S e) x =
      rate S e x • dual S e x - (dual S e x).comp (S.D.P.A e x)) :
    dual S e x (S.D.field x (G.Y e x m) e) + (e • deriv (dual S e) x) (G.Y e x m) =
      G.f S e x m := by
  rw [Feedback.field,map_add,hd,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    hp,smul_eq_mul,← nonlinear_eq h hz,f,pow_succ]
  ring


theorem cover_x (ht : DifferentiableAt ℝ (dual S e) x)
    (hc : DifferentiableAt ℝ Y (panel S e x,m)) :
    HasDerivAt (fun t => (cover S Y).Y e t m)
      (fderiv ℝ Y (panel S e x,m) ((((1:ℝ),0),deriv (dual S e) x),0)) x :=
  hc.hasFDerivAt.comp_hasDerivAt x (f := fun y => (panel S e y,m))
    ((((hasDerivAt_id' x).prodMk (hasDerivAt_const x e)).prodMk ht.hasDerivAt).prodMk
      (hasDerivAt_const x m))

theorem cover_m (hc : DifferentiableAt ℝ Y (panel S e x,m)) :
    HasDerivAt ((cover S Y).Y e x)
      (fderiv ℝ Y (panel S e x,m) (0,1)) m :=
  hc.hasFDerivAt.comp_hasDerivAt m (f := fun y => (panel S e x,y))
    ((hasDerivAt_const m _).prodMk (hasDerivAt_id' m))

theorem cover_invariant (h : S.D.Admissible S.fromU) (hc : S.D.Chart j Y) (hj : 1 ≤ j) :
    ∀ᶠ z in slab (S.D.P.b,(0:ℝ)), (cover S Y).Invariant S z.1 z.2.1 z.2.2 := by
  have ht := (panel_limit h).comp (slab_fst S.D.P.b (0:ℝ))
  have hn : Tendsto (fun z : ℝ × ℝ × ℝ => (z.2.1,z.1)) (slab (S.D.P.b,0))
      (𝓝 (S.D.P.b,0)) :=
    (continuousAt_fst.tendsto.comp (slab_snd _)).prodMk_nhds (slab_eps _)
  filter_upwards [ht.eventually hc.axis,(cover_limit h).eventually hc.proj,
    (cover_limit h).eventually hc.field,slab_pos _,
    (slab_fst _ _).eventually (dual_data h),
    (cover_limit h).eventually (hc.smooth.eventually (by simp)),
    hn.eventually h.vanish_near] with ⟨e,x,m⟩ ha hp hf he hd hy hz
  dsimp only [Function.comp_def] at *
  refine ⟨ha,hp,?_⟩
  have hdy := hy.differentiableAt (by exact_mod_cast (by omega : j ≠ 0))
  rw [(cover_x hd.1 hdy).deriv,(cover_m hdy).deriv,← map_smul,← map_smul,← map_add]
  have hm := rate_eq (G := cover S Y) (S := S) ha (hz he).1 hp hd.2
  rw [← hm]
  have H := hf he (e • deriv (dual S e) x)
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_one,mul_zero,Prod.mk_add_mk,add_zero,zero_add]
  exact H

end Graph
end ReturnLaws

