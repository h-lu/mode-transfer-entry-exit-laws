module

public import Statement
public import Proofs.SignedGrowth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact scaled rate difference in a pure chain -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem pure_load (hp : G.Pure m a b) (hr : 0 < r) (hx : x ∈ Icc a b) :
    G.loading k m (chainOrder k m) r x = G.loading k m (chainOrder k m) 0 G.c := by
  have hs : G.entryScale (r^m) G.hi G.lo * r^k = 1 := by
    have hi : G.count G.hi G.lo = k := by
      rw [count,hc.levels,hc.levels,hc.lo]; have := hc.hi; omega
    have he : G.excess G.hi G.lo = 0 := by simp [excess,hc.levels,hc.lo]
    rw [entryScale,hi,he,hp.1,pow_one,pow_zero,one_div,inv_mul_cancel₀ (pow_pos hr k).ne']
  funext i j
  rw [← hc.powers.scale_diff hr hx,(hp.2 x hx).2, mul_smul,← hc.load_matrix,
    mat_smul,Matrix.smul_apply,smul_eq_mul,mat_op,Matrix.of_apply,← mul_assoc]
  by_cases h : (i,j) = (G.hi,G.lo)
  · simp only [Prod.mk.injEq] at h
    rw [h.1,h.2,hs,one_mul]
  rw [hc.load_other h,mul_zero]

theorem pure_model (hp : G.Pure m a b) (hr : 0 < r) (hx : G.c+r^m*t ∈ Icc a b) :
    G.innerModel k m (chainOrder k m) r t = G.circle m t := by
  rw [innerModel,(hp.2 _ hx).1,moving,hc.super hx,hc.pure_load hp hr hx,hc.load_matrix,
    circle,add_assoc]

theorem pure_gain (hp : G.Pure m a b) (hr : 0 < r) (hx : G.c+r^m*t ∈ Icc a b) :
    G.gainRate k m (chainOrder k m) r t = G.gainRate k m (chainOrder k m) 0 t := by
  rw [hc.powers.origin,hc.pencil,gainRate,hc.pure_model hp hr hx,(hp.2 _ hx).1,hc.short.envelope_eq]

theorem pure_integral (hp : G.Pure m a b) (he : 0 < e) :
    let S := chainScale k m e
    (∫ x in a..b, G.rate (chainOrder k m) S x - G.lam 0 x) =
      S.α^2 * ∫ t in S.t G.c a..S.t G.c b, G.gainRate k m (chainOrder k m) 0 t := by
  have hr := rootParam_pos k he
  rw [← powered_eq G.dim_pos m he]
  let S := powered k m (rootParam k e)
  have hα : 0 < S.α := pow_pos hr _
  dsimp only
  rw [← scaled_integral G hα]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (hc.short.center.1.trans hc.short.center.2).le]
  intro x hx
  have ht : G.c + rootParam k e ^ m * S.t G.c x ∈ Icc a b := by
    change G.c + S.α * _ ∈ _
    rwa [Scale.t,mul_div_cancel₀ _ hα.ne',add_sub_cancel]
  exact (hc.powers.diff hr hx).trans (congrArg (S.α * ·) (hc.pure_gain hp hr ht))

end Chain

end Graded
end ReturnLaws
