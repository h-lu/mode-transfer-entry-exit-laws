module

public import Statement
public import Proofs.GradeRates

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Logarithmic cost of the growing physical tails -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem eta_log (G : Graded n g q) (hr : ScaleRange k ζ L) :
    Tendsto (fun S => S.η * logScale S.e) (G.scales k ζ L) (𝓝 0) := by
  have h := ((tendsto_log_mul_rpow_nhdsGT_zero hr.gap).neg.const_mul (L^2)).comp
    (G.scale_e k ζ L)
  rw [neg_zero,mul_zero] at h
  have hu := (G.scale_e k ζ L).eventually (logScale_tendsto.eventually (eventually_ge_atTop 0))
  apply squeeze_zero' _ _ h
  · filter_upwards [G.scale_ok k ζ L,hu] with S hS he
    exact mul_nonneg hS.eta_pos.le he
  filter_upwards [G.scale_ok k ζ L,hu] with S hS he
  simpa only [Function.comp_apply,logScale_eq,neg_mul,mul_neg,mul_comm,mul_left_comm,mul_assoc]
    using mul_le_mul_of_nonneg_right hS.eta_le he

theorem ScaleOK.log_extent (hS : G.ScaleOK k ζ L S) (hr : ScaleRange k ζ L) (he : S.e ≤ 1)
    (hD : 1 ≤ D) (ht : 0 < t) (hu : S.α*t ≤ D) :
    Real.log t ≤ Real.log (D*L) + logScale S.e := by
  have hL := hr.mult
  have hd : 0 < D := zero_lt_one.trans_le hD
  rw [logScale_eq,← sub_eq_add_neg,← Real.log_div (by positivity) hS.eps.ne']
  apply Real.log_le_log ht
  rw [le_div_iff₀ hS.eps]
  calc
    _ ≤ t*(L*S.α) := mul_le_mul_of_nonneg_left (hS.eps_small hr he) ht.le
    _ = S.α*t*L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu hL.le

theorem Short.log_cost (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hD : 1 ≤ D) (hD' : b-a ≤ D) (hB : 0 ≤ C) (htol : 0 < tol) :
    ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      0 < -S.t G.c x → 0 < S.t G.c y →
      C*S.η * (Real.log (-S.t G.c x) + Real.log (S.t G.c y)) < tol := by
  have hu := (tendsto_nhds_of_tendsto_nhdsWithin (Short.eta G hr)).mul_const (Real.log (D*L))
  have hh := ((hu.add (G.eta_log hr)).const_mul (2*C))
  simp only [zero_mul,zero_add,mul_zero] at hh
  filter_upwards [G.scale_ok k ζ L,(G.scale_e₀ k ζ L).eventually (gt_mem_nhds zero_lt_one),
    hh.eventually (gt_mem_nhds htol)] with S hS he h x hx y hy hx' hy'
  have h₁ : S.α * -S.t G.c x ≤ D := by
    rw [Scale.t,mul_neg,mul_div_cancel₀ _ hS.pos.ne']
    linarith only [hD',hx.1,hs.center.2]
  have h₂ : S.α * S.t G.c y ≤ D := by
    rw [Scale.t,mul_div_cancel₀ _ hS.pos.ne']
    linarith only [hD',hy.2,hs.center.1]
  apply lt_of_le_of_lt _ h
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (hS.log_extent hr he.le hD hx' h₁) (hS.log_extent hr he.le hD hy' h₂))
    (mul_nonneg hB hS.eta_pos.le))
  exact le_of_eq (by ring)

end Graded
end ReturnLaws
