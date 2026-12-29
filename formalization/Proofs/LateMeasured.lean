module

public import Statement
public import Proofs.LateSequenceHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Convergence to the positive prefactor on the closed observation interval -/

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

def denLimit (G : Graph s) (S : Shot s) (t : ℝ) :=
  G.finalSlope S t * (S.D.p*S.D.c) * G.level S (S.D.X t)^(S.D.p+1) *
    Real.exp (G.L S (G.h S) t)

theorem Strip.den_pos (h : G.Strip S r T) (ht : t ∈ Icc 0 T) : 0 < G.denLimit S t :=
  mul_pos (mul_pos (mul_pos (h.final_slope_pos ht) (mul_pos h.stage.p_cast h.shape.pos))
    (pow_pos (h.levels _ (h.coord ht)).pos _)) (Real.exp_pos _)

theorem Strip.B_den (h : G.Strip S r T) (ht : t ∈ Icc 0 T) :
    G.B S t * G.denLimit S t =
      deriv S.D.X t * (G.f S 0 (S.D.X t) (G.level S (S.D.X t)) * G.finalSlope S t) *
        1 * S.D.P.reference (S.D.X t)^S.D.p := by
  have hp := h.stage.p_cast
  have hc := h.shape.pos
  have hm := (h.levels _ (h.coord ht)).pos
  rw [B,denLimit,Contact.reference,Real.exp_sub,Real.exp_nat_mul]
  field_simp

namespace HitSeq
variable (h : G.HitSeq S r T H ε τ t)
include h

theorem den : Tendsto (fun i => G.scaleDen S (ε i) (τ i)) atTop (𝓝 (G.denLimit S t)) :=
  ((h.slope.mul_const (S.D.p*S.D.c)).mul (h.level.pow _)).mul
    (h.tracked.correction_limit h.eps h.range h.time h.tendsto).rexp

theorem num (hr : S.Route R Q) :
    Tendsto (fun i => scaleNum S (ε i) (τ i)) atTop (𝓝 (G.B S t * G.denLimit S t)) := by
  rw [h.tracked.strip.B_den h.time]
  have hx := (h.tracked.strip.deriv_cont t h.time).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨h.tendsto,h.range⟩)
  exact ((hx.mul (h.velocity hr)).mul (h.tracked.static.mass_limit h.eps h.range)).mul
    ((h.tracked.strip.R_limit h.eps h.time h.tendsto).pow S.D.p)

theorem measured (hr : S.Route R Q) :
    Tendsto (fun i => G.scaledSlope S T (ε i) (τ i)) atTop (𝓝 (G.B S t)) := by
  have hd := h.tracked.strip.den_pos h.time
  have hh := (h.num hr).div h.den hd.ne'
  rw [mul_div_cancel_right₀ _ hd.ne'] at hh
  apply hh.congr'
  filter_upwards [h.eps.eventually h.tracked.product,h.range,h.den.eventually (lt_mem_nhds hd)]
    with i hi ht hv
  rw [Pi.div_apply,← hi _ ht,mul_div_cancel_right₀ _ hv.ne']

end HitSeq

theorem Tracked.measured (h : G.Tracked S r T H) (hr : S.Route R Q) : G.Measured S T := by
  intro η hη
  apply uniform_interval
  intro ε τ t ht he hi hu
  have ha := Eventually.of_forall (f := atTop) hi
  have hs : G.HitSeq S r T H ε τ t := ⟨h,he,ha,ht,hu⟩
  have hb := (h.static.pref.2.1 _ ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,ha⟩)
  have hl := (hs.measured hr).sub hb
  rw [sub_self] at hl
  filter_upwards [he.eventually (h.variation hη),
    hl.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < η))] with i hv hh
  exact ⟨hv _ (hi i),hh.le⟩

theorem Tracked.late (h : G.Tracked S r T H) (hr : S.Route R Q) : G.LateLaw S r T :=
  h.static.late (h.measured hr)

end Graph
end ReturnLaws
