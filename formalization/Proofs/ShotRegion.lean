module

public import Statement
public import Proofs.ShotAxes
public import Proofs.SlowScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform constants on a fixed neighborhood of the contact -/

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ : ℝ}
open Lyapunov

def fixed (D : Feedback s) (_ : ℝ) := D.P.A 0 D.P.b - outer (D.r₀ D.P.b) (D.l₀ D.P.b)

structure Box (D : Feedback s) (e x r K L : ℝ) : Prop where
  line : D.P.Line e x
  data : VectorTaylor.Data (D.p+1) (D.nonlin x e) r K
  dual : ‖D.P.dual e x‖ ≤ K
  rate : |D.P.linearRate e x| ≤ budget L D.p / 2
  near : ‖D.P.damper e x - D.fixed x‖ ≤ tolerance L
  order : 1 ≤ D.p

structure Region (D : Feedback s) (fromU : Bool) (ρ r K L C : ℝ) : Prop where
  admissible : D.Admissible fromU
  width : 0 < ρ
  lower : D.P.u < D.P.b-ρ
  upper : D.P.b+ρ < D.P.v
  radius : 0 < r
  large : 1 ≤ K
  pos : 0 < C
  ctrl : Control D.fixed D.P.u D.P.v L
  smooth : D.smoothN (D.P.b-ρ) (D.P.b+ρ) r
  box : Small fun e => ∀ x ∈ Icc (D.P.b-ρ) (D.P.b+ρ), D.Box e x r K L
  strip : Small fun e => ∀ x ∈ Icc (D.P.b-ρ) (D.P.b+ρ), Shot.Strip D e x C

theorem Admissible.region (h : D.Admissible fromU) :
    ∃ ρ r K L C, D.Region fromU ρ r K L C := by
  obtain ⟨u,hu,hn⟩ := h.localN
  obtain ⟨r,M,hb⟩ := hn.bounds
  obtain ⟨C,hC,v,hv,hs⟩ := Shot.strips h
  obtain ⟨L,hL⟩ := control (B := D.fixed) (a := D.P.u) (b := D.P.v)
    (fun _ _ => h.stable) (fun _ _ => contDiffAt_const)
  let K := max M (‖D.l₀ D.P.b‖+1)
  have hK : M ≤ K := le_max_left _ _
  have hk' : ‖D.l₀ D.P.b‖ < K :=
    (lt_add_one _).trans_le (le_max_right _ _)
  have ht : ∀ᶠ z in tube D.P.b, D.Box z.1 z.2 r K L := by
    have hr : 0 < budget L D.p / 2 := half_pos (budget_pos hL.pos _)
    have ha : ∀ᶠ t in 𝓝 D.P.b, t ∈ Icc (D.P.b-u) (D.P.b+u) :=
      eventually_mem_set.mpr (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [h.line,h.dual_limit.norm.eventually (gt_mem_nhds hk'),
      h.rate.eventually (Metric.ball_mem_nhds _ hr),
      h.damper_limit.eventually (Metric.ball_mem_nhds _ (tolerance_pos hL.pos)),
      ha.prod_inr (𝓝[>] (0:ℝ)),
      (ScaleLimit.id_zero.eventually (gt_mem_nhds hb.pos)).prod_inl (𝓝 D.P.b)]
      with z hl hd h₁ h₂ hx he
    have hm := hb.data _ hx _ ⟨hl.pos.le,he.le⟩
    refine ⟨hl,⟨hm.pos,hm.large.trans hK,hm.smooth,hm.vanish,?_⟩,hd.le,?_,?_,h.order⟩
    · exact fun i hi y hy => (hm.bound i hi y hy).trans hK
    · simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using (Metric.mem_ball.mp h₁).le
    · exact le_of_lt (by simpa only [fixed,Metric.mem_ball,dist_eq_norm] using h₂)


  obtain ⟨w,hw,hw'⟩ := tube_interval (P := fun e x => D.Box e x r K L) ht
  have haux : Small fun ρ => 0 < ρ ∧ ρ < D.P.b-D.P.u ∧ ρ < D.P.v-D.P.b ∧
      ρ ≤ u ∧ ρ ≤ v ∧ ρ ≤ w := by
    filter_upwards [ScaleLimit.pos,
      ScaleLimit.id_zero.eventually (gt_mem_nhds (sub_pos.mpr h.regular.span.1)),
      ScaleLimit.id_zero.eventually (gt_mem_nhds (sub_pos.mpr h.regular.span.2)),
      ScaleLimit.id_zero.eventually (gt_mem_nhds hu),
      ScaleLimit.id_zero.eventually (gt_mem_nhds hv),
      ScaleLimit.id_zero.eventually (gt_mem_nhds hw)] with ρ hp h₁ h₂ h₃ h₄ h₅
    exact ⟨hp,h₁,h₂,h₃.le,h₄.le,h₅.le⟩
  obtain ⟨ρ,hp,h₁,h₂,h₃,h₄,h₅⟩ := haux.exists
  have hs' {a : ℝ} (ha : ρ ≤ a) : Icc (D.P.b-ρ) (D.P.b+ρ) ⊆ Icc (D.P.b-a) (D.P.b+a) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨ρ,r,K,L,C,h,hp,by linarith,by linarith,hb.pos,hb.large.trans hK,hC,hL,?_,?_,?_⟩
  · exact SmoothNear.mono hb.smooth fun _ hz => ⟨hs' h₃ hz.1,hz.2⟩
  · exact hw'.mono fun _ ha _ hx => ha _ (hs' h₅ hx)
  · exact hs.mono fun _ ha _ hx => ha _ (hs' h₄ hx)


theorem Region.inside (h : D.Region fromU ρ r K L C) :
    Small fun T => Icc (D.X (-T)) (D.X T) ⊆ Ioo (D.P.b-ρ) (D.P.b+ρ) :=
  h.admissible.inside h.width

theorem Region.interior (h : D.Region fromU ρ r K L C) :
    Icc (D.P.b-ρ) (D.P.b+ρ) ⊆ Ioo D.P.u D.P.v :=
  fun _ hx => ⟨h.lower.trans_le hx.1,hx.2.trans_lt h.upper⟩

namespace Box
variable (h : D.Box e x r K L)
include h

theorem large : 1 ≤ K := h.data.large
theorem pos : 0 < K := h.data.positive

theorem test (v : Vec s) : |D.P.dual e x v| ≤ K*‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((D.P.dual e x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h.dual (norm_nonneg _))

theorem proj (v : Vec s) : ‖D.P.proj e x v‖ ≤ (1+K)*‖v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,h.line.norm,mul_one,add_mul,one_mul]
  exact add_le_add le_rfl (h.test _)

end Box

def forcing (K : ℝ) (p : ℕ) := (1+K)*(K*2^(p+1))

theorem forcing_pos (hK : 0 < K) (p : ℕ) : 0 < forcing K p := by
  unfold forcing
  positivity

namespace Box
variable (h : D.Box e x r K L)
include h

theorem force (hy : ‖y‖ ≤ 2*M) (hb : ‖y‖ ≤ r) :
    (1+K)*‖D.nonlin x e y‖ ≤ forcing K D.p * M^(D.p+1) := by
  have hk := h.pos
  have hh := (h.data.value (by omega) hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) hk.le)
  rw [mul_pow] at hh
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+K)).trans_eq
    (by unfold forcing; ring)

theorem force₁ (hM : 0 ≤ M) (hy : ‖y‖ ≤ 2*M) (hb : ‖y‖ ≤ r)
    (hv : ‖v‖ ≤ 2*u) :
    (1+K)*‖D.current x e y v‖ ≤ forcing K D.p * (M^D.p*u) := by
  have hk := h.pos
  have hh := (h.data.slope.value h.order hb).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) hk.le)
  have h₁ := ((D.current x e y).le_opNorm v).trans
    (mul_le_mul hh hv (norm_nonneg _) (by positivity))
  rw [mul_pow] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+K)).trans_eq
    (by unfold forcing; rw [pow_succ]; ring)

end Box
end Feedback
end ReturnLaws
