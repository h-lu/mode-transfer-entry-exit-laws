module

public import Statement
public import Proofs.ShotRate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform estimates on the actual ray for both choices of starting point -/

theorem tube_interval {b : ℝ} {P : ℝ → ℝ → Prop} (h : ∀ᶠ z in tube b, P z.1 z.2) :
    ∃ r > 0, Small fun e => ∀ x ∈ Icc (b-r) (b+r), P e x := by
  obtain ⟨u,hu,v,hv,h⟩ := mem_prod_iff.mp h
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  rw [Real.closedBall_eq_Icc] at hr'
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_mem_set.mpr hu] with e he
  exact fun x hx => h (a := (e,x)) ⟨he,hr' hx⟩

set_option synthInstance.maxHeartbeats 160000
namespace Feedback
variable {s j p i : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

theorem Admissible.near (h : D.Admissible fromU) {Q : ℝ → Prop}
    (hq : ∀ᶠ x in 𝓝 D.P.b, Q x) :
    Small fun T => ∀ x ∈ Icc (D.X (-T)) (D.X T), Q x := by
  obtain ⟨t,ht,hc⟩ := (ScaleLimit.pos.and h.regular.coordinates).exists
  have h₀ : (0 : ℝ) ∈ Icc (-t) t := ⟨neg_nonpos.mpr ht.le,ht.le⟩
  have hx : Tendsto D.X (𝓝 0) (𝓝 D.P.b) := by
    rw [← hc.2.1]
    exact (hc.1.at_point h₀).continuousAt
  filter_upwards [ScaleLimit.pos,h.regular.coordinates,short_center (hx.eventually hq)]
    with T hT hX hs
  intro x hmem
  have hl := (neg_lt_self hT).le
  obtain ⟨u,hu,rfl⟩ := hX.cover (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl hmem
  exact hs u hu

theorem Admissible.inside (h : D.Admissible fromU) (hr : 0 < r) :
    Small fun T => Icc (D.X (-T)) (D.X T) ⊆ Ioo (D.P.b-r) (D.P.b+r) :=
  h.near (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith) (by linarith)))

end Feedback


set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}

theorem Stage.allowance (h : S.Stage) : Allowance (fun e => |e * Real.log (S.dLin e)|) := by
  refine ⟨Eventually.of_forall fun _ => abs_nonneg _,?_⟩
  simpa only [dLin,abs_zero] using (h.regular.height_log h.admissible.controlled h.pos).abs

theorem M_pos (h : S.D.P.Line e x) (hl : 0 < S.dLin e) (hd : 0 < d) : 0 < S.M e d x :=
  mul_pos (div_pos hd hl) h.size

theorem M_deriv (h : S.D.P.Line e x) (d : ℝ) :
    HasDerivAt (S.M e d) ((1/e) * (S.D.P.linearRate e x * S.M e d x)) x := by
  apply (h.size_deriv.const_mul (d / S.dLin e)).congr_deriv
  unfold M
  ring

theorem M_unit (h : S.D.P.Line e x) (d : ℝ) :
    S.M e d x • S.D.P.unit e x = (d/S.dLin e) • S.D.P.Y e x := by
  rw [M,Contact.unit,smul_smul,mul_inv_cancel_right₀ h.size.ne']

theorem data_eq (h : S.D.P.Line e S.left) (hl : S.D.P.Linear e) (d : ℝ) :
    S.data e d = (d / S.dLin e) • S.D.P.Y e S.start := by
  rw [data,start]
  split_ifs
  · rw [hl.2.1]
  · exact M_unit h d

structure Strip (D : Feedback s) (e x C : ℝ) : Prop where
  line : D.P.Line e x
  rate : |D.P.linearRate e x - D.P.lam x - e*D.P.transport x| ≤ C*e^2
  close : |D.projected e x - D.c| ≤ |D.c|/4

theorem Strip.mono (h : Strip D e x C) (hle : C ≤ K) : Strip D e x K :=
  ⟨h.line,h.rate.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),h.close⟩

theorem strips (h : D.Admissible fromU) : ∃ C > 0, ∃ r > 0,
    Small fun e => ∀ x ∈ Icc (D.P.b-r) (D.P.b+r), Strip D e x C := by
  obtain ⟨C,hC,hb⟩ := h.regular.rate_bound h.controlled h.regular.span
  refine ⟨C,hC,tube_interval (P := fun e x => Strip D e x C) ?_⟩
  filter_upwards [hb,h.line,h.projected_close] with z hz hl hp
  exact ⟨hl,hz,hp⟩


theorem Stage.ray (hs : S.Stage)
    (hb : Small fun e => ∀ x ∈ Icc S.left S.right, Strip S.D e x C) :
    Small fun e => S.Ray e C := by
  obtain ⟨K,_,hh⟩ := hs.regular.height hs.admissible.controlled hs.pos hs.length hs.coord 0
  filter_upwards [hb,hh,hs.regular.linear,hs.admissible.controlled.2.1] with e h₁ h₂ hl he
  have hd : 0 < S.dLin e := h₂.2.1
  refine ⟨hl,he,hd,?_,?_⟩
  · rw [data_eq (h₁ S.left (left_mem_Icc.mpr hs.left_le)).line hl,
      div_self hd.ne',one_smul]
  intro t ht
  have hm := h₁ _ (hs.span ht)
  have hv := hm.line
  refine ⟨hv.back,hv.pair,hv.norm,hv.direction_eq,hv.test_eq,hm.rate,hm.close,?_⟩
  intro d hd'
  refine ⟨M_pos hv hd hd',?_⟩
  have hy : ‖S.D.P.Y e (S.D.X t)‖ = S.δ*S.dLin e*S.D.P.R S.D.n e t *
      Real.exp (S.D.α*t^S.D.n/e) := (h₂.2.2.2.2.1 t ht).2
  change S.M e d (S.D.X t) = _
  rw [M,hy]
  field_simp

theorem Ray.mono (h : S.Ray e C) (hle : C ≤ K) : S.Ray e K := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro t ht
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h.2.2.2.2 t ht
  exact ⟨ha,hb,hc,hd,he,hf.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _)),hg,hh⟩

theorem Ray.dlin (h : S.Ray e C) : 0 < S.dLin e := h.2.2.1

theorem Ray.size (h : S.Ray e C) (ht : t ∈ Icc (-S.T₁) S.T₁) (hd : 0 < d) :
    0 < S.M e d (S.D.X t) ∧ S.M e d (S.D.X t) =
      S.δ * d * S.D.P.R S.D.n e t * Real.exp (S.D.α*t^S.D.n/e) :=
  (h.2.2.2.2 t ht).2.2.2.2.2.2.2 _ hd

end Shot
end ReturnLaws
