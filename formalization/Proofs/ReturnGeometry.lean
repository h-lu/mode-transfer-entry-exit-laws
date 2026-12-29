module

public import Statement
public import Proofs.ReturnTransport
public import Proofs.OutgoingData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Family bounds on rates, moving axes and propagation -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}

def Limited {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (a b M : ℝ) :=
  ∀ x ∈ Icc a b, ∃ v, HasDerivWithinAt f v (Icc a b) x ∧ ‖v‖ ≤ M

theorem Limited.dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (h : Limited f a b M) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖f s - f t‖ ≤ M*|s-t| := by
  rcases eq_or_lt_of_le (hs.1.trans hs.2) with he|hl
  · have : s = t := by rw [he,Icc_self] at hs ht; exact hs.trans ht.symm
    simp [this]
  have hd : DifferentiableOn ℝ f (Icc a b) := fun x hx =>
    (h x hx).choose_spec.1.differentiableWithinAt
  have hv (x) (hx : x ∈ Icc a b) : ‖derivWithin f (Icc a b) x‖ ≤ M := by
    obtain ⟨v,hv,hw⟩ := h x hx
    rwa [hv.derivWithin (uniqueDiffOn_Icc hl _ hx)]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_derivWithin_le hd hv ht hs

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}

structure Geometry (D : Vec q → Passage n d m) (i : Vec q) (M : ℝ) : Prop where
  one : 1 ≤ M
  rate : ∀ x ∈ Icc (D i).u (D i).v, 2 ≤ M*(D i).lam x ∧ |(D i).lam x| ≤ M
  slope : Limited (D i).lam (D i).u (D i).v M
  axis : Limited (Plant.axis D i) (D i).u (D i).v M

theorem geometry (R : Plant K D γ ρ) (ha : ∀ i ∈ K, (D i).Admissible γ) :
    ∀ᶠ M in atTop, ∀ i ∈ K, Geometry D i M := by
  have hs : terminalSites K D ⊆ sites K D :=
    fun _ hz => ⟨hz.1,((ha _ hz.1).entry.finish hz.2).1⟩
  have hl := R.base.lam_cont.mono hs
  have hc := terminal_compact R.base
  obtain ⟨μ,hμ,hm⟩ := compact_positive hc hl fun _ hz => (ha _ hz.1).lam_pos hz.2
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hl
  obtain ⟨L,hL,hb⟩ := R.trace_bound
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop L,eventually_ge_atTop A,
    eventually_ge_atTop (2/μ),eventually_ge_atTop (L*L),eventually_ge_atTop ((L*L)/μ^2)]
    with M hM h₁ h₂ h₃ h₄ h₅ i hi
  let P := D i
  have hp := ha i hi
  have hn := one_pos.trans_le hM
  have hL' := one_pos.trans_le hL
  have hd (x) (hx : x ∈ Icc P.u P.v) :
      ∃ v, HasDerivWithinAt P.lam v (Icc P.u P.v) x ∧
        |v| ≤ L*L ∧ HasDerivAt P.r (deriv P.r x) x ∧ ‖deriv P.r x‖ ≤ L := by
    have h₀ := hp.entry.finish hx
    have hq := hb _ hi _ h₀
    rw [R.trace_deriv hi h₀] at hq
    simp only [trace,Prod.norm_def,max_le_iff] at hq
    have hv := ((hp.entry.vec.at_point h₀).differentiableAt (by simp)).hasDerivAt
    have hm : HasDerivWithinAt P.A₀ (R.tangent (i,x)) P.regularSet x :=
      (R.origin_deriv i x).hasDerivWithinAt.congr
        (fun _ ht => R.base_eq hi ht.1) (R.base_eq hi h₀.1)
    have hh := (UnitLine.along h₀ (hp.entry.unique _ h₀) (fun _ ht => (hp.entry.spectral ht).2)
      ((hp.entry.spectral h₀).1.weaken R.base.pos.le) hm hv.hasDerivWithinAt
      (((hp.entry.row.at_point h₀).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)).1
    refine ⟨_,hh.mono hp.entry.finish,?_,hv,hq.2.2.1⟩
    rw [← Real.norm_eq_abs]
    apply ((P.l x).le_of_opNorm_le hq.1.2.2 _).trans
    have ht := (R.tangent (i,x)).le_of_opNorm_le hq.2.1 (P.r x)
    rw [(hp.spectral hx).2.2,mul_one] at ht
    exact mul_le_mul_of_nonneg_left ht hL'.le
  refine ⟨hM,?_,?_,?_⟩
  · intro x hx
    exact ⟨((div_le_iff₀ hμ).mp h₃).trans (mul_le_mul_of_nonneg_left
      (hm (i,x) ⟨hi,hx⟩).le hn.le), (hA (i,x) ⟨hi,hx⟩).trans h₂⟩
  · intro x hx
    obtain ⟨v,hv,hw,_⟩ := hd _ hx
    exact ⟨v,hv,hw.trans h₄⟩
  intro x hx
  obtain ⟨v,hv,hw,hr,hb'⟩ := hd _ hx
  have h₀ := hp.lam_pos hx
  have hm' : μ < P.lam x := hm (i,x) ⟨hi,hx⟩
  have hi' := hv.inv h₀.ne'
  have hsite : HasDerivAt (fun x => point D i x 0 P.w₀) ((0,1,0),0) x :=
    ((hasDerivAt_const _ _).prodMk ((hasDerivAt_id' x).prodMk
      (hasDerivAt_const _ _))).prodMk (hasDerivAt_const _ _)
  refine ⟨_,hsite.hasDerivWithinAt.prodMk (hi'.prodMk hr.hasDerivWithinAt),?_⟩
  simp only [Prod.norm_def,max_le_iff,norm_zero,norm_one]
  refine ⟨⟨⟨hn.le,hM,hn.le⟩,hn.le⟩,?_,hb'.trans h₁⟩
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_pow,abs_of_pos h₀]
  exact (div_le_div₀ (by positivity) hw (by positivity) (by gcongr : μ^2 ≤ P.lam x^2)).trans h₅

open Arc
theorem Gauge.propagation (hδ : H.Tiny δ) (hx : Stop X H.r) (ha : ∀ i ∈ K, (D i).Admissible γ) :
    ∀ᶠ N in atTop, Small fun e => ∀ i ∈ K, (D i).Propagation X δ e N := by
  obtain ⟨_,_,hw⟩ := Gauge.linear_stage hδ hx
  obtain ⟨M,hm⟩ := hw.exists
  filter_upwards [R.geometry ha,eventually_ge_atTop M,eventually_ge_atTop (2*M^2),
    eventually_ge_atTop (2*M^2*M),eventually_ge_atTop (LinearStage.bound M*maxCarry M),
    eventually_ge_atTop (endCost M * maxCarry M)] with N hN hn h₁ h₂ h₃ h₄
  filter_upwards [hm,R.base.norms one_pos,ScaleLimit.mul_small (N*(2*M^2)) one_pos]
    with e he hr ht i hi
  exact (he i hi).propagate (ha _ hi)
    ((he i hi).ramp (ha _ hi) (hr i hi) hn h₁ h₂ (hN i hi).rate ht.le) h₃ h₄

end Plant
end Passage
end ReturnLaws
