module

public import Statement
public import Proofs.LateBarrier

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Joint continuity of the removable quotient above the zero amplitude -/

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

def secant (V : Surface ℝ) (q : Plane × ℝ) :=
  dslope (V 0 q.1.1) q.1.2 (q.1.2 + q.2)

def displaced (V : Surface ℝ) (q : Plane × ℝ) :=
  V 0 q.1.1 (q.1.2 + q.2)

theorem secant_cont (h : ContDiffAt ℝ 2 (slice V 0) (x,m)) :
    ContinuousAt (secant V) ((x,m),0) := by
  have hd : ContDiffAt ℝ (1+1:ℕ) (displaced V) ((x,m),0) := by
    have hv : ContDiffAt ℝ (1+1:ℕ) (slice V 0) (x,m+(0:ℝ)) := by
      rw [add_zero]; exact h
    exact hv.comp ((x,m),(0:ℝ)) (f := fun z : Plane × ℝ => (z.1.1,z.1.2+z.2))
      (by fun_prop)
  apply (factor_smooth hd).continuousAt.congr_of_eventuallyEq
  filter_upwards [factor_near (hd.of_le (by norm_num)),hd.eventually (by simp),
    continuousAt_fst.eventually (h.eventually (by simp))] with ⟨⟨y,a⟩,t⟩ hf hc he
  by_cases ht : t = 0
  · subst t
    rw [secant,add_zero,dslope_same,factor_zero]
    have hv : DifferentiableAt ℝ (V 0 y) a :=
      (partial_eq (he.differentiableAt (by simp))).differentiableAt
    have hh : HasDerivAt (fun t => V 0 y (a+t)) (deriv (V 0 y) a) 0 := by
      have h₁ := hv.hasDerivAt
      have h₂ : HasDerivAt (V 0 y) (deriv (V 0 y) a) (a+0) := by rwa [add_zero]
      simpa only [mul_one,Function.comp_def] using! h₂.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add a)
    exact hh.unique (partial_eq (hc.differentiableAt (by simp)))
  have hn : a+t ≠ a := by simpa using ht
  change t * factor (displaced V) ((y,a),t) = V 0 y (a+t) - V 0 y (a+0) at hf
  rw [add_zero] at hf
  simp only [secant,dslope_of_ne _ hn,slope_def_field,add_sub_cancel_left]
  exact (div_eq_iff ht).mpr ((mul_comm _ _).trans hf).symm

theorem secant_branch (hc : ContinuousAt (G.branch S) x)
    (hv : ContDiffAt ℝ 2 (slice V 0) (x,G.branch S x)) :
    ContinuousAt (fun z : Plane => dslope (V 0 z.1) (G.branch S z.1) z.2)
      (x,G.branch S x) := by
  have hh : ContinuousAt (fun z : Plane => G.branch S z.1) (x,G.branch S x) :=
    hc.comp (x := (x,G.branch S x)) (f := Prod.fst) continuousAt_fst
  have hu := secant_cont hv
  have he := (continuousAt_fst.prodMk hh).prodMk (continuousAt_snd.sub hh)
  rw [← sub_self (G.branch S x)] at hu
  simpa only [Function.comp_def,secant,Pi.sub_apply,add_sub_cancel] using! hu.comp
    (x := (x,G.branch S x)) (f := fun z : Plane => ((z.1,G.branch S z.1),z.2-G.branch S z.1)) he

theorem Column.joint (hh : ∀ᶠ y in 𝓝 x, G.Column S r y)
    (hc : ContinuousAt (G.branch S) x) (hv : Vanishing S V r K x)
    (hl : ContDiffAt ℝ 2 S.D.P.lam x) (hm : m ∈ Ioc (0:ℝ) r)
    (ha : G.branch S x ≤ m) :
    ContinuousAt (fun z : Plane => G.divided S V z.1 z.2) (x,m) := by
  have h := hh.self_of_nhds
  have hi := Ioc_subset_Icc_self hm
  have hf : ContDiffAt ℝ 2 (slice (G.f S) 0) (x,m) := by
    have hd := (h.smooth _ hi).of_le (m := 2) (by norm_num)
    have hl' := hl.comp (x,m) (f := Prod.fst) contDiffAt_fst
    unfold slice f Graph.rate
    simp only [ite_true]
    exact contDiffAt_snd.mul (hl'.add ((contDiffAt_snd.pow _).mul hd))
  have hd : ContinuousAt (fun z : Plane => G.branch S z.1) (x,m) :=
    hc.comp (x := (x,m)) (f := Prod.fst) continuousAt_fst
  rcases ha.eq_or_lt with rfl|ht
  · have h₁ := secant_branch hc (hv.smooth _ hi)
    have h₂ := secant_branch hc hf
    apply (h₁.div h₂ (by rw [dslope_same,h.rate hm.1]; exact (h.rate_pos hm.1).ne')).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually hh,hd.eventually (lt_mem_nhds hm.1)] with z hc' hp
    exact congrFun (hc'.slope_form V hp) z.2
  have hi' := (hv.smooth _ h.mem).continuousAt.comp (x := (x,m))
    (f := fun z : Plane => (z.1,G.branch S z.1)) (continuousAt_fst.prodMk hd)
  apply (((hv.smooth _ hi).continuousAt.sub hi').div hf.continuousAt
    (h.above hm.2 ht).ne').congr_of_eventuallyEq
  filter_upwards [hd.eventually_lt continuousAt_snd ht] with z hz
  rw [divided,ite_eq_right (fun hh => hz.ne' hh.1)]
  rfl

end Graph
end ReturnLaws
