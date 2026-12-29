module

public import Statement
public import Proofs.EntryFeedback
public import Proofs.LayerTail

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth displacement and uniform jets of its physical tail -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk X)


def slowPrime (δ : ℝ) : Field (Vec q) (Vec d) := fun i t e => (F.field δ i t e).1
def drag (δ : ℝ) : Field (Vec q) (Vec d) := fun i t e => (F.cost i δ e t).2.1
def clock (δ : ℝ) : Field (Vec q) ℝ := fun i t e => (F.cost i δ e t).1

theorem slow_decays (hδ : H.Tiny δ) (hb : BoundedStop X) :
    Decaying H.zone H.rate (F.slowPrime δ) H.μ := by
  refine Decaying.of_smooth H.damping (fun _ hi => H.rate_neg hi)
    (fun i _ => (R.pulse_cd.comp (F.args_cd i δ)).fst) ?_
  intro k
  have hh := F.jets hδ hb k
  have ht := F.inputs hb hh.1 hh.2
  exact (ht.map (F.data_bound hδ) (F.rest_bound hδ) R.force_cd).delta.project
    (ContinuousLinearMap.fst ℝ (Vec d) (Vec n))

theorem cost_jet (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k H.rate (fun i t e => F.cost i δ e t) := by
  have hh := F.jets hδ hb k
  have ht := F.inputs hb hh.1 hh.2
  have hc := R.smooth.comp (f := fun z : Site q d × Vec n => input z.1 z.2)
    (by unfold input; fun_prop)
  exact (ht.map (F.data_bound hδ) (F.rest_bound hδ) hc).delta

theorem drag_decays (hδ : H.Tiny δ) (hb : BoundedStop X) :
    Decaying H.zone H.rate (F.drag δ) H.μ := by
  refine Decaying.of_smooth H.damping (fun _ hi => H.rate_neg hi)
    (fun i _ => (F.cost_cd i δ).snd.fst) ?_
  intro k
  exact ((F.cost_jet hδ hb k).project
    (ContinuousLinearMap.snd ℝ ℝ (Phase n d))).project (ContinuousLinearMap.fst ℝ (Vec d) (Vec n))

theorem clock_decays (hδ : H.Tiny δ) (hb : BoundedStop X) :
    Decaying H.zone H.rate (F.clock δ) H.μ := by
  refine Decaying.of_smooth H.damping (fun _ hi => H.rate_neg hi)
    (fun i _ => (F.cost_cd i δ).fst) ?_
  intro k
  exact (F.cost_jet hδ hb k).project (ContinuousLinearMap.fst ℝ ℝ (Phase n d))

theorem tail_eq (hi : i ∈ K) (hδ : H.Tiny δ) (he : e ∈ H.zone.params) (ht : 0 ≤ t) :
    suffix (F.slowPrime δ) i t e = F.terminal i δ e - F.W i δ e t :=
  (F.w_limit hi hδ (param he)).2 t ht

theorem tail_jet (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k H.rate (fun i t e => F.terminal i δ e - F.W i δ e t) :=
  ((F.slow_decays hδ hb).suffix_jet k).congr fun _ hi _ ht _ he => F.tail_eq hi hδ he ht

theorem displacement_cd (hi : i ∈ K) (hδ : H.Tiny δ) (hb : BoundedStop X) :
    ContDiffOn ℝ ∞ (F.displacement i δ) H.zone.params :=
  (F.drag_decays hδ hb).suffix_cd hi le_rfl

theorem terminal_cd (hi : i ∈ K) (hδ : H.Tiny δ) (hb : BoundedStop X) :
    ContDiffOn ℝ ∞ (F.terminal i δ) H.zone.params :=
  (contDiffOn_const.add (contDiffOn_id.smul (F.displacement_cd hi hδ hb))).congr
    (fun _ he => F.terminal_eq hi hδ (param he))

theorem terminal_deriv (hi : i ∈ K) (hδ : H.Tiny δ) (hb : BoundedStop X) (hx : X 0 = 0) :
    HasDerivAt (F.terminal i δ) ((D i).shift δ) 0 := by
  have h₀ : H.zone.params ∈ 𝓝 (0:ℝ) :=
    Ioo_mem_nhds (neg_lt_zero.mpr H.radius) H.radius
  have hd := ((F.displacement_cd hi hδ hb).contDiffAt h₀).differentiableAt (by simp)
  have hh := (((hasDerivAt_id' (0:ℝ)).smul hd.hasDerivAt).const_add (D i).w₀)
  simp only [zero_smul,one_smul,zero_add,F.displacement_zero hi hδ hx] at hh
  exact hh.congr_of_eventuallyEq ((eventually_mem_set.mpr h₀).mono fun _ he =>
    F.terminal_eq hi hδ (param he))

def finalField (δ : ℝ) : Field (Vec q) (Vec d) := fun i _ => F.terminal i δ

theorem final_jet (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    Jet H.zone k 0 (F.finalField δ) := by
  have ht : Jet H.zone k 0 (fun i t e => F.terminal i δ e - F.W i δ e t) :=
    (F.tail_jet hδ hb k).relax (fun _ hi => H.rate_le hi)
  apply (ht.add (F.jets hδ hb k).1).congr
  exact fun _ _ _ _ _ _ => sub_add_cancel _ _

theorem terminal_bound (hδ : H.Tiny δ) (hb : BoundedStop X) (k : ℕ) :
    ∃ C > 0, ∀ i ∈ K, ∀ e ∈ H.zone.params, ‖iteratedDeriv k (F.terminal i δ) e‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := (F.final_jet hδ hb k).bound k le_rfl 1 one_pos
  exact ⟨C,hC,fun i hi e he => by
    simpa only [mul_zero,Real.exp_zero,mul_one,nth,finalField] using h i hi 0 le_rfl e he⟩

theorem final_bound (hδ : H.Tiny δ) (hb : BoundedStop X) :
    Bound H.zone (F.finalField δ) := by
  obtain ⟨C,hC,h⟩ := F.terminal_bound hδ hb 0
  simp only [iteratedDeriv_zero] at h
  exact ⟨C,hC,fun _ hi _ _ _ he => h _ hi _ he⟩

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
