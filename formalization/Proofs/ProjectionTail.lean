module

public import Statement
public import Proofs.EntryWeighted
public import Proofs.MiddleScale

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform suppression of the nonlinear forcing on the second half of the short interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}

namespace Gauge
open Layer
variable {F : H.Walk (Stop.reflect X H.r)} {f : ℝ → Vec n} {N : ℝ}
namespace Walk.Agrees
variable (ha : F.Agrees i δ e l W Y)
def premium (H : R.Gauge) (M C : ℝ) := LinearStage.bound M * (C*(2*H.r)*H.r)/H.μ

def ceiling (H : R.Gauge) (M C δ : ℝ) := premium H M C + LinearStage.bound M * δ

theorem premium_pos (H : R.Gauge) (hm : 0 < M) (hc : 0 < C) : 0 < premium H M C := by
  have := H.radius
  have := H.damping
  have := LinearStage.positive hm
  unfold premium; positivity

theorem ceiling_pos (H : R.Gauge) (hm : 0 < M) (hc : 0 < C) (hd : 0 < δ) :
    0 < ceiling H M C δ := by
  have := premium_pos H hm hc
  have := LinearStage.positive hm
  unfold ceiling; positivity

include ha

theorem latter (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) :
    let P := D i
    let u := weighted e P.S Y
    let s := P.a + l/2
    let t := P.a + l
    ‖u t - Arc.plain P X δ e t s (u s)‖ ≤ premium H M C * slack (H.μ*(l/2)) e := by
  have hp := R.base.entry _ hi
  have hm := LinearStage.positive hM.data.pos
  have hu := H.radius
  have hc := hf.size
  have hs := hl.regular hp
  have hh := half_pos hl.pos
  have h₀ := le_add_of_nonneg_right (a := (D i).a) hh.le
  have h₁ := add_le_add_right (half_le_self hl.pos.le) (D i).a
  have h₂ := (hs (right_mem_Icc.mpr hl.start_mem.1)).1
  have hd := hf.driven.restrict (Icc_subset_Icc h₀ h₂.2)
  have hb := slack_pos (H.μ*(l/2)) e
  dsimp only
  rw [premium,div_mul_eq_mul_div]
  refine hd.decreasing h₁ he.1 H.damping (by positivity)
    (fun x hx' => hv.S_diff ⟨h₀.trans hx'.1,hx'.2.trans h₂.2⟩ h₂) ?_
  intro x hxt
  have hz := hM.uniform hxt.2 ((Icc_subset_Icc (h₀.trans hxt.1) le_rfl).trans hs)
  apply (ContinuousLinearMap.le_of_opNorm_le _ hz _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (ha.source hr hi hδ hx hl he hf
    ⟨h₀.trans hxt.1,hxt.2⟩) hm.le)
  rw [mul_assoc _ (slack ..),slack,← Real.exp_add,mul_assoc]
  exact le_of_eq (by ring_nf)

theorem over_layer (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hl : (D i).Short X l) (he : e ∈ Ioc 0 H.r)
    (hf : (D i).Forced X δ e C W Y f) (hM : (D i).LinearStage X δ e M N)
    (hv : (D i).Rate e η) :
    let P := D i
    let Z := P.layer X δ e
    P.EntryIVP X δ e Z ∧ Z.2 (l/e) = Y (P.a+l) ∧
      ∀ t ∈ Icc 0 (l/e), ‖Real.exp (-P.S (P.a+e*t)/e) • Z.2 t‖ ≤ ceiling H M C δ := by
  have h := F.selected hi hδ (Ioc_subset_Icc_self he) (actual_stop (hr.stop hx) he.1.le)
  have ht := right_mem_Icc.mpr (div_pos hl.pos he.1).le
  refine ⟨h.1,?_,?_⟩
  · have hh := (ha _ ht).2
    rw [mul_div_cancel₀ _ he.1.ne'] at hh
    exact (h.2.2 ht.1).trans hh.symm
  intro t hu
  have hs := Short.scale he.1 hu
  rw [h.2.2 hu.1,← (ha _ hu).2]
  exact ha.bounded hr hi hδ hx hl he hf hM hv
    ⟨le_add_of_nonneg_right hs.1,add_le_add le_rfl hs.2⟩

end Walk.Agrees
end Gauge
end Plant

end Passage
end ReturnLaws
