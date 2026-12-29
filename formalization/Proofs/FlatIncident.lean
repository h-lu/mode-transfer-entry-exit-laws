module

public import Statement
public import Proofs.FlatFactor
public import Proofs.ProjectionEstimate
public import Proofs.MatchingFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Passage from flat entrance jets or a flat tested factor to the exact mixed residual -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {B p : ℝ}

local notation "Ω" => Passage.wave (D i) δ e z
local notation "Z₀" => (Passage.reference (D i) δ e χ)
local notation "α₀" => axis D i

theorem _root_.ReturnLaws.Passage.Projected.flat_end
    (h : P.Projected X δ a) (ha : P.EntrySide γ) (hs : P.Short X a)
    (hv : Poly (P.V X δ) P.a P.v) (hr : Small fun e => P.Rate e 1)
    (ht : Small fun e => P.Through X δ e a C ξ) (hξ : 0 < ξ)
    (hz : ∀ j, P.E X δ j = 0) :
    Flat fun e => weighted e (P.action e) (P.incoming δ e).y P.u := by
  obtain ⟨A,_,B,hB,he⟩ := hv
  apply (h.2 hz).transfer (L := C) (p := -A) hB.le hξ
  filter_upwards [he,hr,ht] with e hp hh ht'
  let f := weighted e (P.action e) (P.incoming δ e).y
  let V := P.V X δ e P.u (P.a+a)
  have hx := hs.start_mem
  have hv : ‖V‖ ≤ B*e^(-A) :=
    hp _ ⟨hx.1,hx.2.le.trans ha.uv⟩ _ ⟨hx.2.le,ha.uv⟩
  have h₀ := ht'.2.2 _ (right_mem_Icc.mpr hx.2.le)
  have h₁ : ‖f P.u - V (f (P.a+a))‖ ≤ C*Real.exp (-ξ/e) :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans h₀)
  have h₂ := (norm_le_norm_sub_add (f P.u) (V (f (P.a+a)))).trans
    (add_le_add h₁ (V.le_of_opNorm_le hv _))
  have h₃ : f (P.a+a) = Real.exp (-P.S (P.a+a)/e) • (P.incoming δ e).y (P.a+a) := by
    have hw : P.action e (P.a+a) = P.S (P.a+a) := hh.regular ha hx.1 (hs.regular ha)
    unfold f weighted
    rw [hw]
  rw [h₃,add_comm (C*Real.exp (-ξ/e))] at h₂
  exact h₂

namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

include Z in
theorem amplitude_flat (hr : H.Narrow l) (hx : Stop X l) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) (ha : ∀ i ∈ K, (D i).Admissible γ)
    (hχ : Weight K D χ) (hi : i ∈ K)
    (hv : Poly ((D i).V X δ) (D i).a (D i).v)
    (hf : (∀ j, (D i).E X δ j = 0) ∨ ∃ j, Flat fun e => (D i).factor X δ e j) :
    Flat fun e => (D i).amp δ e χ := by
  by_cases hz : ∀ j, (D i).E X δ j = 0
  · obtain ⟨a,hs⟩ := R.base.short hx
    obtain ⟨C,_,ξ,hξ,ht⟩ := F.through Z hr hx hδ hd hs
    have hp := F.projected Z hr hi hx hδ hd (hs _ hi)
    have hh := hp.flat_end (ha _ hi).entry (hs _ hi) hv
      ((R.base.norms one_pos).mono (fun _ he => he _ hi)) (ht.mono (fun _ he => he _ hi)) hξ hz
    obtain ⟨_,hu⟩ := (F.boxes Z hr hx hδ hd ha hχ).exists
    obtain ⟨M,hM,hm⟩ := (hu.and (eventually_gt_atTop (0:ℝ))).exists
    apply hh.comparison (matchCost_pos hm).le
    filter_upwards [hM] with e he
    rw [Real.norm_eq_abs]
    exact (he _ hi).amp_bound
  obtain ⟨k,hk⟩ := hf.resolve_left hz
  obtain ⟨j,hj⟩ := order_of_ne hz
  obtain ⟨C,hC,ξ,hξ,hm⟩ := F.finite_match Z hr hx hδ hd ha hχ hi hj
  exact flat_match hC hξ hm (product_flat (ha _ hi).entry hv hk j)

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
