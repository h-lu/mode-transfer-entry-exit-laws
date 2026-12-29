module

public import Statement
public import Proofs.TerminalReference

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Independence of the terminal solution from the weight and secondary rate -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}
open EndFrame
namespace EndBox
variable (h : R.EndBox i δ e χ c M)
include h

theorem same {Z : EntryPath n d}
    (hf : (D i).Straight e (D i).u (D i).v Z.1 Z.2)
    (hw : Z.1 (D i).u = ((D i).incoming δ e).w (D i).u)
    (hp : (D i).proj (Z.2 (D i).u) = (D i).proj (((D i).incoming δ e).y (D i).u))
    (ht : (D i).l (D i).v (Z.2 (D i).v) = 0)
    (hy : ∀ x ∈ Icc (D i).u (D i).v, ‖Z.2 x‖ ≤ c) :
    EqOn Z.1 ((D i).reference δ e χ).1 (Icc (D i).u (D i).v) ∧
      EqOn Z.2 ((D i).reference δ e χ).2 (Icc (D i).u (D i).v) :=
  h.unique (Z := Z) (h.upgrade hf hw hp ht (fun x hx =>
    (hy _ hx).trans (by linarith only [h.tag]))) h.chosen

end EndBox
end Plant

namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

variable {χ' : ℝ}
include Z

theorem same_weight (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ) (hd : Small (F.Inward δ))
    (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ) (hχ' : Weight K D χ') :
    Small fun e => ∀ i ∈ K, (D i).SameReference δ e χ χ' := by
  obtain ⟨ξ,ha₁,ha₂⟩ := ((F.boxes Z hr hx hδ hd ha hχ).and (F.boxes Z hr hx hδ hd ha hχ')).exists
  obtain ⟨M,hm,hM⟩ := (ha₁.and ha₂).exists
  filter_upwards [hm,hM] with e h₁ h₂ i hi
  have hb := h₂ i hi
  obtain ⟨hf,hw,hp,ht,hy⟩ := hb.chosen
  exact (h₁ i hi).same (Z := (D i).reference δ e χ') hf hw hp ht
    (fun _ h₀ => (hy _ h₀).trans (hb.weight _ h₀))

theorem same_rate (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ) (hd : Small (F.Inward δ))
    (ha : ∀ i ∈ K, (D i).Admissible γ) (hχ : Weight K D χ)
    (ν' : Vec q → ℝ → ℝ) (hf : Family K (fun i => {D i with ν := ν' i}))
    (hχ' : Weight K (fun i => {D i with ν := ν' i}) χ') :
    Small fun e => ∀ i ∈ K,
      let U := (D i).reference δ e χ
      let V := ({D i with ν := ν' i} : Passage n d m).reference δ e χ'
      EqOn V.1 U.1 (Icc (D i).u (D i).v) ∧ EqOn V.2 U.2 (Icc (D i).u (D i).v) := by
  let D' := fun i => {D i with ν := ν' i}
  obtain ⟨γ',hb',ha'⟩ := hf.base
  obtain ⟨ρ',⟨R'⟩⟩ := hb'.plant
  have h₂ := R'.boxes_of (δ := δ) (F.u_near Z hr hx hδ hd)
    (fun _ hη => F.u_subexp Z hr hx hδ hd hη) ha' hχ'
  obtain ⟨ξ,ha₁,ha₂⟩ := ((F.boxes Z hr hx hδ hd ha hχ).and h₂).exists
  obtain ⟨M,hm,hM⟩ := (ha₁.and ha₂).exists
  filter_upwards [hm,hM] with e h₁ h₃ i hi
  have hb := h₃ i hi
  obtain ⟨hv,hw,hp,ht,hy⟩ := hb.chosen
  exact (h₁ i hi).same (Z := (D' i).reference δ e χ') hv hw hp ht
    (fun _ h₀ => (hy _ h₀).trans (hb.weight _ h₀))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
