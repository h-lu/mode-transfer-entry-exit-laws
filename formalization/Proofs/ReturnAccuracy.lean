module

public import Statement
public import Proofs.ReturnElapsed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The four error scales for a root with prescribed phase tolerance -/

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

def accuracyCost (M δ L : ℝ) :=
  max (max (M*(shapeCost M δ+L)) ((1+2*M)*spread M δ))
    (max (readCost M δ+1+M) (clockCost M δ+M^2*L))

theorem accuracy_pos (hm : 1 ≤ M) (δ L : ℝ) : 0 < accuracyCost M δ L :=
  lt_max_of_lt_right (lt_max_of_lt_left (by have := read_pos hm δ; positivity))

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem accuracy {T : ℝ → ℝ} {rt : ℝ} (hh : R.History X i M δ e W Y)
    (hb : R.PrimitiveBounds r M σ) (hk : |(D i).k₀ s| ≤ M)
    (ht : (D i).Travels δ e x ⟨W,Y,T⟩) (hr : e ≤ rt)
    (hz : |(D i).pivot δ e s-z| ≤ L*(e*rt))
    (hc : accuracyCost M δ L ≤ C) :
    (D i).Accuracy δ e s σ (e*rt) rt C x ⟨W,Y,T⟩ := by
  unfold accuracyCost at hc
  simp only [max_le_iff] at hc
  have hm := h.ray.pos
  have he := h.ray.step.1
  have hrt := he.trans_le hr
  have hs : e^2 ≤ e*rt := (sq e).trans_le (mul_le_mul_of_nonneg_left hr he.le)
  have hh₁ := (shape_pos h.ray.field.size h.room.pos).le
  have hh₂ := (clockCost_pos h.ray.field.size h.room.pos).le
  refine ⟨?_,h.fast.trans (mul_le_mul_of_nonneg_right hc.1.2 he.le),
    (h.slow hb hh.expansion).trans (mul_le_mul_of_nonneg_right hc.2.1 (sq_nonneg _)),rfl,?_⟩
  · apply h.position.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hc.1.1 (mul_pos he hrt).le)
    rw [mul_assoc M,add_mul (shapeCost M δ)]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs hh₁) hz) hm.le
  apply le_of_mul_le_mul_left _ he
  apply (h.elapsed hh hb hk ht).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hs hh₂)
    (mul_le_mul_of_nonneg_left hz (sq_nonneg M))).trans
  exact (show _ = (clockCost M δ+M^2*L)*(e*rt) by ring).trans_le
    ((mul_le_mul_of_nonneg_right hc.2.2 (mul_pos he hrt).le).trans_eq (by ring))

end Aim
end Plant
end Passage
end ReturnLaws
