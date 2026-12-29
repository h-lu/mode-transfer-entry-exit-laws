module

public import Statement
public import Proofs.SecondaryBuffer

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Terminal spectral inequalities and displacement of the leading line -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

def complement (P : Passage n d m) (x : ℝ) (y : Vec n) := y - P.l x y • P.r x

def secondary (P : Passage n d m) (c x : ℝ) :=
  P.A₀ x - c • outer (P.r x) (P.l x)

namespace Admissible
variable (h : P.Admissible γ)
include h

theorem entry : P.EntrySide γ := h.1
theorem ub : P.u < P.b := h.2.1
theorem bv : P.b < P.v := h.2.2.1
theorem uv : P.u < P.v := h.ub.trans h.bv
theorem u_mem : P.u ∈ Icc P.u P.v := left_mem_Icc.mpr h.uv.le
theorem v_mem : P.v ∈ Icc P.u P.v := right_mem_Icc.mpr h.uv.le
theorem b_mem : P.b ∈ Icc P.u P.v := ⟨h.ub.le,h.bv.le⟩
theorem vanish : P.S P.b = 0 := h.2.2.2.2.1
theorem nu : SmoothNear P.ν (Icc P.u P.v) := h.2.2.2.2.2.1
theorem nu_cont : ContinuousOn P.ν (Icc P.u P.v) :=
  fun _ hx => (h.nu.at_point hx).continuousAt.continuousWithinAt
theorem spectral (ht : t ∈ Icc P.u P.v) :
    Leader (P.A₀ t) (P.lam t) γ ∧ UnitLine (P.A₀ t) (P.lam t) (P.r t) (P.l t) :=
  h.entry.spectral (h.entry.finish ht)
theorem lam_pos (ht : t ∈ Icc P.u P.v) : 0 < P.lam t := (h.2.2.2.2.2.2 t ht).1
theorem upper (ht : t ∈ Icc P.u P.v) : P.ν t < P.lam t - γ := (h.2.2.2.2.2.2 t ht).2.1
theorem other (ht : t ∈ Icc P.u P.v) :
    ∀ z : ℂ, (cp (P.A₀ t)).eval z = 0 → z ≠ (P.lam t : ℂ) → z.re < P.ν t - γ :=
  (h.2.2.2.2.2.2 t ht).2.2.1
theorem budget (ht : t ∈ Icc P.u P.v) :
    P.S P.u + (∫ x in P.u..t, P.ν x) < -γ := (h.2.2.2.2.2.2 t ht).2.2.2

theorem weights (hc : χ ≤ γ/2) : P.Budget χ (γ/2) := by
  intro t ht
  linarith only [hc,h.budget ht]

theorem shift (ht : t ∈ Icc P.u P.v) (hn : 1 < n)
    (hc : 0 < C) (hu : ∀ z : ℂ, (cp (P.A₀ t)).eval z = 0 → ‖z‖ ≤ C) :
    Below (P.secondary (2*C) t) (P.ν t - γ) := by
  have hs := h.spectral ht
  obtain ⟨z,hz,he⟩ := hs.1.other hn
  have hx : P.lam t ≤ C := (Complex.re_le_norm (P.lam t:ℂ)).trans (hu _ hs.1.root)
  have hy : -z.re ≤ C := (neg_le_abs _).trans ((Complex.abs_re_le_norm z).trans (hu _ hz))
  exact hs.1.shifted hs.2.1 (mul_pos two_pos hc)
    (by linarith only [hx,hy,h.other ht z hz he]) (h.other ht)

theorem at_complement (ht : t ∈ Icc P.u P.v) (y : Vec n) :
    P.l t (P.complement t y) = 0 := by
  rw [complement,map_sub,map_smul,(h.spectral ht).2.1.2.2,smul_eq_mul,mul_one,sub_self]

theorem on_complement (ht : t ∈ Icc P.u P.v) (y : Vec n) (c : ℝ) :
    P.secondary c t (P.complement t y) = P.A₀ t (P.complement t y) := by
  change P.A₀ t _ - c • P.l t (P.complement t y) • P.r t = _
  rw [h.at_complement ht,zero_smul,smul_zero,sub_zero]

end Admissible

theorem Base.weights (h : Base K D γ) (ha : ∀ i ∈ K, (D i).Admissible γ) :
    Small fun χ => Weight K D χ := by
  filter_upwards [Ioo_mem_nhdsGT (half_pos h.pos)] with χ hc
  exact ⟨hc.1,γ/2,half_pos h.pos,fun i hi => (ha i hi).weights hc.2.le⟩

end Passage
end ReturnLaws
