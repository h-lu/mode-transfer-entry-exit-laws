module

public import Statement
public import Proofs.ReturnRay

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical tracking up to any section below the terminal amplitude threshold -/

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

def followCost (M : ℝ) := Tracking.cap (charge M)

theorem charge_large (hm : 1 ≤ M) : 4*M ≤ charge M := by
  unfold charge; nlinarith

theorem charge_ge (hm : 1 ≤ M) : M ≤ charge M :=
  le_trans (by linarith) (charge_large hm)

theorem follow_pos (hm : 1 ≤ M) : 0 < followCost M := by
  have hp : 0 < charge M := one_pos.trans_le (hm.trans (charge_ge hm))
  unfold followCost Tracking.cap Tracking.steep
  positivity

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

omit h in
theorem domain (hb : b ∈ Icc (D i).u (D i).v) : Icc (D i).u b ⊆ Icc (D i).u (D i).v :=
  Icc_subset_Icc_right hb.2

theorem below (hb : b ∈ Icc (D i).u (D i).v) (hw : Ω b ≤ r) (ht : t ∈ Icc (D i).u b) : Ω t ≤ r :=
  ((h.ramp.increasing z).monotoneOn (domain hb ht) hb ht.2).trans hw

theorem setup (hb : b ∈ Icc (D i).u (D i).v) (hw : Ω b ≤ r) :
    Tracking.Setup (D i).u b e (charge M) Ω ((D i).A X δ e) (R.adjusted i δ e χ z σ Y)
      (fun t => σ • (D i).r t) (W - (Z₀).1) := by
  have hn := charge_ge h.field.size
  have hs := domain hb
  have hv (t) (ht : t ∈ Icc (D i).u b) := h.place (hs ht) (h.below hb hw ht)
  have ha := h.side
  have he := h.step.1
  have hp := h.pos
  have hr : ContinuousOn (D i).r (Icc (D i).u (D i).v) := fun t ht =>
    (ha.entry.vec.at_point (ha.entry.finish ht)).continuousAt.continuousWithinAt
  have hl := h.ramp.growth hb (hw.trans h.branch.width) hn
  refine ⟨hl,h.linear.mono hs,?_,((continuousOn_const (c := σ)).smul hr).mono hs,
    (h.actual.slow_cont.sub h.mixed.slow_cont).mono hs,
    sub_eq_zero.mpr h.initial,?_,?_,?_,?_⟩
  · have hc : ContinuousOn (fun t => R.bend (α₀ t,σ*Ω t)) (Icc (D i).u b) := by
      intro t ht
      obtain ⟨_,_,hd⟩ := h.bend_derivative (hs ht) (h.below hb hw ht)
      exact (hd.mono hs).continuousWithinAt
    exact ((h.actual.fast_cont.sub h.mixed.fast_cont).mono hs).sub hc
  · rw [adjusted,h.fast,sub_right_comm,sub_self,zero_sub,norm_neg]
    have ht := hv _ (left_mem_Icc.mpr hb.1)
    have hu := h.branch.size_bend ht
    rw [← sq_abs,h.orient,sq,← mul_assoc] at hu
    have hq := wave_pos (D i) δ e z (D i).u
    have h₀ := h.start.trans (by nlinarith [h.step.1,h.step.2] : e^2 ≤ e)
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul hn h₀ hq.le (hp.trans_le hn).le) hq.le)
  · intro s hu t ht
    have hm : t ∈ Icc s (D i).v := ⟨ht.1,ht.2.trans hb.2⟩
    exact (h.propagate.kernel z _ (hs hu) _ hm).trans
      (mul_le_mul_of_nonneg_right hn (wave_pos ..).le)
  · intro t ht
    have hv := h.propagate.leading z t (hs ht)
    rw [smul_comm (Ω (D i).u) σ,map_smul,smul_comm (Ω t) σ,← smul_sub,
      norm_smul,Real.norm_eq_abs,h.sign,one_mul]
    exact hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn he.le)
      (wave_pos ..).le)
  intro t ht B hB hε hy hw'
  obtain ⟨v,u,h₁,h₂,h₃,h₄⟩ := h.driven (hs ht) (h.below hb hw ht) hB hε hy hw'
  exact ⟨v,u,h₁.mono hs,h₂.mono hs,h₃,h₄.trans
    (mul_le_mul_of_nonneg_right (charge_large h.field.size) (wave_pos ..).le)⟩

theorem close (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (he : e*followCost M ≤ 1) :
    ‖Y t - (Z₀).2 t - R.beam (α₀ t,σ*Ω t)‖ ≤ e*followCost M*Ω t ∧
    ‖W t - (Z₀).1 t‖ ≤ e*followCost M*Ω t := by
  have hh := (h.setup ht hw).estimate (right_mem_Icc.mpr ht.1) he
  obtain ⟨hy,hs⟩ := max_le_iff.mp hh
  refine ⟨?_,hs⟩
  rw [beam_eq,← sub_sub,sub_right_comm,show (α₀ t).2.2 = (D i).r t by rfl,
    mul_comm σ,← smul_smul,mul_comm (Ω t) σ]
  exact hy

theorem fast_close (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (he : e*followCost M ≤ 1) :
    ‖Y t - R.beam (α₀ t,σ*Ω t)‖ ≤ e*followCost M*Ω t + e^2 := by
  rw [← sub_add_cancel (Y t - R.beam (α₀ t,σ*Ω t)) ((Z₀).2 t),sub_right_comm]
  exact (norm_add_le ..).trans (add_le_add (h.close ht hw he).1 (h.near _ ht).2.2)

theorem fast_bound (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (he : e*followCost M ≤ 1) :
    ‖Y t‖ ≤ 3*Ω t + e^2 := by
  have h₁ := h.fast_close ht hw he
  have h₂ := h.branch.size_beam (h.place ht hw)
  rw [h.orient] at h₂
  apply (norm_le_norm_sub_add _ (R.beam (α₀ t,σ*Ω t))).trans
  linarith only [h₁,h₂,mul_le_of_le_one_left (wave_pos (D i) δ e z t).le he]

theorem slow_bound (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) (he : e*followCost M ≤ 1) :
    ‖W t - (D i).w₀‖ ≤ (followCost M+M)*e := by
  have he' := h.step.1
  have hh := follow_pos h.field.size
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((Z₀).1 t) _).trans
  exact (add_le_add ((h.close ht hw he).2.trans (mul_le_of_le_one_right
    (by positivity) (hw.trans h.branch.width))) (h.near _ ht).1).trans_eq (by ring)

end Ray
end Plant
end Passage
end ReturnLaws
