module

public import Statement
public import Proofs.ReturnRoot
public import Proofs.ReturnCourse

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Inclusive exclusion inside the physical tube -/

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

theorem _root_.ReturnLaws.Passage.Excludes.restrict (h : P.Excludes δ e b) (ht : t ∈ Icc P.a b) :
    P.Excludes δ e t := by
  obtain ⟨Y,⟨hw,hy,ht₀,hs,hm,hk,T,hT,hp⟩,hi,hl⟩ := h
  have hh : Icc P.a t ⊆ Icc P.a b := Icc_subset_Icc_right ht.2
  refine ⟨Y,⟨hw,hy,ht₀,fun _ hx => hs _ (hh hx),hm.mono hh,fun _ hx => hk _ (hh hx),
    T,fun _ hx => hT _ (hh hx),?_⟩,hi,fun _ hx => hl _ ⟨hx.1,hx.2.trans ht.2⟩⟩
  intro u hu
  have he := hp u ⟨hu.1,hu.2.trans (hm.monotoneOn ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2)⟩
  refine ⟨⟨he.1.1,?_⟩,he.2⟩
  exact (hm.le_iff_le he.1 ht).mp (he.2.1.trans_le hu.2)

structure Room (r M δ e ρ : ℝ) : Prop where
  pos : 0 < δ
  tube : δ < ρ
  radius : 4*δ < r
  tiny : 8*e^2 < δ
  narrow : e < 1
  paid : e*followCost M ≤ 1
  edge : (followCost M+1)*e < δ/4
  motion : (followCost M+M)*e < ρ

theorem room (M : ℝ) (hd : 0 < δ) (ht : δ < ρ) (hr : 4*δ < r) :
    Small fun e => Room r M δ e ρ := by
  filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1),ScaleLimit.mul_small 8 hd,
    ScaleLimit.mul_small (followCost M) one_pos,ScaleLimit.mul_small (followCost M+1)
    (by positivity : 0 < δ/4),ScaleLimit.mul_small (followCost M+M) (hd.trans ht)]
    with e he h₀ h₁ h₂ h₃
  exact ⟨hd,ht,hr,by nlinarith [he.1,he.2],he.2,(mul_comm ..).trans_le h₁.le,h₂,h₃⟩

namespace Ray
variable (h : R.Ray X i r M δ e χ z σ W Y)
include h

theorem nearby (hd : Room r M δ e ρ) (ht : t ∈ Icc (D i).u (D i).v)
    (hw : Ω t ≤ r) (hy : ‖Y t‖ ≤ δ) : (W t,Y t) ∈ (D i).nearby ρ :=
  ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact (h.slow_bound ht hw hd.paid).trans_lt hd.motion),
    mem_ball_zero_iff.mpr (hy.trans_lt hd.tube)⟩

theorem inside (hd : Room r M δ e ρ) (ht : t ∈ Icc (D i).u (D i).v)
    (hw : Ω t ≤ δ/4) : ‖Y t‖ < δ := by
  have hh : Ω t ≤ r := by linarith [hd.pos,hd.radius]
  exact (h.fast_bound ht hh hd.paid).trans_lt (by linarith only [hw,hd.tiny,hd.pos])

theorem fast_error (hd : Room r M δ e ρ) (ht : t ∈ Icc (D i).u (D i).v) (hw : Ω t ≤ r) :
    ‖Y t - R.beam (α₀ t,σ*Ω t)‖ ≤ (followCost M+1)*e := by
  have h₁ := h.step.1
  have h₂ := follow_pos h.field.size
  apply (h.fast_close ht hw hd.paid).trans
  linarith only [mul_le_of_le_one_right (by positivity : 0 ≤ e*followCost M) (hw.trans h.branch.width),
    pow_two e,mul_le_of_le_one_right h₁.le hd.narrow.le]

end Ray
namespace Gauge.Walk
variable {l : ℝ} (F : H.Walk (Stop.reflect X H.r)) (Z : R.Forward id)

theorem Course.exclude {Z : R.Forward id} (hc : Course Z X i r M δ e χ)
    (hi : i ∈ K) (hd : Room r M δ e ρ) (hb : b ∈ Icc (D i).u (D i).v)
    (hw : (D i).amp δ e χ ≠ 0 → (D i).wave δ e (costReal e ((D i).amp δ e χ)) b ≤ δ/4) :
    (D i).Excludes δ e b := by
  by_cases ha : (D i).amp δ e χ = 0
  · exact (hc.zero ha).restrict ((R.base.entry _ hi).finish hb).1
  have h := hc.ray ha
  have hr := (hw ha).trans (by linarith only [hd.radius,hd.pos] : δ/4 ≤ r)
  have hs (t) (ht : t ∈ Icc (D i).u b) := h.inside hd (Ray.domain hb ht)
    (((h.ramp.increasing _).monotoneOn (Ray.domain hb ht) hb ht.2).trans (hw ha))
  exact hc.entry.excludes hi hb
    (fun _ ht => h.nearby hd (Ray.domain hb ht) (h.below hb hr ht) (hs _ ht).le) hs

end Gauge.Walk
end Plant
end Passage
end ReturnLaws
