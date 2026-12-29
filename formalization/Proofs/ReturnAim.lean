module

public import Statement
public import Proofs.ReturnOutward
public import Proofs.ReturnTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A common exit estimate for exact and perturbed logarithmic roots -/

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

local notation "β₀" => (fun t => R.beam (α₀ t,σ*Ω t))
local notation "V₀" => (fun t => R.values i 0 t (Passage.w₀ (D i)) (β₀ t))
local notation "V₁" => (fun t => R.values i e t (W t) (Y t))

local notation "ℓ" => (Plant.level R r δ σ (α₀ s))

structure Aim (R : Plant K D γ ρ) (X : ℝ → ℝ) (i : Vec q) (r M δ e χ z σ : ℝ)
    (W : ℝ → Vec d) (Y : ℝ → Vec n) (p x s : ℝ) : Prop extends
    R.Contact X i r M δ e χ z σ W Y p x where
  target : s ∈ Icc (D i).u (D i).v
  error : |(D i).pivot δ e s - z| ≤ e

def reach (M δ : ℝ) := M * (|Real.log (δ/4)|+1)
def spread (M δ : ℝ) := followCost M + 1 + M * (M * reach M δ)

theorem reach_pos (hm : 0 < M) (δ : ℝ) : 0 < reach M δ := by unfold reach; positivity
theorem spread_pos (hm : 1 ≤ M) (δ : ℝ) : 0 < spread M δ := by
  have := follow_pos hm
  have := reach_pos (one_pos.trans_le hm) δ
  unfold spread
  positivity

namespace Aim
variable (h : R.Aim X i r M δ e χ z σ W Y p x s)
include h

theorem hit : R.Hit r M δ i s σ :=
  ⟨h.ray.branch.size,h.room.pos,h.frozen.tiny,h.ray.mem,h.target,h.ray.sign⟩

theorem location : |x-s| ≤ reach M δ*e := by
  have he := h.ray.step.1
  have hd := h.room.pos
  have ha : |Real.log (Ω x)| ≤ |Real.log (δ/4)| := by
    have hh := Real.log_le_log (by positivity : 0 < δ/4) h.lower
    have hu := Real.log_nonpos (wave_pos ..).le (h.amplitude.trans h.ray.branch.width)
    rw [abs_of_nonpos hu,abs_of_nonpos (hh.trans hu)]
    exact neg_le_neg hh
  apply (h.ray.ramp.inverse h.target h.range).trans
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ z _) h.ray.pos.le).trans
  rw [wave_log _ _ _ _ he,abs_sub_comm z,abs_mul,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha he.le) h.error)
    h.ray.pos.le).trans_eq (by unfold reach; ring)

theorem sites : ‖α₀ x - α₀ s‖ ≤ M * reach M δ * e :=
  (h.ray.geometry.axis.dist h.range h.target).trans
    ((mul_le_mul_of_nonneg_left h.location h.ray.pos.le).trans_eq (mul_assoc ..).symm)

theorem place (ht : t ∈ Icc (0:ℝ) r) : (α₀ s,σ*t) ∈ window K D r :=
  ⟨h.hit.mem,abs_le.mp (by rw [abs_mul,h.ray.sign,one_mul,abs_of_nonneg ht.1]; exact ht.2)⟩

theorem radial_error :
    ‖Y x - R.beam (α₀ s,σ*Ω x)‖ ≤ spread M δ*e := by
  have hv := h.ray.branch.beam.lip _ (h.ray.place h.range h.amplitude) _
    (h.place ⟨(wave_pos ..).le,h.amplitude⟩)
  rw [← dist_eq_norm (α₀ x,σ*Ω x),Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm] at hv
  apply (norm_sub_le_norm_sub_add_norm_sub _ (β₀ x) _).trans
  exact (add_le_add (h.ray.fast_error h.room h.range h.amplitude)
    (hv.trans (mul_le_mul_of_nonneg_left h.sites h.ray.pos.le))).trans_eq
      (by unfold spread; ring)

theorem level_error : |Ω x-ℓ| ≤ 2*spread M δ*e := by
  have hi := h.ray.branch.increasing h.hit.mem h.ray.sign
  have hw : Ω x ∈ Icc (0:ℝ) r := ⟨(wave_pos ..).le,h.amplitude⟩
  have hh := hi.inverse hw (Ioo_subset_Icc_self h.hit.root.1)
  rw [h.hit.root.2,R.radialTest_norm h.ray.sign _ hw.1,abs_sub_comm _ δ] at hh
  have h₁ := (abs_norm_sub_norm_le ..).trans h.radial_error
  rw [h.localHit.2.1] at h₁
  exact hh.trans ((mul_le_mul_of_nonneg_left h₁ two_pos.le).trans_eq (mul_assoc ..).symm)

theorem level_lower : δ/4 ≤ ℓ := by
  have hh := h.ray.branch.size_beam (h.place (Ioo_subset_Icc_self h.hit.root.1))
  rw [abs_mul,h.ray.sign,one_mul,abs_of_pos h.hit.root.1.1,
    ← R.radialTest_norm h.ray.sign _ h.hit.root.1.1.le,h.hit.root.2] at hh
  linarith only [hh,h.room.pos]

theorem at_level :
    ((D i).out δ s σ).1 ((D i).out δ s σ).2 = R.beam (α₀ s,σ*ℓ) := by
  rw [h.hit.chosen.1,h.hit.chosen.2 (mem_Iic.mpr le_rfl),lane,h.hit.finish]

theorem log_level : (D i).lam s*((D i).out δ s σ).2 = Real.log ℓ := by
  rw [h.hit.chosen.1,← h.hit.finish,Real.log_exp]

theorem fast :
    ‖Y x - ((D i).out δ s σ).1 ((D i).out δ s σ).2‖ ≤ (1+2*M)*spread M δ*e := by
  have hw : Ω x ∈ Icc (0:ℝ) r := ⟨(wave_pos ..).le,h.amplitude⟩
  have hv := h.ray.branch.beam.lip _ (h.place hw) _ (h.place (Ioo_subset_Icc_self h.hit.root.1))
  rw [← dist_eq_norm (α₀ s,σ*Ω x),Prod.dist_eq,dist_self,max_eq_right dist_nonneg,Real.dist_eq,
    ← mul_sub,abs_mul,h.ray.sign,one_mul] at hv
  rw [h.at_level]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (R.beam (α₀ s,σ*Ω x)) _).trans
  exact (add_le_add h.radial_error
    (hv.trans (mul_le_mul_of_nonneg_left h.level_error h.ray.pos.le))).trans_eq (by ring)

end Aim
end Plant
end Passage
end ReturnLaws
