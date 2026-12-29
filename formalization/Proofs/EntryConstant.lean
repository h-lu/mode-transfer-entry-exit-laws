module

public import Statement
public import Proofs.EntrySeries
public import Proofs.EntryFrozen

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The constant coefficient is the signed incident limit -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

theorem rem_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (ht : 0 ≤ t) :
    F.rem i δ t = Real.exp (-(D i).lam (D i).a*t) • (D i).remainder X δ 0 t := by
  have hu : F.endpoint δ i t 0 = (center D i,0) := by
    simp [endpoint,location,loc,Stop.pos_arg X le_rfl,hx.zero,F.zero_terminal hi hδ,
      center,point]
  rw [← F.correction_eq_remainder hi hδ hx (left_mem_Icc.mpr H.radius.le) ht,
    correction,hu,R.matrix_zero hi]
  rfl

theorem constant_integrand (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (h₁ : T.row 0 (D i).a = (D i).l (D i).a)
    (h₂ : T.α 0 (D i).a = (D i).lam (D i).a) (ht : 0 ≤ t) :
    (D i).integrand X δ T 0 0 t = (D i).l (D i).a (F.rem i δ t) := by
  rw [F.rem_eq hi hδ hx ht,map_smul,smul_eq_mul]
  simp [integrand,trunc,hx.zero,h₁,h₂,intervalIntegral.integral_const,mul_comm]

include F in
theorem constant_value (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hd : (D i).Dual X δ T) :
    (D i).seriesValue X δ T 0 0 = (D i).incident δ := by
  obtain ⟨_,hu,_,_,hd⟩ := hd
  obtain ⟨h₁,h₂,_⟩ := (hd 0).2.2 _ (left_mem_Icc.mpr (le_add_of_nonneg_right hu.le))
  have hz : Stop.reflect X H.r 0 = 0 := (Stop.pos_arg X le_rfl).trans hx.zero
  obtain ⟨L,_,M,_,hm⟩ := H.modes
  have hs := F.signal hi hδ hz
  have hr := hs.row_integral (hm _ hi)
  have he : Layer.amplitude ((D i).l (D i).a) (Layer.leading ((D i).lam (D i).a)
      (F.Y i δ 0)) = (D i).incident δ := by
    apply tendsto_nhds_unique _ (F.incident hi hδ hz (hm _ hi)).1
    apply hr.1.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [Layer.leading,map_smul,smul_eq_mul,F.frozen_eq hi hδ hz ht]
  have ht : (∫ t in Ici (0:ℝ), (D i).integrand X δ T 0 0 t) =
      ∫ t in Ici (0:ℝ), (D i).l (D i).a (F.rem i δ t) :=
    setIntegral_congr_fun measurableSet_Ici (fun _ hu => F.constant_integrand hi hδ hx h₁ h₂ hu)
  rw [seriesValue,ht,hr.2 0 le_rfl,he,hs.init]
  simp [trunc,h₁]

end Walk

theorem incident_coeff (H : R.Gauge) (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    (D i).E X δ 0 = (D i).incident δ := by
  obtain ⟨F⟩ := H.walk hx
  rw [E,coeff_zero]
  exact F.constant_value hi hδ hx (F.germ hi hδ hx).valid

end Gauge
end Plant
end Passage
end ReturnLaws
