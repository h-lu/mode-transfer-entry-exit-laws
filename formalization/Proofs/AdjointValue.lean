module

public import Statement
public import Proofs.AdjointIntegral
public import Proofs.UniformTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Extracting the first nonzero incident term from the tested solution -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Adjoint
variable {T : DualSeries n} {j k : ℕ} {B : ℝ → ℝ → Op n}
namespace RowBounds
variable (h : P.RowBounds X δ l T j e C)
theorem extracted (A : P.ValidIntegral X δ T (j+2)) (ht : P.Dual X δ T)
    (hd : P.JetData X δ) (hz : ∀ k < j, P.E X δ k = 0) :
    ∃ C > 0, Small fun e =>
      |P.seriesValue X δ T (j+2) e - P.incidentAt X δ j e| ≤ C*e^(j+1) := by
  have ho := A.control.opened
  have hc : ∀ u ∈ ({0} : Set ℝ), ∀ᶠ z in 𝓝 (u,(0:ℝ)),
      ContDiffAt ℝ ∞ (Function.uncurry (fun _ : ℝ => A.value)) z := by
    intro u _
    filter_upwards [continuousAt_snd.preimage_mem_nhds (ho.mem_nhds A.origin)] with z h
    exact (A.value_cd.contDiffAt (ho.mem_nhds h)).comp z contDiffAt_snd
  obtain ⟨C,hC,hc'⟩ := ((eventually_gt_atTop (0:ℝ)).and (uniform_taylor isCompact_singleton hc j)).exists
  obtain ⟨r,hr,htay⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and hc').exists
  have hr' : ∀ᶠ e in 𝓝[≥] (0:ℝ), e ∈ Icc 0 A.r := Icc_mem_nhdsGE A.radius
  have hh : A.value =ᶠ[𝓝[≥] 0] P.seriesValue X δ T (j+2) :=
    hr'.mono fun _ he => A.value_eq he
  have hv (k) (hk : k ≤ j) : coeff k A.value = P.E X δ k :=
    (right_coeff hh k).trans ((hd.2.2 T ht).2 k (j+2) (by omega))
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT A.radius] with e he he'
  have hx : trunc j (fun i => coeff i A.value) e = P.incidentAt X δ j e := by
    unfold trunc
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp only [hv j le_rfl,incidentAt,smul_eq_mul]
    intro k hk hn
    have hs : k < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hn
    simp only [hv k hs.le,hz _ hs,smul_zero]
  have hu := htay 0 rfl 0 (mem_ball_self hr) e he
  rw [← A.value_eq (Ioo_subset_Icc_self he'),← hx,← Real.norm_eq_abs]
  exact hu

theorem at_section (A : P.ValidIntegral X δ T (j+2)) (ht : P.Dual X δ T)
    (hd : P.JetData X δ) (hz : ∀ k < j, P.E X δ k = 0)
    (hl : P.Short X l) (hc : ContinuousOn P.lam (P.early l)) (hm : 0 < M) (hC : 0 < C) :
    ∃ L > 0, Small fun e => P.RowBounds X δ l T j e C →
      P.EntryIVP X δ e (P.layer X δ e) →
      (∀ t ∈ Icc 0 (l/e),
        ‖Real.exp (-P.S (P.a+e*t)/e) • (P.layer X δ e).2 t‖ ≤ M) →
      |test P X δ T j e (l/e) - P.incidentAt X δ j e| ≤ L * e^(j+1) := by
  obtain ⟨N,hN,hb⟩ := extracted A ht hd hz
  have hp := cost_pos hC hl.pos hm
  refine ⟨cost C l M + 1 + N,by positivity,?_⟩
  filter_upwards [near_full A hl.pos,hb] with e he hh h hy hw
  rw [add_mul,add_mul,one_mul]
  exact (abs_sub_le _ (P.seriesValue X δ T (j+2) e) _).trans (add_le_add
    ((abs_sub_le _ (subtotal P X δ l T j e) _).trans
      (add_le_add (h.integrated hl hy hc hm he.1 hw) he.2)) hh)

end RowBounds
end Passage
end ReturnLaws
