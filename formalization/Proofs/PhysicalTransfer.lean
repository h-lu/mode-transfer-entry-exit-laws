module

public import Statement
public import Proofs.PhysicalJoin

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Locality of the evolution series and signed normalization of one transfer -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric
variable {q n d : ℕ} {P : Passage n d 1} {K : Set (Vec q)} {D : Vec q → Passage n d 1}
  {i : Vec q} {x t a b u v e δ ρ γ C L r η σ M β ν ξ : ℝ}
  {X f : ℝ → ℝ} {χ ζ c N U z μ : ℝ} {j k : ℕ}

theorem evol_local {A B : ℝ → Op n} (h : EqOn A B (Icc u v)) (hu : u ≤ v) (e : ℝ) :
    evol A e v u = evol B e v u := by
  have hh (j : ℕ) : EqOn (picard A e u j) (picard B e u j) (Icc u v) := by
    induction j with
    | zero => exact fun _ _ => rfl
    | succ j ih =>
      intro x hx
      rw [picard,picard]
      congr 1
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hx.1]
      intro t ht
      have ht' := Icc_subset_Icc_right hx.2 ht
      simp only [h ht',ih ht']
  exact tsum_congr fun j => hh j (right_mem_Icc.mpr hu)

theorem retune_factor {B : ℝ → Op n} (hp : P.EntrySide γ) (hv : P.Rate e η)
    (hf : IntervalIntegrable f volume (P.left onlyCut) (P.right onlyCut))
    (h : EqOn B (P.A X δ e) (Icc (P.left onlyCut) (P.right onlyCut))) :
    P.factor X δ e onlyCut = P.retune f e
      (P.l (P.right onlyCut) (normEvol B f e (P.right onlyCut) (P.left onlyCut)
        (P.r (P.left onlyCut)))) := by
  have hu := (hp.cuts onlyCut).2.1.le
  have ha := (hp.left onlyCut).1
  have hb := (hp.right onlyCut).1
  have he : P.cutShift f - P.cutShift (P.rate e) =
      (∫ x in P.left onlyCut..P.right onlyCut, f x) -
        ∫ x in P.left onlyCut..P.right onlyCut, P.rate e x := by
    rw [cutShift,cutShift,intervalIntegral.integral_sub hf (hv.lam_section ha hb),
      intervalIntegral.integral_sub (hv.section_integral ha hb) (hv.lam_section ha hb)]
    ring
  rw [factor,V,rate_change _ _ f,smul_apply,map_smul,smul_eq_mul,retune,he,mul_comm]
  rw [normEvol,normEvol,evol_local h hu]

end Passage
end ReturnLaws
