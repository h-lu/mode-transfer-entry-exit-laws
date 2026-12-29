module

public import Statement
public import Proofs.FrozenCell
public import Proofs.FrozenPartition

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A central bound independent of all interior eigenvalue gaps -/

set_option synthInstance.maxHeartbeats 180000
namespace Frozen
variable {n j : ℕ} {A : Op n} {z : ℂ} {Z : Multiset ℂ}
    {s t a b d η K L M H C R X Y F G l δ α σ : ℝ}
variable {m : ℕ} {p : ℝ → ℝ} {y r : ℝ → Vec n} {v w : ℝ → Vec m}
    {B D : ℝ → Op m} {e u P : ℝ}
open ReturnLaws.Graded
variable {T : ℝ → Op n}

def Control (n m : ℕ) (M G C η : ℝ) :=
  let d := allowance n η
  ∀ (T : ℝ → Op n) (B D : ℝ → Op m) (y r : ℝ → Vec n) (v w : ℝ → Vec m)
      (a b e : ℝ), a ≤ b → System T B D y r v w a b η e d M G C →
    Real.exp (-d*(b-a)/η)*size y v b ≤ 1/η * size y v a

theorem Constants.control (hc : Constants n M G K H C) (m : ℕ) :
    Small fun η => Control n m M G C η := by
  have ht := hc.force
  have hp := factor_large hc.lower
  have hk := hc.large
  have hd := allowance_limit n
  have hh := hd.const_mul H
  rw [mul_zero] at hh
  filter_upwards [self_mem_nhdsWithin,logScale_tendsto.eventually (eventually_gt_atTop 0),
    logScale_tendsto.eventually (eventually_ge_atTop (factor G*K^(n-1))),
    hh.eventually (gt_mem_nhds zero_lt_one),hd.eventually (gt_mem_nhds zero_lt_one)]
    with η he hl hcost hσ hu
  intro T B D y r v w a b e hab h
  have hf := price (n := n) (K := K) (P := factor G) he hl rfl hu.le hcost
  refine discounted hab he hl rfl (fun t _ => size_nonneg y v t) ?_
  intro s hs t ht hst
  have h₀ := h.sub (Icc_subset_Icc hs.1 ht.2)
  exact (h₀.cell hc he (allowance_pos n he hl) hu.le hσ.le ht.1 hst).trans
    (mul_le_mul_of_nonneg_right hf (size_nonneg _ _ _))

theorem control (hn : 0 < n) (m : ℕ) (hm : 1 ≤ M) (hg : 1 ≤ G) :
    ∀ᶠ C : ℝ in atTop, Small fun η => Control n m M G (C-1) η := by
  have ht : Tendsto (fun c : ℝ => c-1) atTop atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    filter_upwards [eventually_ge_atTop (r+1)] with c hc
    linarith only [hc]
  filter_upwards [ht.eventually (constants hn hm hg)] with C hc
  obtain ⟨K,H,h⟩ := hc
  exact h.control m

end Frozen
end ReturnLaws
