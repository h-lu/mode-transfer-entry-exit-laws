module

public import Statement
public import Proofs.ParamEvolution
public import Proofs.TripleGauge

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace ReturnLaws


/-! ## Dependence on the offset, including the normalized testing column -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

def offsets : Set ℝ := Icc (-(1/4)) (1/4)

theorem mem_offsets : d ∈ offsets ↔ |d| ≤ 1/4 := abs_le.symm

theorem continuous_system (B : Op 3) (e : ℝ) :
    Continuous (fun z : ℝ × ℝ => (system B z.1).A e z.2) := by
  change Continuous (fun z : ℝ × ℝ =>
    (∑ i : Fin 3, (system B z.1).rate i z.2 • (system B 0).pr i) + 0 + e • B)
  apply Continuous.add _ continuous_const
  apply Continuous.add _ continuous_const
  apply continuous_finsetSum
  intro i _
  apply Continuous.fun_smul _ continuous_const
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,rate₀,rate₁,rate₂] <;> fun_prop

theorem continuous_A (B : Op 3) (d e : ℝ) : Continuous ((system B d).A e) := by
  change Continuous (fun x =>
    (∑ i : Fin 3, (system B d).rate i x • (system B d).pr i) + 0 + e • B)
  exact ((continuous_finsetSum _ (fun i _ => ((rate_smooth B d i 0).continuous.fun_smul continuous_const))).add continuous_const).add continuous_const

theorem continuous_top (B : Op 3) :
    Continuous (fun z : ℝ × ℝ => (system B z.1).topRate z.2) := by
  simp_rw [top_eq]
  fun_prop

theorem continuous_action (x : ℝ) : Continuous (fun d => S d x) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun d t => (system 0 d).topRate t) (continuous_top 0) continuous_const

set_option synthInstance.maxHeartbeats 160000 in
theorem continuous_V (B : Op 3) (e : ℝ) (hs : s ≤ v) :
    ContinuousOn (fun d => (system B d).V e v s) offsets := by
  have cf := (continuous_system B e).continuousOn (s := offsets ×ˢ Icc s v)
  have hp := param_evol (F := fun d => (system B d).A e) (ε := fun _ => e)
    (left_mem_Icc.mpr hs) (show IsCompact offsets from isCompact_Icc)
    ((continuousOn_const (c := 1/e)).fun_smul cf)
  have hi : Continuous (fun d => ∫ t in s..v, (system B d).topRate t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun d t => (system B d).topRate t) (continuous_top B) continuous_const
  have hc := hp.comp (f := fun d => (d,v))
    (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    (show MapsTo (fun d => (d,v)) offsets (offsets ×ˢ Icc s v) from
      fun _ hd => ⟨hd,right_mem_Icc.mpr hs⟩)
  change ContinuousOn (fun d => evol ((system B d).A e) e v s) offsets at hc
  unfold Blocks.V normEvol
  exact ((hi.neg.div_const e).rexp.continuousOn).fun_smul hc

theorem continuous_D (B : Op 3) (e : ℝ) (hv : b 0 < v) :
    ContinuousOn (D B v e) offsets :=
  (observe 2 input).continuous.comp_continuousOn (continuous_V B e (entry_lt hv).le)

theorem continuous_den (B : Op 3) (e : ℝ) (hv : b 0 < v) :
    ContinuousOn (den B v e) offsets :=
  (observe 2 output).continuous.comp_continuousOn (continuous_V B e (terminal_lt hv).le)

theorem continuous_amp (B : Op 3) (δ e : ℝ) (hv : b 0 < v)
    (h : ∀ d ∈ offsets, den B v e d ≠ 0) :
    ContinuousOn (amp B v δ e) offsets :=
  ((continuousOn_const (c := δ)).fun_mul (continuous_D B e hv)).div (continuous_den B e hv) h

end Triple
end ReturnLaws
