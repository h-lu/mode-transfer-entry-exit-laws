module

public import Statement
public import Proofs.AbscissaBound
public import Proofs.RankShift

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Stable kernel for the past histories of the contact equations -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}

def semi (B : Op n) (t : ℝ) := NormedSpace.exp (t • B)

theorem semi_deriv (B : Op n) (t : ℝ) : HasDerivAt (semi B) (B * semi B t) t :=
  hasDerivAt_exp_smul_const' B t

theorem semi_cont (B : Op n) : Continuous (semi B) :=
  continuous_iff_continuousAt.mpr fun t => (semi_deriv B t).continuousAt

@[simp] theorem semi_zero (B : Op n) : semi B 0 = 1 := by
  rw [semi,show (0:ℝ) • B = 0 by ext z; simp,NormedSpace.exp_zero]

private theorem exp_sum {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (x : E) (s t : ℝ) : NormedSpace.exp ((s+t) • x) =
      NormedSpace.exp (s • x) * NormedSpace.exp (t • x) := by
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl x).smul_left s).smul_right t) <;>
      rw [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] <;> exact edist_lt_top _ _

theorem semi_add (B : Op n) (s t : ℝ) : semi B (s+t) = semi B s * semi B t := exp_sum B s t

open Lyapunov in
theorem stable_decay (h : Below B 0) :
    ∃ K ≥ 1, ∃ σ > 0, ∀ t ≥ 0, ‖semi B t‖ ≤ K * Real.exp (-σ*t) := by
  obtain ⟨K,hK,hc⟩ := compact_frozen (B := fun _ : ℝ => B)
    (isCompact_singleton (x := (0:ℝ))) continuousOn_const (fun _ _ => h)
  have hp := one_pos.trans_le hK
  refine ⟨K,hK,2*decay K,mul_pos (by norm_num) (decay_pos hp),?_⟩
  intro t ht
  obtain ⟨e,_,he,hh⟩ := (hc 0 (mem_singleton _) 0 1).ready.exists
  have hm : Ready (fun _ => B) 0 (e*t) e K := ⟨hc 0 (mem_singleton _) _ _,he,hh⟩
  have ht' := mul_nonneg he.le ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let f := fun u => semi B (u/e) z
  have hf : Forced (fun _ => B) 0 (e*t) e K 1 f (fun _ => 0) := by
    intro u _
    refine ⟨0,?_,by rw [norm_zero]; positivity⟩
    have h' := ((semi_deriv B (u/e)).scomp u
      ((hasDerivAt_id' u).div_const e)).clm_apply (hasDerivAt_const u z)
    simpa only [Function.comp_def,smul_apply,f,mul_apply_eq_comp,map_zero,add_zero]
      using h'.hasDerivWithinAt (s := Icc 0 (e*t))
  have hh' := hm.estimate abs_one hf (Envelope.const hp (le_refl 0))
    (left_mem_Icc.mpr ht') (right_mem_Icc.mpr ht') (by simpa)
  have hq : -(2*decay K)*(1*(e*t-0))/e = -(2*decay K)*t := by field_simp; ring
  simp only [fade,hq,mul_zero,add_zero,f,zero_div,semi_zero,one_apply_eq_self,
    mul_div_cancel_left₀ t he.ne'] at hh'
  rw [mul_right_comm]
  exact hh'


structure Split (n : ℕ) where
  A : Op n
  v : Vec n
  w : Row n
  simple : Leader A 0 0
  line : UnitLine A 0 v w

namespace Split
variable (H : Split n)

def P : Op n := outer H.v H.w
def Q : Op n := 1 - H.P
def block : Op n := H.A - H.P
def kernel (t : ℝ) := semi H.block t * H.Q

@[simp] theorem Av : H.A H.v = 0 := by simpa using H.line.1.1
@[simp] theorem wA (z) : H.w (H.A z) = 0 := by
  have hh : H.w (H.A z) = (0:ℝ) * H.w z := DFunLike.congr_fun H.line.1.2.1 z
  rwa [zero_mul] at hh
@[simp] theorem wv : H.w H.v = 1 := H.line.1.2.2
@[simp] theorem vnorm : ‖H.v‖ = 1 := H.line.2

theorem project (z) : H.P z = H.w z • H.v := rfl
theorem remove (z) : H.Q z = z - H.w z • H.v := rfl
theorem stable : Below H.block 0 := by
  have hh := H.simple.damped H.line.1
  rw [damp,show (0:ℝ) • (1:Op n) = 0 by ext; simp,sub_zero] at hh
  exact hh

theorem kernel_add (s t : ℝ) : H.kernel (s+t) = semi H.block s * H.kernel t := by
  rw [kernel,kernel,semi_add,mul_assoc]

theorem kernel_cont : Continuous H.kernel := (semi_cont H.block).mul continuous_const

@[simp] theorem kernel_zero : H.kernel 0 = H.Q := by rw [kernel,semi_zero,one_mul]

theorem kernel_zero_w (t) (z) : H.w (H.kernel t z) = 0 := by
  have hp : Commute H.Q (t • H.block) := by
    change H.Q * (t • H.block) = (t • H.block) * H.Q
    rw [op_mul_smul,op_smul_mul]
    congr 1
    ext y
    simp [mul_apply_eq_comp,remove,block,project]
  rw [kernel,semi,← hp.exp_right.eq,mul_apply_eq_comp,remove,map_sub,map_smul,H.wv,
    smul_eq_mul,mul_one,sub_self]

theorem decay :
    ∃ C > 0, ∃ σ > 0, ∀ t ≥ 0, ‖H.kernel t‖ ≤ C*Real.exp (-σ*t) := by
  obtain ⟨K,hK,σ,hσ,hh⟩ := stable_decay H.stable
  have hp := one_pos.trans_le hK
  refine ⟨K*(1+‖H.Q‖),by positivity,σ,hσ,fun t ht => ?_⟩
  rw [mul_right_comm]
  exact (norm_mul_le _ _).trans (mul_le_mul (hh _ ht)
    (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (by positivity))

end Split
end Perron
end ReturnLaws
