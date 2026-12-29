module

public import Statement
public import Proofs.FrequencyStable
public import Proofs.FrequencyIncident

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Matching the two columns at the finite entrance -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1
variable {Z : ℂ → Planes} {p q : ℂ}

def step (ν : ℝ) : ℂ := 2 - I*ν

theorem step_norm (hv : ν ∈ band) : ‖step ν‖ ≤ 8 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hv.1]
  norm_num
  linarith [hv.2]

theorem step_ne (ν : ℝ) : step ν ≠ 0 := by
  intro h
  have := congrArg re h
  norm_num [step] at this

theorem step_end (ν : ℝ) : I*ν+-4+step ν = -2 := by unfold step; ring

theorem left_zone (hv : ν ∈ band) : I*ν+-4 ∈ zone := by
  simpa using negative_zone hv (t := 1) (by constructor <;> norm_num)

theorem entrance_zone : (-2:ℂ) ∈ zone := by
  simpa using zone_real (x := -2) (by constructor <;> norm_num)

theorem step_zone (hv : ν ∈ band) (ht : t ∈ J) : I*ν+-4+t*step ν ∈ zone := by
  rw [show step ν = -2-(I*ν+-4) by unfold step; ring]
  exact zone_path (left_zone hv) entrance_zone ht

theorem step_rate (ν : ℝ) (ht : t ∈ J) : (step ν * (-4+t*step ν)).re ≤ -1 := by
  simp [step]
  nlinarith [ht.2,mul_nonneg ht.1 (sq_nonneg ν)]

theorem Column.stable (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (I*ν+-4) = pair 1 0) :
    Stable e L (fun t : ℝ => step ν * (-4+t*step ν))
      (fun t : ℝ => step ν * D.B (I*ν+-4+t*step ν))
      (fun t : ℝ => step ν * D.C (I*ν+-4+t*step ν))
      (fun t : ℝ => Y (I*ν+-4+t*step ν) 0)
      (fun t : ℝ => Y (I*ν+-4+t*step ν) 1) := by
  obtain ⟨hf,hg⟩ := hj.lines hL (step_norm hv) (fun _ ht => step_zone hv ht)
  refine ⟨r,hf,hg,?_,by simp [hi],by simp [hi],
    fun _ ht => (hy.path _ _ (step_zone hv ht)).1,?_⟩
  · intro t ht
    refine ⟨step_rate ν ht,_,((((hasDerivAt_id' t).ofReal_comp.mul_const
      (step ν)).const_add (-4)).const_mul _),?_⟩
    rw [ofReal_one,one_mul,norm_mul]
    exact (mul_le_mul (step_norm hv) (step_norm hv) (norm_nonneg _) (by norm_num)).trans
      (by linarith [hj.2.1])
  · intro t ht
    convert (hy.path _ _ (step_zone hv ht)).2 using 1
    ring

theorem Column.at_entrance (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (I*ν+-4) = pair 1 0) :
    ‖Y (-2) 0 - 1‖ ≤ 2*L^2*e ∧ ‖Y (-2) 1‖ ≤ 2*L*e ∧
    ‖Y (-2) 1 + e*(D.C (-2) / z ν (-3) * Y (-2) 0)‖ ≤ (3*L + 4*L^2)*e^2 := by
  have h := hy.stable hj hL r hv hi
  have h₁ : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have hh := And.intro (h.size_u h₁) (And.intro (h.size_v h₁) h.correction)
  simp only [ofReal_one,one_mul,step_end,show -4+step ν = z ν (-3) by
    unfold z step; push_cast; ring,mul_div_mul_left _ _ (step_ne ν)] at hh
  exact hh

def entryFactor (D : Oscillator) (e ν : ℝ) :=
  (e:ℂ) * D.C (-2) / z ν (-3)

structure Matching (D : Oscillator) (e ν L : ℝ) (Y : ℂ → Planes) (p q : ℂ) : Prop where
  unit : p * Y (-2) 0 = 1
  cancel : p * Y (-2) 1 + q = 0
  pnorm : ‖p‖ ≤ 2
  pdiff : ‖p-1‖ ≤ 4*L^2*e
  qnorm : ‖q‖ ≤ 4*L*e
  qdiff : ‖q-D.entryFactor e ν‖ ≤ (6*L+8*L^2)*e^2

theorem Column.matching (hy : D.Column e ν Y) (hj : D.JetBound M) (hL : 100*M ≤ L)
    (r : SaddleRegime e L) (hv : ν ∈ band) (hi : Y (I*ν+-4) = pair 1 0) :
    ∃ p q, D.Matching e ν L Y p q := by
  obtain ⟨hu,hv',hh⟩ := hy.at_entrance hj hL r hv hi
  have he := r.pos
  have hl := r.Lpos
  have hl' := (hy.stable hj hL r hv hi).power
  have h₀ : 1/2 ≤ ‖Y (-2) 0‖ := by
    have h := norm_le_norm_sub_add (1:ℂ) (Y (-2) 0)
    rw [norm_one,norm_sub_rev] at h
    linarith only [h,hu,hl']
  let p := (Y (-2) 0)⁻¹
  have hp : p * Y (-2) 0 = 1 := inv_mul_cancel₀ (norm_pos_iff.mp (by linarith))
  have hn : ‖p‖ ≤ 2 := by
    rw [show p = _ from rfl,norm_inv,inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨p,-(p * Y (-2) 1),hp,add_neg_cancel _,hn,?_,?_,?_⟩
  · rw [show p-1 = -(p * (Y (-2) 0 - 1)) by rw [mul_sub,hp]; ring,norm_neg,norm_mul]
    exact (mul_le_mul hn hu (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · rw [norm_neg,norm_mul]
    exact (mul_le_mul hn hv' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  · have heq : -(p * Y (-2) 1) - D.entryFactor e ν =
        -(p*(Y (-2) 1 + e*(D.C (-2) / z ν (-3) * Y (-2) 0))) := by
      unfold entryFactor
      linear_combination (e:ℂ) * D.C (-2) / z ν (-3) * hp
    rw [heq,norm_neg,norm_mul]
    exact (mul_le_mul hn hh (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Matching.scaled_eq (h : D.Matching e ν L Y p q) (hy : D.Column e ν Y)
    (hz : D.Column e ν Z) (hi : Z (-2) = pair 0 1) (hj : D.JetBound M)
    (he : 0 < e) (hx : x ∈ Icc (2:ℝ) 4) (i : Fin 2) :
    D.scaled e ν x i = p*readout Y e ν x i + q*readout Z e ν x i := by
  have h₀ : p • Y (-2) + q • Z (-2) = pair 1 0 := by
    rw [hi]
    ext j
    fin_cases j <;> simp [h.unit,h.cancel]
  have hu := (hy.combine hz p q).unique_real hj he h₀
    (show x ∈ Icc (-3:ℝ) 4 from ⟨by linarith [hx.1],hx.2⟩)
  change p • Y (x+1) + q • Z (x+1) = _ at hu
  unfold scaled readout atten
  rw [← hu]
  simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
  ring

end Oscillator
end ReturnLaws
