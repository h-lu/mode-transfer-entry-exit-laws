module

public import Statement
public import Proofs.SmoothMain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Exponential smallness of the unperturbed response on complex disks -/

namespace Oscillator.Prescribe
open Complex Gaussian
local notation "J" => Icc (-2:ℝ) 5
local notation "Jl" => Icc (-2:ℝ) 0
local notation "Jr" => Icc (0:ℝ) 5
variable {D : Oscillator} {e s x t y M A : ℝ} {p q : ℂ} {Y : ℝ → Planes}
variable {d : ℂ}

def uniform : Oscillator := ⟨fun _ => 1,fun _ => 1⟩

theorem model_zero (p : ℂ) : model p 0 = uniform := by
  simp [model,uniform]

theorem uniform_holo : uniform.HolomorphicOnZone :=
  ⟨univ,isOpen_univ,subset_univ _,differentiableOn_const _,differentiableOn_const _⟩

theorem one_band : (1:ℝ) ∈ band := by constructor <;> norm_num

theorem incident_one (he : 0 < e) : ‖incident e 1‖ ≤ 1 := by
  rw [incident_norm,Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) he.le

theorem output_one {K : ℝ} (hj : D.JetBound M) (hK : 0 < K) (r : RootRegime e)
    (ha : D.Absolute e 1 K) : ‖D.scaled e 1 4 1‖ ≤ N*M+M+2*K := by
  have he := r.pos
  have hM := one_pos.trans_le hj.2.1
  have hn := N_pos
  have h₀ := (ha 4 (by constructor <;> norm_num)).2
  have h₁ : ‖D.P₁ e 1‖ ≤ N*M := (hj.saddle_upper one_band he).trans
    (mul_le_of_le_one_right (by positivity) r.small)
  have hs : e*‖incident e 1‖ ≤ 1 := (mul_le_of_le_one_right he.le
    (incident_one he)).trans (r.le_root.trans r.small)
  have h₂ : ‖D.P₂ e 1‖ ≤ M := by
    rw [norm_P₂ D he]
    exact (mul_le_of_le_one_right (by positivity) hs).trans
      ((div_le_self (norm_nonneg _) (Ray.input one_band).lower).trans
        (hj.2.2 _ entrance_zone).2.1)
  have hr : rawScale e 1 ≤ 2 := by unfold rawScale; linarith only [r.small,hs]
  have h₃ := mul_le_mul (mul_le_of_le_one_right hK.le (r.log_root.trans r.small))
    hr (raw_pos he 1).le hK.le
  have h₄ : ‖D.P e 1‖ ≤ N*M+M := norm_add_le_of_le h₁ h₂
  linarith only [h₀,h₃,h₄,norm_le_norm_sub_add (D.scaled e 1 4 1) (D.P e 1)]

theorem raw_base (he : 0 < e) (hp : p = 1/(e:ℂ)+d) (hj : (uniform.twist d d 0).JetBound M) :
    ‖raw p 0‖ = Real.exp (-0.5/e) * ‖(uniform.twist d d 0).scaled e 1 4 1‖ := by
  have hs := hj.slice
  rw [← model_zero p] at hs
  rw [raw_twist he hp hs,model_zero,scaled,PiLp.smul_apply,smul_eq_mul,
    norm_mul,norm_mul,← mul_assoc]
  congr 1
  rw [weight_norm he,φ,div_pow,Real.sq_sqrt he.le,norm_exp,← Real.exp_add]
  congr 1
  simp [z,phase,pow_two]
  field_simp
  ring

/-- Uniform estimates on a unit disk about a large positive reciprocal parameter. -/
def disk (e : ℝ) := Metric.closedBall (1/(e:ℂ)) 1

def FlatTarget (T : ℂ → ℂ) :=
  ∀ n : ℕ, Small fun e => ∀ p ∈ disk e, ContDiffAt ℂ ∞ T p ∧ ‖T p‖ ≤ e^n

theorem disk_shift (hp : p ∈ disk e) : ∃ d : ℂ, ‖d‖ ≤ 1 ∧ p = 1/(e:ℂ)+d :=
  ⟨_,mem_closedBall_iff_norm.mp hp,(add_sub_cancel _ _).symm⟩

theorem base_flat : FlatTarget (fun p => raw p 0) := by
  obtain ⟨M,hM,hb⟩ := uniform_holo.twisted_bound 1
  obtain ⟨K,hK,ha⟩ := absolute_expansion hM
  intro n
  filter_upwards [root_regime,ha,
    ScaleLimit.exponential (ξ := 0.5) (by norm_num) (N*M+M+2*K) (n:ℝ)] with e r he hl
  intro p hp
  refine ⟨raw_smooth (P := fun p => p) (by fun_prop) contDiffAt_const,?_⟩
  obtain ⟨d,hd,hp'⟩ := disk_shift hp
  have hj := hb d d 0 hd hd (by norm_num)
  have ho := output_one hj hK r (he _ hj _ one_band)
  rw [raw_base r.pos hp' hj]
  rw [Real.rpow_natCast,mul_comm] at hl
  exact (mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le).trans hl.le

theorem zero_flat : FlatTarget (fun _ => 0) := by
  intro n
  filter_upwards [ScaleLimit.pos] with e he
  exact fun _ _ => ⟨contDiffAt_const,by simpa using (pow_nonneg he.le n)⟩

end Oscillator.Prescribe
end ReturnLaws
