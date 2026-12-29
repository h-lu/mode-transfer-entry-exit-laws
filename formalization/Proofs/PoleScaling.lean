module

public import Statement
public import Proofs.PoleWeights
public import Proofs.PoleLog

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A nonsingular formula for the two endpoint amplitudes after scaling -/

set_option synthInstance.maxHeartbeats 180000

namespace Pole
open scoped Real
variable {k : ℕ} {i j lo hi : Fin k} {d : Fin k → ℝ} {g D Z H : Fin k → ℂ}
  {a b t x y : ℝ} {u v z w L : ℂ}

variable {s R : ℝ}

def edgeWeight (s : ℝ) (i : Fin k) (g : Fin k → ℂ) :=
  ((∑ j, xi j * Real.log ‖g j‖) + s/2*Real.log ‖g i‖) + s/2*Real.log ‖g i*res g‖

def total (d : Fin k → ℝ) (i : Fin k) (x : ℝ) :=
  1 + ∑ j ∈ Finset.univ.erase i, x/(x+d j)

def profile (s : ℝ) (d : Fin k → ℝ) (i : Fin k) (x : ℝ) :=
  (∑ j ∈ Finset.univ.erase i, power s j * Real.log (x+d j)) + s/2*Real.log (total d i x)

theorem edge_left (hg : g i ≠ 0) (hr : res g ≠ 0) :
    logWeight g - Real.log ‖mass g i‖ = edgeWeight 1 i g := by
  rw [logWeight,edgeWeight,mass,norm_div,norm_inv,norm_mul,
    Real.log_div (inv_ne_zero (norm_ne_zero_iff.mpr hg)) (norm_ne_zero_iff.mpr hr),
    Real.log_inv,Real.log_mul (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hr)]
  ring

theorem edge_right (hg : g i ≠ 0) (hr : res g ≠ 0) :
    logWeight g + a - Real.log ‖g i‖ = a + edgeWeight (-1) i g := by
  rw [logWeight,edgeWeight,norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hr)]
  ring

theorem sum_logs (hg : ∀ j, g j ≠ 0) (he : (∏ j, g j) = (a:ℂ)) :
    ∑ j, Real.log ‖g j‖ = Real.log a := by
  rw [← Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hg j)),← norm_prod,he,
    Complex.norm_real,Real.norm_eq_abs,Real.log_abs]

theorem scaled_sum (hR : R ≠ 0) (hg : g i ≠ 0) (hi : g i = ↑(R*x))
    (he : ∀ j, j ≠ i → g j = ↑(R*(x+d j))) :
    g i * res g = (total d i x:ℂ) := by
  rw [res,Finset.mul_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    mul_inv_cancel₀ hg,total,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hi,he j (Finset.mem_erase.mp hj).1,← div_eq_mul_inv,← Complex.ofReal_div,
    mul_div_mul_left _ _ hR]

theorem scaled_weight (hs : power s i = -s/2) (hR : R ≠ 0) (hg : ∀ j, g j ≠ 0)
    (hp : (∏ j, g j) = (a:ℂ)) (hi : g i = ↑(R*x))
    (he : ∀ j, j ≠ i → g j = ↑(R*(x+d j))) :
    edgeWeight s i g = s/(2*(k:ℝ))*Real.log a + profile s d i x := by
  have hl (j) (hj : j ≠ i) :
      Real.log ‖g j‖ = Real.log R + Real.log (x+d j) := by
    have hn := hg j
    rw [he j hj] at hn ⊢
    rw [Complex.norm_real,Real.norm_eq_abs,Real.log_abs,
      Real.log_mul hR (right_ne_zero_of_mul (Complex.ofReal_ne_zero.mp hn))]
  rw [edgeWeight,separate_scale (H := fun j => Real.log ‖g j‖)
    (L := fun j => Real.log (x+d j)) hs hl,sum_logs hg hp,scaled_sum hR (hg i) hi he,
    Complex.norm_real,Real.norm_eq_abs,Real.log_abs,profile,add_assoc]

end Pole
end ReturnLaws
