module

public import Statement
public import Proofs.FrequencyEntrance

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform absolute expansion, including vanishing samples -/

namespace Oscillator
open Complex
variable {D : Oscillator} {e ν x t M : ℝ}
open Quadratic
variable {Y : ℂ → Planes} {w : ℂ} {L : ℝ}
local notation "J" => Icc (0:ℝ) 1
variable {Z : ℂ → Planes} {p q : ℂ}

def rawScale (e ν : ℝ) := Real.sqrt e + e*‖incident e ν‖

theorem le_raw (he : 0 < e) (ν : ℝ) : Real.sqrt e ≤ rawScale e ν :=
  le_add_of_nonneg_right (by positivity)

theorem amp_le_raw (r : RootRegime e) (ν : ℝ) : e * amp e ν ≤ rawScale e ν := by
  unfold amp rawScale
  linarith only [r.le_root]

theorem raw_pos (he : 0 < e) (ν : ℝ) : 0 < rawScale e ν :=
  (Real.sqrt_pos.mpr he).trans_le (le_raw he ν)

theorem norm_P₁ (D : Oscillator) (he : 0 < e) (ν : ℝ) :
    ‖D.P₁ e ν‖ = Gaussian.N * ‖D.C (I*ν)‖ * Real.sqrt e := by
  rw [P₁,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul' _ he.le,Gaussian.N]
  ring

theorem norm_P₂ (D : Oscillator) (he : 0 < e) (ν : ℝ) :
    ‖D.P₂ e ν‖ = (‖D.C (-2)‖ / ‖z ν (-3)‖)*(e*‖incident e ν‖) := by
  change ‖D.entryFactor e ν * incident e ν‖ = _
  rw [norm_mul,entryFactor,norm_div,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos he]
  ring

theorem JetBound.saddle_upper (hj : D.JetBound M) (hv : ν ∈ band) (he : 0 < e) :
    ‖D.P₁ e ν‖ ≤ Gaussian.N*M*Real.sqrt e := by
  rw [norm_P₁ D he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hj.2.2 _ (zone_saddle hv)).2.1 Gaussian.N_pos.le) (Real.sqrt_nonneg _)

def absoluteU (L : ℝ) := 2*mainU L+4*L*sideU L

def absoluteV (M L : ℝ) := (2*mainV M L+4*L^2*(Gaussian.N*M)) +
  (4*L*sideV L+(6*L+8*L^2))

theorem saddleK_pos (hM : 0 < M) : 0 < saddleK M :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
    (ReturnLaws.Oscillation.mass_nonneg _ _)) (by positivity)

theorem mainU_pos (hl : 0 < L) : 0 < mainU L := by unfold mainU saddleLoad; positivity
theorem mainV_pos (hm : 0 < M) (hl : 0 < L) : 0 < mainV M L := by
  have := backwardK_pos hl
  have := saddleK_pos hm
  unfold mainV saddleLoad
  positivity
theorem sideU_pos (hl : 0 < L) : 0 < sideU L := by
  have := backwardK_pos hl
  unfold sideU incidentLoad inputU inputV
  positivity
theorem sideV_pos (hl : 0 < L) : 0 < sideV L := by
  have := backwardK_pos hl
  unfold sideV incidentLoad inputU inputV
  positivity

theorem absoluteU_pos (hl : 0 < L) : 0 < absoluteU L := by
  have := mainU_pos hl
  have := sideU_pos hl
  unfold absoluteU; positivity

theorem absoluteV_pos (hm : 0 < M) (hl : 0 < L) : 0 < absoluteV M L := by
  have := mainV_pos hm hl
  have := sideV_pos hl
  have := Gaussian.N_pos
  unfold absoluteV; positivity

theorem Matching.bound (h : D.Matching e ν L Y p q) (hy : D.Column e ν Y)
    (hz : D.Column e ν Z) (hi : Y (I*ν+-4) = pair 1 0) (hi' : Z (-2) = pair 0 1)
    (hj : D.JetBound M) (hL : 100*M ≤ L) (r : SaddleRegime e L) (hv : ν ∈ band)
    (hx : x ∈ Icc (2:ℝ) 4) :
    ‖D.scaled e ν x 0‖ ≤ absoluteU L * e * rawScale e ν ∧
    ‖D.scaled e ν x 1 - D.P e ν‖ ≤ absoluteV M L * (e*logScale e) * rawScale e ν := by
  obtain ⟨hu,hv'⟩ := hy.main_bounds hj hL r hv hi hx
  obtain ⟨hu',hw⟩ := hz.side_bounds hj hL r hv hi' hx
  have he := r.pos
  have hl := r.Lpos
  have hm := one_pos.trans_le hj.2.1
  have hn := Gaussian.N_pos
  have hg := r.log_pos
  have hh := le_raw he ν
  have ha := amp_le_raw r.toRootRegime ν
  have hA := amp_pos e ν
  have hR := raw_pos he ν
  have hscale (A : ℝ) (hA' : 0 ≤ A) : A*e*‖incident e ν‖ ≤ A*rawScale e ν := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hA'
  rw [h.scaled_eq hy hz hi' hj he hx 0,h.scaled_eq hy hz hi' hj he hx 1]
  constructor
  · have := mainU_pos hl
    have := sideU_pos hl
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul h.pnorm hu (norm_nonneg _) (by norm_num))
      (mul_le_mul h.qnorm hu' (norm_nonneg _) (by positivity))).trans
    unfold absoluteU
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*mainU L*e by positivity),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*L*sideU L*e by positivity)]
  · have := mainV_pos hm hl
    have := sideV_pos hl
    have eq : p*readout Y e ν x 1 + q*readout Z e ν x 1 - D.P e ν =
        (p*(readout Y e ν x 1-D.P₁ e ν) + (p-1)*D.P₁ e ν) +
        (q*(readout Z e ν x 1-incident e ν) + (q-D.entryFactor e ν)*incident e ν) := by
      rw [P,show D.P₂ e ν = D.entryFactor e ν * incident e ν from rfl]
      ring
    rw [eq]
    have h₁ : ‖p * (readout Y e ν x 1-D.P₁ e ν)‖ ≤
        2*(mainV M L * Real.sqrt e * (e*logScale e)) := by
      rw [norm_mul]
      exact mul_le_mul h.pnorm hv' (norm_nonneg _) (by norm_num)
    have h₂ : ‖(p-1)*D.P₁ e ν‖ ≤ 4*L^2*e*(Gaussian.N*M*Real.sqrt e) := by
      rw [norm_mul]
      exact mul_le_mul h.pdiff (hj.saddle_upper hv he) (norm_nonneg _) (by positivity)
    have h₃ : ‖q*(readout Z e ν x 1-incident e ν)‖ ≤
        4*L*e*(sideV L*(e*logScale e)*amp e ν) := by
      rw [norm_mul]
      exact mul_le_mul h.qnorm hw (norm_nonneg _) (by positivity)
    have h₄ : ‖(q-D.entryFactor e ν)*incident e ν‖ ≤ (6*L+8*L^2)*e^2*‖incident e ν‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right h.qdiff (norm_nonneg _)
    apply (norm_add_le_of_le (norm_add_le_of_le h₁ h₂) (norm_add_le_of_le h₃ h₄)).trans
    unfold absoluteV
    linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*mainV M L*(e*logScale e) by positivity),
      mul_le_mul_of_nonneg_left (mul_le_mul r.le_log hh (Real.sqrt_nonneg _) (by positivity))
        (show 0 ≤ 4*L^2*(Gaussian.N*M) by positivity),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*L*sideV L*(e*logScale e) by positivity),
      hscale ((6*L+8*L^2)*e) (by positivity),
      mul_le_mul_of_nonneg_right r.le_log (show 0 ≤ (6*L+8*L^2)*rawScale e ν by positivity)]

def Absolute (D : Oscillator) (e ν K : ℝ) :=
  ∀ x ∈ Icc (2:ℝ) 4, ‖D.scaled e ν x 0‖ ≤ K*e*rawScale e ν ∧
    ‖D.scaled e ν x 1 - D.P e ν‖ ≤ K*(e*logScale e)*rawScale e ν

theorem absolute_expansion (hM : 1 ≤ M) : ∃ K > 0, Small fun e =>
    ∀ D : Oscillator, D.JetBound M → ∀ ν ∈ band, D.Absolute e ν K := by
  let L := 100*M
  have hL : 1 ≤ L := by unfold L; linarith
  have hl := one_pos.trans_le hL
  let K := max (absoluteU L) (absoluteV M L)
  have hu : absoluteU L ≤ K := le_max_left _ _
  have hv' : absoluteV M L ≤ K := le_max_right _ _
  refine ⟨K,(absoluteU_pos hl).trans_le hu,?_⟩
  filter_upwards [saddle_regime hL] with e r
  intro D hj ν hv
  obtain ⟨Y,hi,hy⟩ := hj.1.column e ν (left_zone hv) (pair 1 0)
  obtain ⟨Z,hi',hz⟩ := hj.1.column e ν entrance_zone (pair 0 1)
  obtain ⟨p,q,h⟩ := hy.matching hj (show 100*M ≤ L from le_rfl) r hv hi
  intro x hx
  obtain ⟨h₁,h₂⟩ := h.bound hy hz hi hi' hj le_rfl r hv hx
  have he := r.pos
  have hg := r.log_pos
  have hr := raw_pos he ν
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

end Oscillator
end ReturnLaws
