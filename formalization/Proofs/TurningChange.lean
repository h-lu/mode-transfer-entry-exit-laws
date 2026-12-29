module

public import Statement
public import Proofs.TurningFactor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A polynomial change of variable with quadratic contact at both ends -/

set_option synthInstance.maxHeartbeats 180000
namespace Turning
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {Q : E → ℝ → ℝ} {L R : E → ℝ}
    {a b t s u v l r x y δ ε η K M : ℝ}

def mix (a b u : ℝ) := a + (b-a)*u^2*(3-2*u)
def jac (a b u : ℝ) := (b-a)*6*u*(1-u)

theorem start (a b u : ℝ) : mix a b u - a = u^2 * ((b-a)*(3-2*u)) := by unfold mix; ring
theorem stop (a b u : ℝ) : b - mix a b u = (1-u)^2 * ((b-a)*(1+2*u)) := by unfold mix; ring

theorem mix_mem (hab : a ≤ b) (hu : u ∈ Icc (0:ℝ) 1) : mix a b u ∈ Icc a b := by
  have he := sub_nonneg.mpr hab
  constructor
  · rw [← sub_nonneg,start]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg he (by linarith [hu.2]))
  rw [← sub_nonneg,stop]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg he (by linarith [hu.1]))

theorem mix_diff (a b u : ℝ) : HasDerivAt (mix a b) (jac a b u) u := by
  have hv := hasDerivAt_id' u
  have hw := (((hv.pow 2).const_mul (b-a)).mul
    ((hv.const_mul 2).const_sub 3)).const_add a
  convert hw using 1
  · rfl
  unfold jac
  simp only [Pi.pow_apply]
  ring

theorem change (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, f t) = ∫ u in (0:ℝ)..1, f (mix a b u) * jac a b u := by
  have hc : Continuous (mix a b) := by unfold mix; fun_prop
  have hd (u : ℝ) (hu : u ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) : 0 ≤ jac a b u := by
    simp only [min_eq_left zero_le_one,max_eq_right zero_le_one,mem_Ioo] at hu
    exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (by norm_num))
      hu.1.le) (sub_nonneg.mpr hu.2.le)
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := f)
    hc.continuousOn (fun _ _ => mix_diff a b _) hd
  rw [show mix a b 0 = a by simp [mix],show mix a b 1 = b by unfold mix; ring] at he
  exact he.symm

theorem mix_cd (hl : ContDiffAt ℝ ∞ L p) (hr : ContDiffAt ℝ ∞ R p) (u : ℝ) :
    ContDiffAt ℝ ∞ (fun z : E × ℝ => mix (L z.1) (R z.1) z.2) (p,u) := by
  have hu := hl.comp (p,u) contDiffAt_fst
  have hv := hr.comp (p,u) contDiffAt_fst
  unfold mix
  exact hu.add (((hv.sub hu).mul (contDiffAt_snd.pow 2)).mul
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd)))

theorem piece {f g : E → ℝ → ℝ} (hl : ContDiffAt ℝ ∞ L p) (hr : ContDiffAt ℝ ∞ R p)
    (hg : L p < R p)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry g) (p,u))
    (he : ∀ᶠ e in 𝓝 p, ∀ u ∈ Icc (0:ℝ) 1, f e (mix (L e) (R e) u) = g e u) :
    ContDiffAt ℝ ∞ (fun e => ∫ t in L e..R e, f e t) p := by
  have hc : ContDiffAt ℝ ∞ (fun e => ∫ u in (0:ℝ)..1, g e u * jac (L e) (R e) u) p := by
    apply smooth_average (F := fun e u => g e u * jac (L e) (R e) u)
    rw [uIcc_of_le zero_le_one]
    intro u hu
    have ha := hl.comp (p,u) contDiffAt_fst
    have hb := hr.comp (p,u) contDiffAt_fst
    exact (hd u hu).mul ((((hb.sub ha).mul contDiffAt_const).mul contDiffAt_snd).mul
      (contDiffAt_const.sub contDiffAt_snd))
  apply hc.congr_of_eventuallyEq
  filter_upwards [he,hl.continuousAt.eventually_lt hr.continuousAt hg] with e hx ho
  rw [change ho.le]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  simp only [hx u hu]

end Turning
end ReturnLaws
