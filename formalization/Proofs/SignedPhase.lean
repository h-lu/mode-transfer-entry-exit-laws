module

public import Statement
public import Proofs.DuoSpectrum
public import Proofs.SignedIntegrals
public import Proofs.SignedSimple

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The limiting phase for every admissible negative-corner window -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

variable {W : Window k}

theorem phase_height (hw : G.OnePair m W) (ht : t ∈ Icc W.a W.b) :
    Real.sqrt (max (-(W.disc (G.circle m) t / 4)) 0) = (G.leading m t).im := by
  have hh := hw.1.2.1 W (by simp)
  have hs := (hh.2.2.2 t ht).1
  have he := Duo.leading_im hs (hc.root t) (hc.absc_eq t).symm
  rw [abs_of_nonneg (hc.rightmost_sel t).1.1,Duo.discriminant hs] at he
  exact he.symm

theorem im_out (hw : G.OnePair m W) (ht : t ∉ Ioc W.a W.b) : (G.leading m t).im = 0 := by
  have hh := (hw.1.2.1 W (by simp)).1
  have hl := hw.1.2.2 t (by
    intro V hV
    have he : V = W := by simpa using hV
    subst V
    exact fun hu => ht ⟨hh.1.trans_le hu.1,hu.2.trans hh.2.2.1.le⟩)
  have he : G.leading m t = ↑(absc (G.circle m t)) := by
    by_contra he
    have h := hl.2 _ (hc.root t) he
    rw [hc.absc_eq,sub_zero] at h
    exact (lt_irrefl _ h)
  rw [he,Complex.ofReal_im]

theorem phase_integral (hw : G.OnePair m W) (hn : G.corner m < 0) :
    theta (fun t => W.disc (G.circle m) t / 4) W.a W.b =
      G.Jplus m * Real.sin (2*Real.pi/k) := by
  let f := fun t => G.leading m t - (G.envelope t:ℂ)
  have hi : Integrable f := hc.actions.2.2.2.2.2.1
  have hh := (hw.1.2.1 W (by simp)).1
  have hab := (hh.1.trans (hh.2.1.trans hh.2.2.1)).le
  calc
    _ = ∫ t in W.a..W.b, (G.leading m t).im := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact fun _ ht => hc.phase_height hw ht
    _ = ∫ t, (G.leading m t).im := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hc.im_out hw ht
    _ = (∫ t, f t).im := by
      have h := Complex.imCLM.integral_comp_comm hi
      simpa [f] using h
    _ = _ := by
      unfold f
      rw [hc.rotation_formula,rotation,ite_eq_left hn]
      simp [Complex.exp_im,mul_comm]

theorem phase_pos : 0 < G.Jplus m * Real.sin (2*Real.pi/k) := by
  have hk : (3:ℝ) ≤ k := by exact_mod_cast hc.length
  have hv : 0 < (k:ℝ) := by linarith
  refine mul_pos hc.j_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  exact (div_lt_iff₀ hv).mpr (by nlinarith [Real.pi_pos])

end Chain

end Graded
end ReturnLaws
