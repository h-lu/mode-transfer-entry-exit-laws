module

public import Statement
public import Proofs.OutgoingIdentity

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Compact formula for both frozen end integrals -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} {l b z : ℝ}

/-- Replace exponential time on the half-line by amplitude including its zero endpoint. -/
theorem exponential_integral (hl : 0 < l) (hb : Real.exp (l*b) = z)
    (hf : ContinuousOn f (Icc 0 z))
    (hg : ∀ s ≤ b, (l*Real.exp (l*s)) • f (Real.exp (l*s)) = g s) :
    IntegrableOn g (Iic b) ∧ (∫ s in Iic b, g s) = ∫ u in (0:ℝ)..z, f u := by
  have hz := (Real.exp_pos _).trans_eq hb
  let h (v : ℝ) := f (projIcc 0 z hz.le v)
  have hc : Continuous h := (continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_projIcc
  have hh (v) (hv : v ∈ Icc 0 z) : h v = f v := by simp [h,projIcc_of_mem _ hv]
  have he (s) (hs : s ≤ b) : Real.exp (l*s) ∈ Icc 0 z :=
    ⟨(Real.exp_pos _).le,(Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hl.le)).trans_eq hb⟩
  let T (v : ℝ) := ∫ u in (0:ℝ)..v, h u
  have hd (v) : HasDerivAt T (h v) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let w (s : ℝ) := (l*Real.exp (l*s)) • h (Real.exp (l*s))
  have hw (s) (hs : s ≤ b) : w s = g s := by unfold w; rw [hh _ (he s hs),hg s hs]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hi : IntegrableOn w (Iic b) := by
    have hm : Continuous w := by unfold w; fun_prop
    apply ((integrableOn_exp_mul_Iic hl b).const_mul (l*C)).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    unfold w; rw [norm_smul,Real.norm_of_nonneg (by positivity),hh _ (he s hs)]
    exact (mul_le_mul_of_nonneg_left (hC _ (he s hs)) (by positivity)).trans_eq (by ring)
  have hd' (s) (_ : s ∈ Iic b) : HasDerivAt (fun s => T (Real.exp (l*s))) (w s) s := by
    apply ((hd _).scomp s ((hasDerivAt_id' s).const_mul l).exp).congr_deriv
    simp [w,mul_comm]
  have ht := (hd 0).continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot hl))
  have hu := integral_Iic_of_hasDerivAt_of_tendsto' hd' hi ht
  refine ⟨hi.congr_fun (fun _ hs => hw _ hs) measurableSet_Iic,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Iic (show EqOn w g (Iic b) from fun _ hs => hw _ hs),
    hu,hb,show T 0 = 0 by simp [T],sub_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hz.le]
  exact fun v hv => hh v hv

end Outgoing

namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {a : Launch q n d} {u : Launch q n d × ℝ}

def density (R : Plant K D γ ρ) (σ : ℝ) (u : Launch q n d × ℝ) : Output n d :=
  let y := R.beam (u.1,σ*u.2)
  let v := σ • R.direction (u.1,σ*u.2)
  u.1.2.1 • Layer.mean R.φ (input u.1.1 y,input u.1.1 0) (0,0,0,v,0)

theorem density_cd (hu : R.mechanism.Valid (a,σ*t)) :
    ContDiffAt ℝ ∞ (R.density σ) (a,t) := by
  let p := fun z : Launch q n d × ℝ => (z.1,σ*z.2)
  have hp : ContDiffAt ℝ ∞ p (a,t) := by unfold p; fun_prop
  have hy := (R.beam_cd hu).comp (a,t) hp
  have hv := (R.direction_cd hu).comp (a,t) hp
  simp only [Function.comp_def,p] at hy hv
  apply contDiffAt_fst.snd.fst.smul
  apply ContDiffAt.clm_apply ((Layer.mean_cd R.smooth).contDiffAt.comp (a,t) _)
  · exact contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (contDiffAt_const.prodMk ((hv.const_smul σ).prodMk contDiffAt_const)))
  · simp only [input]; fun_prop

def total (R : Plant K D γ ρ) (r δ σ : ℝ) (a : Launch q n d) :=
  ∫ t in (0:ℝ)..R.level r δ σ a, R.density σ (a,t)

theorem total_cd (h : R.Region r) (hδ : 0 < δ) (hs : 2*δ < r)
    (hσ : |σ| = 1) (ha : a ∈ pins K D) : ContDiffAt ℝ ∞ (R.total r δ σ) a := by
  have hl := level_cd h hδ hs hσ ha
  have he : R.total r δ σ = fun b => R.level r δ σ b •
      ∫ t in (0:ℝ)..1, R.density σ (b,R.level r δ σ b*t) := by
    funext b
    rw [intervalIntegral.smul_integral_comp_mul_left (fun u => R.density σ (b,u)),mul_zero,mul_one]
    rfl
  rw [he]
  apply hl.smul
  apply smooth_average (a := 0) (b := 1)
    (F := fun b t => R.density σ (b,R.level r δ σ b*t))
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  have hz := (level_spec (h.increasing ha hσ) hδ hs).1
  have hm : R.level r δ σ a*t ∈ Icc 0 r :=
    ⟨mul_nonneg hz.1.le ht.1,(mul_le_of_le_one_right hz.1.le ht.2).trans hz.2.le⟩
  exact (density_cd (h.along ha hσ hm).valid).comp (a,t)
    (f := fun z : Launch q n d × ℝ => (z.1,R.level r δ σ z.1*z.2))
    (contDiffAt_fst.prodMk ((hl.comp (a,t) (f := Prod.fst) contDiffAt_fst).mul contDiffAt_snd))

end Plant
end Passage
end ReturnLaws
