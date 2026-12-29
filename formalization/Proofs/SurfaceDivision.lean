module

public import Statement
public import Proofs.Slab
public import Proofs.SmoothDivision

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smooth division by the last coordinate at finite differentiability -/

set_option synthInstance.maxHeartbeats 180000
namespace Surface
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x m e a b r ρ C K : ℝ} {i j k : ℕ}
variable {f : E × ℝ → F} {y : E}

theorem average {g : E → ℝ → F} (h : ∀ t ∈ uIcc a b,
    ContDiffAt ℝ j (Function.uncurry g) (y,t)) :
    ContDiffAt ℝ j (fun z => ∫ t in a..b, g z t) y := by
  have ht : ∀ᶠ z in 𝓝 y, ∀ t ∈ uIcc a b, ContDiffAt ℝ j (Function.uncurry g) (z,t) :=
    isCompact_uIcc.eventually_forall_of_forall_eventually
      fun t ht => (h t ht).eventually (by simp)
  obtain ⟨u,hu,ho,hp⟩ := mem_nhds_iff.mp ht
  have h' : ContDiffOn ℝ j (Function.uncurry g) (u ×ˢ uIcc a b) :=
    fun z hz => (hu hz.1 _ hz.2).contDiffWithinAt
  exact (ContDiffOn.parametric_intervalIntegral (μ := volume) (n := (j:ℕ∞)) ho h').contDiffAt
    (ho.mem_nhds hp)

def partial₂ (f : E × ℝ → F) (z : E × ℝ) := fderiv ℝ f z (0,1)

def factor (f : E × ℝ → F) (z : E × ℝ) :=
  ∫ t in (0:ℝ)..1, partial₂ f (z.1,t*z.2)

theorem partial_smooth (h : ContDiffAt ℝ (j+1:ℕ) f (y,m)) :
    ContDiffAt ℝ j (partial₂ f) (y,m) :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem partial_eq (h : DifferentiableAt ℝ f (y,m)) :
    HasDerivAt (fun t => f (y,t)) (partial₂ f (y,m)) m :=
  h.hasFDerivAt.comp_hasDerivAt m (f := fun t => (y,t))
    ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' m))

theorem factor_smooth (h : ContDiffAt ℝ (j+1:ℕ) f (y,0)) :
    ContDiffAt ℝ j (factor f) (y,0) := by
  apply average (a := 0) (b := 1) (g := fun z : E × ℝ => fun t => partial₂ f (z.1,t*z.2))
  intro t _
  exact ContDiffAt.comp (g := partial₂ f) (f := fun z : (E × ℝ) × ℝ => (z.1.1,z.2*z.1.2))
    ((y,0),t) (by simpa only [mul_zero] using partial_smooth h) (by fun_prop)

variable [CompleteSpace F]

theorem factor_zero (f : E × ℝ → F) (y : E) : factor f (y,0) = partial₂ f (y,0) := by
  simp [factor]

theorem factor_eq (h : ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ 1 f (y,t*m)) :
    m • factor f (y,m) = f (y,m) - f (y,0) := by
  rw [factor,← intervalIntegral.integral_smul]
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (y,t*m)) (m • partial₂ f (y,t*m)) t := by
    have hm : HasDerivAt (fun t => t*m) m t := by simpa using (hasDerivAt_id' t).mul_const m
    exact (partial_eq ((h _ ht).differentiableAt one_ne_zero)).scomp t hm
  have hc : ContinuousOn (fun t => m • partial₂ f (y,t*m)) (uIcc 0 1) := by
    intro t ht
    have hh := partial_smooth (j := 0) (show ContDiffAt ℝ (0+1:ℕ) f (y,t*m) by
      simpa using h t ht)
    exact ((hh.continuousAt.comp (f := fun t => (y,t*m)) (by fun_prop)).const_smul m).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable,one_mul,zero_mul]

theorem factor_near (h : ContDiffAt ℝ 1 f (y,0)) :
    ∀ᶠ z in 𝓝 (y,(0:ℝ)), z.2 • factor f z = f z - f (z.1,0) := by
  suffices ∀ᶠ z in 𝓝 (y,(0:ℝ)), ∀ t ∈ uIcc (0:ℝ) 1, ContDiffAt ℝ 1 f (z.1,t*z.2) from
    this.mono fun _ hz => factor_eq hz
  apply isCompact_uIcc.eventually_forall_of_forall_eventually
  intro t _
  have ha : ContinuousAt (fun z : (E × ℝ) × ℝ => (z.1.1,z.2*z.1.2)) ((y,0),t) := by fun_prop
  exact ha.eventually (by simpa only [mul_zero] using h.eventually (by simp))

end Surface
end ReturnLaws

