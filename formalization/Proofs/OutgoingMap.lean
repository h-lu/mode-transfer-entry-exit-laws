module

public import Statement
public import Proofs.OutgoingResolvent
public import Proofs.LocalFixed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth amplitudes on continuous functions on the compactified past -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Perron Metric
variable {n : ℕ} {A B : Op n} {t u v s C d : ℝ} {z : unitInterval}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

/-- The equation for the quadratic remainder in a signed amplitude z is
z ∂b/∂z = B b + N(p,z,b), with stable B and N(p,0,b) independent of b. -/
structure Model (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  B : E → Op n
  N : E × ℝ × Vec n → Vec n
  linear_cd : ContDiff ℝ ∞ B
  nonlinear_cd : ContDiff ℝ ∞ N
  flat : ∀ p b, N (p,0,b) = N (p,0,0)

def amplitude (n : ℕ) : ℝ × Path n →L[ℝ] C(unitInterval, ℝ × Vec n) :=
  I41.applyProdCLM ⟨fun u => ((u:ℝ) • ContinuousLinearMap.fst ℝ ℝ (Vec n)).prod
    (ContinuousLinearMap.snd ℝ ℝ (Vec n)),by
      exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := ℝ × Vec n) (F := ℝ) (G := Vec n) ℝ).continuous.comp
        ((continuous_subtype_val.smul continuous_const).prodMk continuous_const)⟩

theorem amplitude_apply (t : ℝ) (g : Path n) (z : unitInterval) :
    amplitude n (t,g) z = ((z:ℝ)*t,g z) := rfl

namespace Model
variable (M : Model E n)

def load (q : E × ℝ) (g : Path n) :=
  I41.nemytskiiMap M.N (q.1,amplitude n (q.2,g))

theorem load_apply (q : E × ℝ) (g : Path n) (z : unitInterval) :
    M.load q g z = M.N (q.1,(z:ℝ)*q.2,g z) := by
  have hc : Continuous (fun z => M.N (q.1,amplitude n (q.2,g) z)) :=
    M.nonlinear_cd.continuous.comp (continuous_const.prodMk (amplitude n (q.2,g)).continuous)
  rw [load,I41.nemytskiiMap,dite_eq_left hc]
  rfl

theorem load_cd : ContDiff ℝ ∞ (Function.uncurry M.load) := by
  have hn : ContDiff ℝ ∞ (I41.nemytskiiMap (K := unitInterval) M.N) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    exact I41.contDiffAt_nemytskii_top isOpen_univ M.nonlinear_cd.contDiffOn
      (fun _ => mem_univ _) (I41.nemytskiiMap_eventuallyEq_of_continuous
        (fun _ => ⟨univ,univ_mem,M.nonlinear_cd.continuous.continuousOn⟩))
  exact hn.comp (f := fun q : (E × ℝ) × Path n =>
    (q.1.1,amplitude n (q.1.2,q.2)))
    (contDiff_fst.fst.prodMk ((amplitude n).contDiff.comp (contDiff_fst.snd.prodMk contDiff_snd)))

def iterate (q : E × ℝ) (g : Path n) := green (M.B q.1) (M.load q g)

theorem iterate_cd {q : E × ℝ} (h : Below (M.B q.1) 0) (g : Path n) :
    ContDiffAt ℝ ∞ (Function.uncurry M.iterate) (q,g) := by
  have hb := M.linear_cd.contDiffAt (x := q.1)
  exact ((green_cd h).comp (q,g) (hb.comp (q,g) contDiffAt_fst.fst)).clm_apply
    M.load_cd.contDiffAt

theorem iterate_scale (h : Below (M.B p) 0) (u : ℝ) (g : Path n) (z : unitInterval) :
    restrictPath z (M.iterate (p,u) g) = M.iterate (p,(z:ℝ)*u) (restrictPath z g) := by
  unfold iterate
  rw [restrict_green h]
  congr 1
  ext1 t
  simp only [restrict_apply,M.load_apply]
  rw [mul_comm z t]
  change M.N (p,((t:ℝ)*(z:ℝ))*u,g (t*z)) = _
  rw [mul_assoc]

def base (p : E) := M.iterate (p,0) 0

theorem iterate_zero (p : E) (g : Path n) : M.iterate (p,0) g = M.base p := by
  unfold base iterate
  congr 1
  ext1 t
  simp only [M.load_apply,mul_zero,M.flat,ContinuousMap.zero_apply]

theorem base_scale (h : Below (M.B p) 0) (z : unitInterval) :
    restrictPath z (M.base p) = M.base p := by
  rw [base,M.iterate_scale h,mul_zero,map_zero]

theorem base_cd (h : Below (M.B p) 0) : ContDiffAt ℝ ∞ M.base p :=
  (M.iterate_cd (q := (p,0)) h 0).comp p (f := fun x : E => ((x,0),(0:Path n))) (by fun_prop)

def step (q : E × ℝ) (g : Path n) := M.iterate q (M.base q.1 + g) - M.base q.1

theorem step_zero (p : E) (g : Path n) : M.step (p,0) g = 0 := by
  rw [step,M.iterate_zero,sub_self]

theorem step_scale (h : Below (M.B p) 0) (u : ℝ) (g : Path n) (z : unitInterval) :
    restrictPath z (M.step (p,u) g) = M.step (p,(z:ℝ)*u) (restrictPath z g) := by
  rw [step,step,map_sub,M.iterate_scale h,map_add,M.base_scale h]

theorem step_cd {q : E × ℝ} (h : Below (M.B q.1) 0) (g : Path n) :
    ContDiffAt ℝ ∞ (Function.uncurry M.step) (q,g) := by
  have hb := (M.base_cd h).comp (q,g) (f := fun x : (E × ℝ) × Path n => x.1.1) contDiffAt_fst.fst
  exact ((M.iterate_cd (q := q) h (M.base q.1+g)).comp (q,g)
    (contDiffAt_fst.prodMk (hb.add contDiffAt_snd))).sub hb

theorem local_radius (h : Below (M.B p) 0) :
    ∃ r > 0, ∀ᶠ q in 𝓝 (p,(0:ℝ)), HalfMap ℝ (M.step q) 0 r :=
  HalfMap.local_contraction (G := M.step) (M.step_cd (q := (p,0)) h 0) (M.step_zero p)

end Model

end Outgoing
end ReturnLaws
