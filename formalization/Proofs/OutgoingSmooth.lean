module

public import Statement
public import Proofs.OutgoingMap

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The normalized smooth solution and its differential equation at signed amplitudes -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Perron Metric
variable {n : ℕ} {A B : Op n} {t u v s C d : ℝ} {z : unitInterval}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

namespace Model
variable (M : Model E n)

variable {q : E × ℝ} {r : ℝ}

def profile (q : E × ℝ) := M.base q.1 + HalfMap.center (M.step q)

def b (q : E × ℝ) := M.profile q 1

theorem fixed (h : HalfMap ℝ (M.step q) 0 r) : M.iterate q (M.profile q) = M.profile q := by
  have hh := h.center_spec.2
  rw [step,sub_eq_iff_eq_add',← profile] at hh
  exact hh

theorem profile_scale (h : Below (M.B p) 0) (hz : HalfMap ℝ (M.step (p,u)) 0 r)
    (hy : HalfMap ℝ (M.step (p,(z:ℝ)*u)) 0 r) :
    M.b (p,(z:ℝ)*u) = M.profile (p,u) z := by
  let x := HalfMap.center (M.step (p,u))
  have hm : restrictPath z x ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr ((restrict_bound z x).trans
      (mem_closedBall_zero_iff.mp hz.center_spec.1))
  have he : M.step (p,(z:ℝ)*u) (restrictPath z x) = restrictPath z x := by
    rw [← M.step_scale h,show M.step (p,u) x = x from hz.center_spec.2]
  have hb := M.base_scale h z
  have hh : M.profile (p,(z:ℝ)*u) = restrictPath z (M.profile (p,u)) := by
    rw [profile,profile,map_add,hb,hy.center_eq hm he]
  rw [b,hh,restrict_apply,mul_one]

variable [CompleteSpace E]

theorem b_cd (h : Below (M.B q.1) 0) (hr : ∀ᶠ y in 𝓝 q, HalfMap ℝ (M.step y) 0 r) :
    ContDiffAt ℝ ∞ M.b q := by
  have hc := HalfMap.center_cd (G := M.step) hr (M.step_cd h _)
  have hp : ContDiffAt ℝ ∞ M.profile q :=
    ((M.base_cd h).comp q contDiffAt_fst).add hc
  exact (I41.evalCLM (E := Vec n) (1:unitInterval)).contDiff.contDiffAt.comp q hp

omit [CompleteSpace E] in
theorem orbit_deriv (h : Below (M.B p) 0)
    (hr : ∀ᶠ y in 𝓝 (p,u), HalfMap ℝ (M.step y) 0 r) :
    HasDerivWithinAt (fun s => M.b (p,Real.exp (-s)*u))
      (-(M.B p (M.b (p,u)) + M.N (p,u,M.b (p,u)))) (Ici 0) 0 := by
  let g := M.load (p,u) (M.profile (p,u))
  have he := M.fixed (q := (p,u)) (r := r) hr.self_of_nhds
  change green (M.B p) g = M.profile (p,u) at he
  have hd := green_deriv h g 1
  rw [he,show g 1 = M.N (p,u,M.b (p,u)) by
    simp only [g,load_apply,show ((1 : unitInterval) : ℝ) = 1 by rfl,one_mul,b]] at hd
  have hc : Tendsto (fun s => (p,Real.exp (-s)*u)) (𝓝 0) (𝓝 (p,u)) := by
    have hc' : Continuous (fun s => (p,Real.exp (-s)*u)) := by fun_prop
    simpa using hc'.tendsto 0
  apply hd.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hc.eventually hr)]
      with s hs h₁
    rw [one_mul,← fade_eq hs]
    rw [← fade_eq hs] at h₁
    exact M.profile_scale h hr.self_of_nhds h₁
  simp [b]

def Valid (q : E × ℝ) :=
  ContDiffAt ℝ ∞ M.b q ∧
    q.2 • deriv (fun u => M.b (q.1,u)) q.2 =
      M.B q.1 (M.b q) + M.N (q.1,q.2,M.b q)

theorem valid (h : Below (M.B p) 0)
    (hr : ∀ᶠ y in 𝓝 (p,u), HalfMap ℝ (M.step y) 0 r) :
    M.Valid (p,u) := by
  have hd := M.b_cd (q := (p,u)) h hr
  have hh := ((hd.comp u (f := fun t => (p,t)) (by fun_prop)).differentiableAt
    (by simp)).hasDerivAt
  have he : HasDerivAt (fun s => Real.exp (-s)*u) (-u) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).neg.exp.mul_const u
  have h' := (show HasDerivAt (fun t => M.b (p,t))
      (deriv (fun t => M.b (p,t)) u) (Real.exp (-(0:ℝ))*u) by rw [neg_zero,Real.exp_zero,one_mul]; exact hh).scomp 0 he
  have hi := (uniqueDiffWithinAt_Ici 0).eq_deriv _ h'.hasDerivWithinAt (M.orbit_deriv h hr)
  rw [neg_smul,neg_inj] at hi
  exact ⟨hd,hi⟩

theorem near (h : Below (M.B p) 0) :
    ∀ᶠ q in 𝓝 (p,(0:ℝ)), M.Valid q := by
  obtain ⟨r,_,hr⟩ := M.local_radius h
  have hc : Tendsto (fun q : E × ℝ => M.B q.1) (𝓝 (p,0)) (𝓝 (M.B p)) :=
    (M.linear_cd.continuous.comp continuous_fst).tendsto _
  filter_upwards [hr.eventually_nhds,hc.eventually h.near] with q hq hb
  exact M.valid hb hq

end Model

end Outgoing
end ReturnLaws
