module

public import Statement
public import Proofs.WindowFamily
public import Proofs.ChainPower

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A smooth family agreeing with the full current generator on the positive scale -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

def current (G : Graded n g 0) (k m J : ℕ) (r : ℝ) :=
  if 0 < r then G.F J (powered k m r) (r^k) else G.innerModel k m J r

theorem current_zero (G : Graded n g 0) (k m J : ℕ) :
    G.current k m J 0 = G.modelLimit k m J := ite_eq_right (lt_irrefl _)

theorem current_pos (G : Graded n g 0) (k m J : ℕ) (hr : 0 < r) :
    G.current k m J r = G.F J (powered k m r) (r^k) := ite_eq_left hr

namespace Powers
variable (hp : G.Powers k m J a b)
include hp

theorem x_near (t : ℝ) :
    ∀ᶠ q : ℝ × ℝ in 𝓝 (0,t), G.c + q.1^m*q.2 ∈ Icc a b := by
  have hc : Continuous (fun q : ℝ × ℝ => G.c + q.1^m*q.2) := by fun_prop
  apply (hc.tendsto (0,t)).eventually
  simp only [zero_pow (by have := hp.start; omega : m ≠ 0),zero_mul,add_zero]
  exact Icc_mem_nhds hp.short.center.1 hp.short.center.2

theorem current_near (t : ℝ) :
    ∀ᶠ q in 𝓝 ((0:ℝ),t), ContDiffAt ℝ ∞ (Function.uncurry (G.current k m J)) q := by
  have he : Function.uncurry (G.current k m J) =ᶠ[𝓝 (0,t)] Function.uncurry (G.innerModel k m J) := by
    filter_upwards [hp.x_near t] with p hx
    simp only [Function.uncurry,current]
    split_ifs with hr
    · exact hp.scaled hr hx
    rfl
  filter_upwards [he.eventuallyEq_nhds,hp.x_near t] with p he hx
  exact (hp.short.inner_smooth hx J).congr_of_eventuallyEq he

theorem family (hw : W.Hyp (G.modelLimit k m J)) : W.Family (G.current k m J) :=
  ⟨fun t _ => hp.current_near t,by rwa [current_zero]⟩

theorem eta_pos (hr : 0 < r) : 0 < (powered k m r).η := by
  rw [powered_eta hp.slow hr]
  exact pow_pos hr _

theorem eta_limit : Tendsto (fun r => (powered k m r).η) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Tendsto (fun r : ℝ => r^(k-2*m)) (𝓝[>] 0) (𝓝 0) := by
    have ht := (continuous_id'.pow (k-2*m)).tendsto (0:ℝ)
    simp only [Pi.pow_apply,zero_pow (Nat.sub_pos_of_lt hp.slow).ne'] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨hc.congr' (ScaleLimit.pos.mono fun _ hr => (powered_eta hp.slow hr).symm),
    ScaleLimit.pos.mono fun _ hr => hp.eta_pos hr⟩

theorem parameters : Tendsto (fun r => (r,(powered k m r).η)) (𝓝[>] 0) (𝓝 ((0:ℝ),(0:ℝ))) :=
  (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
    (hp.eta_limit.mono_right nhdsWithin_le_nhds)

end Powers

end Graded
end ReturnLaws
