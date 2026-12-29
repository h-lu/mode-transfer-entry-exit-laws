module

public import Statement
public import Proofs.FlowVariation
public import Proofs.ContactObservation

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Local nonlinear shooting with the exact prescribed initial section -/

set_option synthInstance.maxHeartbeats 160000
namespace Shot
variable {s : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool}
    {a b e d t u x y z C K L M r T δ ξ : ℝ}

def rhs (S : Shot s) (e _p x : ℝ) (y : Vec s) := (1/e) • S.D.field x y e

def right (S : Shot s) := S.D.X S.T₁

def Tube (S : Shot s) := Icc S.start S.right ×ˢ Metric.closedBall (0 : Vec s) S.δ

structure Model (S : Shot s) (e : ℝ) where
  flow : Flow.Solver (S.rhs e)
  cover : ∀ x ∈ Icc S.start S.right, ∀ y, ‖y‖ ≤ S.δ → ((0:ℝ),x,y) ∈ flow.U

theorem model (h :
    SmoothNear (fun z : ℝ × Vec s => S.D.field z.1 z.2 e) S.Tube) :
    Nonempty (S.Model e) := by
  have hK := isCompact_singleton (x := (0:ℝ)) |>.prod
    (isCompact_Icc (a := S.start) (b := S.right) |>.prod (isCompact_closedBall (0 : Vec s) S.δ))
  have hs : SmoothNear (fun z : ℝ × ℝ × Vec s => S.rhs e z.1 z.2.1 z.2.2) ({0} ×ˢ S.Tube) := by
    obtain ⟨U,hU,hh,hd⟩ := h
    refine ⟨Prod.snd ⁻¹' U,hU.preimage continuous_snd,fun _ hz => hh hz.2,?_⟩
    exact (contDiffOn_const (c := 1/e)).smul (hd.comp (s := (Prod.snd : ℝ × ℝ × Vec s → _) ⁻¹' U)
      contDiffOn_snd (fun _ hx => hx))
  obtain ⟨F,hF⟩ := Flow.solver hK hs
  exact ⟨⟨F,fun x hx y hy => hF ⟨rfl,hx,by simpa using hy⟩⟩⟩

theorem data_hom (S : Shot s) (e d t : ℝ) :
    S.data e (d*t) = t • S.data e d := by
  unfold data M
  split_ifs
  · rw [smul_smul]
    congr 1
    ring
  rw [smul_smul]
  congr 1
  ring

def ray (S : Shot s) (e d t : ℝ) := S.data e (d*Real.exp t)

theorem ray_eq (S : Shot s) (e d : ℝ) :
    S.ray e d = fun t => Real.exp t • S.data e d :=
  funext fun _ => S.data_hom _ _ _

theorem ray_cd (S : Shot s) (e d : ℝ) : ContDiff ℝ ∞ (S.ray e d) := by
  rw [S.ray_eq]
  fun_prop

theorem ray_zero (S : Shot s) (e d : ℝ) : S.ray e d 0 = S.data e d := by
  simp [ray]

theorem ray_deriv (S : Shot s) (e d : ℝ) : deriv (S.ray e d) 0 = S.data e d := by
  rw [S.ray_eq,((Real.hasDerivAt_exp _).smul_const _).deriv,Real.exp_zero,one_smul]

namespace Model
variable (F : S.Model e)

def path (d : ℝ) := F.flow.run 0 S.start (S.data e d)
def tangent (d : ℝ) := F.flow.lift 0 S.start (S.ray e d) 0
def Valid (d x : ℝ) := F.flow.Valid 0 S.start (S.data e d) x
def Safe (d x : ℝ) :=
  x ∈ Icc S.start S.right ∧ ∀ t ∈ Icc S.start x, ‖F.path d t‖ ≤ S.δ

theorem init (d : ℝ) : F.path d S.start = S.data e d := F.flow.init _ _ _

theorem tangent_init (d : ℝ) : F.tangent d S.start = S.data e d := by
  rw [tangent,F.flow.lift_init,S.ray_deriv]

theorem cont (d : ℝ) : Continuous (F.path d) :=
  continuous_iff_continuousAt.mpr fun t => (F.flow.ode 0 S.start _ t).continuousAt

variable {F}

theorem Safe.valid (h : F.Safe d x) : F.Valid d x := by
  intro t ht
  rw [uIcc_of_le h.1.1] at ht
  exact F.cover _ ⟨ht.1,ht.2.trans h.1.2⟩ _ (h.2 _ ht)

theorem Valid.ivp (h : F.Valid d x) : S.IVP e d x (F.path d) :=
  ⟨F.init d,fun _ ht => Flow.Solver.Valid.deriv h ht⟩

theorem Valid.eq (h : F.Valid d x) : S.y e d x = F.path d x := by
  have h₀ := Classical.epsilon_spec (p := S.IVP e d x) ⟨F.path d,h.ivp⟩
  exact Flow.Solver.Valid.identify h h₀.1 h₀.2 right_mem_uIcc


theorem Valid.mono (h : F.Valid d x) (ht : t ∈ uIcc S.start x) : F.Valid d t :=
  Flow.Solver.Valid.mono h ht

theorem valid_open (F : S.Model e) (d : ℝ) :
    IsOpen {z : ℝ × ℝ | F.Valid (d*Real.exp z.1) z.2} :=
  F.flow.valid_open.preimage
    (show Continuous (fun z : ℝ × ℝ => ((0:ℝ),S.start,S.ray e d z.1,z.2)) from
      continuous_const.prodMk (continuous_const.prodMk
        (((S.ray_cd e d).continuous.comp continuous_fst).prodMk continuous_snd)))

theorem Valid.near (h : F.Valid d x) : ∀ᶠ z in 𝓝 ((0:ℝ),x),
    F.Valid (d*Real.exp z.1) z.2 :=
  (F.valid_open d).eventually_mem (by simpa using h)

theorem Valid.path_eq (h : F.Valid d x) : S.y e d =ᶠ[𝓝 x] F.path d := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 x) (𝓝 (0,x)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually h.near] with t ht'
  exact (show F.Valid d t by simpa using ht').eq

theorem Valid.variation_eq (h : F.Valid d x) : S.variation e d x = F.tangent d x := by
  have ht : Tendsto (fun r : ℝ => (r,x)) (𝓝 0) (𝓝 (0,x)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact Filter.EventuallyEq.deriv_eq
    (show (fun r => S.y e (d*Real.exp r) x) =ᶠ[𝓝 0] (fun r => F.path (d*Real.exp r) x)
      from (ht.eventually h.near).mono fun _ ht' => ht'.eq)

theorem Valid.tangent_eq (h : F.Valid d x) : S.variation e d =ᶠ[𝓝 x] F.tangent d := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 x) (𝓝 (0,x)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually h.near] with t ht'
  exact (show F.Valid d t by simpa using ht').variation_eq

theorem Valid.deriv (h : F.Valid d x) :
    HasDerivAt (S.y e d) (S.rhs e 0 x (S.y e d x)) x := by
  rw [h.eq]
  exact (h.ivp.2 _ right_mem_uIcc).congr_of_eventuallyEq h.path_eq

theorem Valid.linear (h : F.Valid d x) :
    HasDerivAt (S.variation e d)
      (fderiv ℝ (S.rhs e 0 x) (S.y e d x) (S.variation e d x)) x := by
  have hv : F.flow.Valid 0 S.start (S.ray e d 0) x := by rw [S.ray_zero]; exact h
  have hs := hv.linearized (S.ray_cd e d) right_mem_uIcc
  rw [S.ray_zero] at hs
  rw [h.eq,h.variation_eq]
  exact hs.congr_of_eventuallyEq h.tangent_eq

theorem Valid.lives (h : F.Valid d x) (hx : S.start ≤ x) : S.Lives e d x := by
  have h₀ := h.mono left_mem_uIcc
  refine ⟨hx,⟨h₀.eq.trans (F.init d),fun _ ht => (h.mono ht).deriv⟩,?_,?_⟩
  · intro Y hY t ht
    rw [← uIcc_of_le hx] at ht
    exact (Flow.Solver.Valid.identify h hY.1 hY.2 ht).trans (h.mono ht).eq.symm
  refine ⟨_,F.valid_open d,?_,?_⟩
  · rintro ⟨r,t⟩ ⟨hr,ht⟩
    change r = 0 at hr
    subst r
    rw [← uIcc_of_le hx] at ht
    change F.Valid (d*Real.exp 0) t
    simpa using h.mono ht
  exact (F.flow.run_cd 0 S.start (S.ray_cd e d)).contDiffOn.congr (fun _ hz => hz.eq)

end Model
end Shot
end ReturnLaws

