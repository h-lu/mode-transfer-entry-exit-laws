module

public import Statement
public import Proofs.WindowCurrent
public import Proofs.ExteriorPiece

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The compact angle chart and the physical section parameter -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}


abbrev Angle := ℝ × ℝ × ℝ

def angular (G : Graded n g 0) (k m J : ℕ) (u : Angle) :=
  Real.sin u.2.1 • G.D₀ u.2.2 + Real.cos u.2.1 • G.moving k m J u.1 u.2.2

def sweep (m : ℕ) (c r t : ℝ) : Angle := (r,Real.arctan t,c+r^m*t)
def variation (m : ℕ) (r t : ℝ) := 1/(1+t^2) + r^m

theorem Short.angular_smooth (hs : G.Short k a b) (hx : x ∈ Icc a b) (r y : ℝ) (m J : ℕ) :
    ContDiffAt ℝ ∞ (G.angular k m J) (r,y,x) := by
  have hsin : ContDiffAt ℝ ∞ (fun u : Angle => Real.sin u.2.1) (r,y,x) := by fun_prop
  have hcos : ContDiffAt ℝ ∞ (fun u : Angle => Real.cos u.2.1) (r,y,x) := by fun_prop
  have hd := (hs.diag_smooth.at_point hx).comp (r,y,x)
    (f := fun u : Angle => u.2.2) contDiffAt_snd.snd
  have hu := (hs.moving_smooth hx m J r).comp (r,y,x)
    (f := fun u : Angle => (u.1,u.2.2)) (by fun_prop)
  exact (hsin.smul hd).add (hcos.smul hu)

theorem angular_eq (G : Graded n g 0) (k m J : ℕ) (r t : ℝ) :
    G.angular k m J (sweep m G.c r t) = Real.cos (Real.arctan t) • G.innerModel k m J r t := by
  simp only [angular,sweep,innerModel,smul_add,smul_smul,Real.sin_arctan,Real.cos_arctan,
    div_eq_mul_inv,one_mul,mul_comm t]

theorem Powers.clock (hp : G.Powers k m J a b) (hr : 0 < r)
    (hx : G.c+r^m*t ∈ Icc a b) :
    G.angular k m J (sweep m G.c r t) = Real.cos (Real.arctan t) • G.current k m J r t := by
  rw [angular_eq,current_pos _ _ _ _ hr,hp.scaled hr hx]

theorem Powers.current_smooth (hp : G.Powers k m J a b) (hr : 0 < r)
    (hi : ∀ t ∈ Icc s z, G.c+r^m*t ∈ Icc a b) :
    SmoothNear (G.current k m J r) (Icc s z) := by
  rw [current_pos _ _ _ _ hr]
  apply SmoothNear.of_eventually
  intro t ht
  let π := fun x => ((0:Vec 0),r^k,(powered k m r).x G.c x)
  have hd : ContDiff ℝ ∞ π := by unfold π Scale.x; fun_prop
  have hh : ∀ᶠ q in 𝓝 (π t), ContDiffAt ℝ ∞ (G.reduced J) q :=
    hp.short.reduced_near (hi t ht) J (r^k)
  filter_upwards [(hd.continuous.tendsto t).eventually hh] with x hx
  have hu : ContDiffAt ℝ ∞ (fun t => G.star J 0 (r^k) ((powered k m r).x G.c t)) x :=
    hx.comp x (f := π) hd.contDiffAt
  let D := G.weights (powered k m r).α
  exact (contDiffAt_const (c := 1/(powered k m r).α)).smul
    (((contDiffAt_const (c := D.inverse)).mul
      (hu.sub (contDiffAt_const (c := G.lc • (1:Op g))))).mul (contDiffAt_const (c := D)))

end Graded
end ReturnLaws
