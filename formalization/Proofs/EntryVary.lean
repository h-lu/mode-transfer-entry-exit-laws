module

public import Statement
public import Proofs.EntryRange
public import Proofs.LayerExchange

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact differentiated equations for the entrance flow -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk X)


def field (δ : ℝ) : Field (Vec q) (Phase n d) :=
  fun i t e => R.pulse (F.data δ i t e)

theorem field_cd (i : Vec q) (δ t : ℝ) : ContDiff ℝ ∞ (F.field δ i t) :=
  R.pulse_cd.comp ((F.args_cd i δ).comp (f := fun e => (e,t)) (by fun_prop))

theorem w_jet (i : Vec q) (δ e t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => nth j (F.slow δ) i s e) (nth j (F.field δ) i t e).1 t := by
  let g (e t : ℝ) := (F.field δ i t e).1
  have hh := variation_deriv (F.W_cd i δ) (g := g) (fun e => F.w_deriv i δ e t) e j
  have he := congrFun (iter_clm (F.field_cd i δ t) (ContinuousLinearMap.fst ℝ (Vec d) (Vec n)) j) e
  change variation j g e t = (nth j (F.field δ) i t e).1 at he
  rw [he] at hh
  exact hh

theorem y_jet (i : Vec q) (δ e t : ℝ) (j : ℕ) :
    HasDerivAt (fun s => nth j (F.quick δ) i s e) (nth j (F.field δ) i t e).2 t := by
  let g (e t : ℝ) := (F.field δ i t e).2
  have hh := variation_deriv (F.Y_cd i δ) (g := g) (fun e => F.y_deriv i δ e t) e j
  have he := congrFun (iter_clm (F.field_cd i δ t) (ContinuousLinearMap.snd ℝ (Vec d) (Vec n)) j) e
  change variation j g e t = (nth j (F.field δ) i t e).2 at he
  rw [he] at hh
  exact hh

theorem w_jet_zero (i : Vec q) (δ e : ℝ) (k : ℕ) :
    nth (k+1) (F.slow δ) i 0 e = 0 := by
  rw [nth,show F.slow δ i 0 = fun _ => (D i).w₀ from funext (F.start_w i δ)]
  simp [iteratedDeriv_const]

theorem y_jet_zero (i : Vec q) (δ e : ℝ) (k : ℕ) :
    nth (k+1) (F.quick δ) i 0 e = 0 := by
  rw [nth,show F.quick δ i 0 = fun _ => δ • (D i).θ from funext (F.start_y i δ)]
  simp [iteratedDeriv_const]

def coupling (δ : ℝ) : Field (Vec q) ((Site q d × Vec n) →L[ℝ] Phase n d) :=
  fun i t e => Layer.linear R.force (F.data δ) i t e - Layer.linear R.force (F.rest δ) i t e

def external (D : Vec q → Passage n d m) (X : ℝ → ℝ) (j : ℕ) :
    Field (Vec q) (Site q d × Vec n) :=
  fun i t e => ((nth j (location D X) i t e,0),0)

def source (δ : ℝ) (k : ℕ) : Field (Vec q) (Phase n d) :=
  fun i t e => F.coupling δ i t e (external D X (k+1) i t e) +
    (defect k R.force (F.data δ) i t e - defect k R.force (F.rest δ) i t e)

theorem matrix_apply (i : Vec q) (δ t e : ℝ) (y : Vec n) :
    (Layer.linear R.force (F.data δ) i t e (0,y)).2 = R.matrix (F.data δ i t e) y := by
  let z := F.data δ i t e
  let G (y : Vec n) := (z.1,y)
  have hg := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk
    (hasFDerivAt_id (𝕜 := ℝ) z.2)
  have hh := ((R.force_cd.differentiable (by simp) z).hasFDerivAt.comp
    (f := G) z.2 hg).snd
  exact (DFunLike.congr_fun hh.fderiv y).symm

theorem split (B D' : (Site q d × Vec n) →L[ℝ] Phase n d)
    (z : Place q) (u : Vec d) (y : Vec n) (h : Phase n d) :
    B ((z,u),y) - D' ((z,u),0) + h =
      B (0,y) + ((B - D') ((0,u),0) + ((B - D') ((z,0),0) + h)) := by
  have h₁ : ((z,u),y) = ((0:Site q d),y) + (((0:Place q),u),(0:Vec n)) +
      ((z,0),0) := by simp
  have h₂ : ((z,u),(0:Vec n)) = (((0:Place q),u),(0:Vec n)) + ((z,0),0) := by simp
  rw [h₁,h₂,map_add,map_add,map_add,sub_apply,sub_apply]
  abel

theorem field_split (hb : BoundedStop X) (hi : i ∈ K) (ht : 0 ≤ t)
    (he : e ∈ H.zone.params) (k : ℕ) :
    nth (k+1) (F.field δ) i t e =
      Layer.linear R.force (F.data δ) i t e (0,nth (k+1) (F.quick δ) i t e) +
      (F.coupling δ i t e ((0,nth (k+1) (F.slow δ) i t e),0) + F.source δ k i t e) := by
  have hl := (F.location_jet hb 0).smooth
  have hu : Smooth H.zone (fun i t e => (location D X i t e,F.slow δ i t e)) :=
    fun _ hi _ ht _ he => (hl _ hi _ ht _ he).prodMk (F.slow_smooth δ _ hi _ ht _ he)
  have hv : Smooth H.zone (F.data δ) :=
    fun _ hi _ ht _ he => (hu _ hi _ ht _ he).prodMk (F.quick_smooth δ _ hi _ ht _ he)
  have hz : Smooth H.zone (fun _ _ _ => (0:Vec n)) := fun _ _ _ _ _ _ => contDiffAt_const
  have hg : Smooth H.zone (F.rest δ) :=
    fun _ hi _ ht _ he => (hu _ hi _ ht _ he).prodMk (hz _ hi _ ht _ he)
  have h₁ := nth_pair hu (F.quick_smooth δ) hi ht he (k+1)
  have h₂ := nth_pair hu hz hi ht he (k+1)
  rw [nth_pair hl (F.slow_smooth δ) hi ht he] at h₁ h₂
  have h₃ : nth (k+1) (fun (_ : Vec q) (_ _ : ℝ) => (0:Vec n)) i t e = 0 := by
    simp [nth]
  rw [h₃] at h₂
  have hh := nth_defect hv hg R.force_cd hi ht he k
  change nth (k+1) (F.data δ) i t e = _ at h₁
  change nth (k+1) (F.rest δ) i t e = _ at h₂
  rw [h₁,h₂] at hh
  exact hh.trans (split _ _ _ _ _ _)

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
