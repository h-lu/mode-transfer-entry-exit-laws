module

public import Statement
public import Proofs.LayerExpansion
public import Proofs.AdjointPhysical

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Chain rule for the displaced matrix and the clock at every section -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem displaced_deriv {f g : Vec d → ℝ → E} {w₀ w₁ : Vec d} {W : ℝ → Vec d}
    (hρ : 0 < ρ) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (ha : ∀ w ∈ closedBall w₀ ρ, ∀ e ∈ Icc (-ρ) ρ, f w e = g w e)
    (hW : W 0 = w₀) (hd : HasDerivAt W w₁ 0) :
    HasDerivAt (fun e => g (W e) e)
      (deriv (f w₀) 0 + fderiv ℝ (fun w => f w 0) w₀ w₁) 0 := by
  let D := fderiv ℝ (Function.uncurry g) (w₀,0)
  have hD : HasFDerivAt (Function.uncurry g) D (w₀,0) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h₁ : HasDerivAt (f w₀) (D (0,1)) 0 := by
    apply (show HasDerivAt (g w₀) (D (0,1)) 0 from hD.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) w₀).prodMk (hasDerivAt_id' _))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hρ) hρ] with e he
    exact ha _ (mem_closedBall_self hρ.le) _ he
  have h₂ : fderiv ℝ (fun w => f w 0) w₀ w₁ = D (w₁,0) := by
    have h : (fun w => f w 0) =ᶠ[𝓝 w₀] fun w => g w 0 := by
      filter_upwards [closedBall_mem_nhds w₀ hρ] with w hw
      exact ha _ hw _ ⟨neg_nonpos.mpr hρ.le,hρ.le⟩
    have hu := (hasFDerivAt_id (𝕜 := ℝ) w₀).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) w₀)
    rw [h.fderiv_eq]
    exact DFunLike.congr_fun (hD.comp w₀ hu).fderiv _
  have hd' : HasFDerivAt (Function.uncurry g) D (W 0,0) := by rwa [hW]
  rw [h₁.deriv,h₂,← map_add,show ((0,1) : Vec d × ℝ)+(w₁,0) = (w₁,1) by simp]
  exact hd'.comp_hasDerivAt 0 (f := fun e => (W e,e)) (hd.prodMk (hasDerivAt_id' 0))

def gaugeValue (R : Plant K D γ ρ) (z : Input q n d) :=
  (z.2.2.1,R.linear z,(R.φ z).1)

theorem gaugeValue_cd (R : Plant K D γ ρ) : ContDiff ℝ ∞ R.gaugeValue :=
  contDiff_snd.snd.fst.prodMk (R.linear_cd.prodMk R.smooth.fst)

namespace Gauge
variable {H : R.Gauge}
open Layer
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def curve (δ : ℝ) (i : Vec q) (x e : ℝ) :=
  R.gaugeValue (address D i x (F.terminal i δ e) 0 e)

theorem curve_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (ht : x ∈ Icc (D i).a (D i).v) (he : e ∈ Icc 0 H.r) :
    let P := D i
    F.curve δ i x e = (P.star X δ e,P.A X δ e x,P.k x (P.star X δ e) 0 e) := by
  have he' : |e| ≤ H.r := by rw [abs_of_nonneg he.1]; exact he.2
  have h := R.agrees _ hi _ ht _ (F.terminal_near hi hδ he') 0
    (mem_closedBall_self R.radius.le) e (abs_le.mp (he'.trans H.sub))
  dsimp only
  rw [curve,gaugeValue,h,F.selected_star hi hδ hx he]
  exact Prod.ext rfl (Prod.ext (F.model_eq hi hδ hx ht he) rfl)

theorem curve_zero (hi : i ∈ K) (hδ : H.Tiny δ)
    (ht : x ∈ Icc (D i).a (D i).v) :
    F.curve δ i x 0 = ((D i).w₀,(D i).A₀ x,(D i).k₀ x) := by
  rw [curve,F.zero_terminal hi hδ,gaugeValue,R.base_eq hi ht,
    R.agrees _ hi _ ht _ (mem_closedBall_self R.radius.le) _
      (mem_closedBall_self R.radius.le) _ ⟨neg_nonpos.mpr R.radius.le,R.radius.le⟩]
  rfl

theorem curve_deriv (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (ht : x ∈ Icc (D i).a (D i).v) :
    HasDerivAt (F.curve δ i x) ((D i).shift δ,(D i).A₁ δ x,(D i).k₁ δ x) 0 := by
  have hW := F.zero_terminal hi hδ
  have h := F.terminal_deriv hi hδ (Stop.reflect_jet H.radius hx)
    ((Stop.pos_arg X le_rfl).trans hx.zero)
  have hc : ContDiff ℝ ∞ (fun z : Vec d × ℝ => address D i x z.1 0 z.2) := by
    unfold address; fun_prop
  have h₁ := displaced_deriv (f := (D i).lin x)
    (g := fun w e => R.linear (address D i x w 0 e))
    R.radius (R.linear_cd.comp hc)
    (fun _ hw _ he => R.linear_eq hi ht hw he) hW h
  have h₂ := displaced_deriv (f := fun w => (D i).k x w 0)
    (g := fun w e => (R.φ (address D i x w 0 e)).1)
    R.radius (R.smooth.fst.comp hc)
    (fun _ hw _ he => congrArg Prod.fst (R.agrees _ hi _ ht _ hw _
      (mem_closedBall_self R.radius.le) _ he).symm) hW h
  exact h.prodMk (h₁.prodMk h₂)

include F in
theorem evolves (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (he : e ∈ Icc 0 H.r) :
    Evolves ((D i).A X δ e) e (D i).a (D i).v := by
  apply evolves_of_continuous
  have he' : |e| ≤ H.r := by rw [abs_of_nonneg he.1]; exact he.2
  unfold A
  rw [F.selected_star hi hδ hx he]
  exact R.lin_cont hi (F.terminal_near hi hδ he') (abs_le.mp (he'.trans H.sub))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
