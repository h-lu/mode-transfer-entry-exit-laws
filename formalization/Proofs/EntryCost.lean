module

public import Statement
public import Proofs.EntrySignal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Physical clock and displacement integrals along a stopped path -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}


def excess (R : Plant K D γ ρ) (z : Site q d × Vec n) :=
  R.φ (input z.1 z.2) - R.φ (input z.1 0)

theorem excess_cd (R : Plant K D γ ρ) : ContDiff ℝ ∞ R.excess :=
  (R.smooth.comp (f := fun z : Site q d × Vec n => input z.1 z.2) (by unfold input; fun_prop)).sub
    (R.smooth.comp (f := fun z : Site q d × Vec n => input z.1 0) (by unfold input; fun_prop))

theorem excess_actual (R : Plant K D γ ρ) (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (he : e ∈ Icc 0 ρ) (hw : w ∈ closedBall (D i).w₀ ρ) (hy : y ∈ closedBall (0:Vec n) ρ) :
    R.excess (point D i x e w,y) = ((D i).k x w y e - (D i).k x w 0 e,
      (D i).G x w y e,(D i).F x w y e) := by
  have h₁ := (R.chart _ hi).2 w hw e he |>.2 x hx
  have ha := R.agrees i hi x hx w hw
  have he' : e ∈ Icc (-ρ) ρ := ⟨(neg_nonpos.mpr R.radius.le).trans he.1,he.2⟩
  change R.φ (address D i x w y e) - R.φ (address D i x w 0 e) = _
  rw [ha y hy e he',ha _ (mem_closedBall_self R.radius.le) e he']
  simp [h₁.2.2.1,h₁.2.2.2]

namespace Gauge
variable {H : R.Gauge}

theorem excess_le (H : R.Gauge) (z : Site q d × Vec n) :
    ‖R.excess z‖ ≤ H.L * ‖z.2‖ := by
  apply (H.lip (input z.1 z.2) (input z.1 0)).trans
  rw [← dist_eq_norm]
  simp [input,Prod.dist_eq]

namespace Walk
variable (F : H.Walk X)

def cost (i : Vec q) (δ e t : ℝ) := R.excess (F.args i δ e t)

theorem cost_cd (i : Vec q) (δ : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (F.cost i δ)) := R.excess_cd.comp (F.args_cd i δ)

theorem cost_le (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) (ht : 0 ≤ t) :
    ‖F.cost i δ e t‖ ≤ H.L*(2*H.M*δ)*Real.exp (-H.μ*t) := by
  rw [mul_assoc]
  exact (H.excess_le (F.args i δ e t)).trans
    (mul_le_mul_of_nonneg_left (F.damped hi hδ he ht) H.Lpos.le)

theorem cost_integrable (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) :
    IntegrableOn (F.cost i δ e) (Ici 0) :=
  Layer.integrable H.damping ((F.cost_cd i δ).continuous.comp (f := fun t => (e,t))
    (by fun_prop)).continuousOn (fun _ ht => F.cost_le hi hδ he ht)

def displacement (i : Vec q) (δ e : ℝ) := ∫ t in Ici (0:ℝ), (F.cost i δ e t).2.1

theorem terminal_eq (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) :
    F.terminal i δ e = (D i).w₀ + e • F.displacement i δ e := by
  have hh := (F.w_limit hi hδ he).2 0 le_rfl
  rw [F.start_w] at hh
  have hw (t) : (R.pulse (F.args i δ e t)).1 = e • (F.cost i δ e t).2.1 := by
    change e • (R.φ (input (F.args i δ e t).1 (F.Y i δ e t))).2.1 -
      e • (R.φ (input (F.args i δ e t).1 0)).2.1 = _
    rw [← smul_sub]
    rfl
  simp only [hw,integral_smul] at hh
  exact (sub_eq_iff_eq_add'.mp hh.symm)

theorem cost_zero (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) (ht : 0 ≤ t) :
    F.cost i δ 0 t =
      ((D i).k (D i).a (D i).w₀ ((D i).frozen δ t) 0 - (D i).k₀ (D i).a,
       (D i).G (D i).a (D i).w₀ ((D i).frozen δ t) 0,
       (D i).F (D i).a (D i).w₀ ((D i).frozen δ t) 0) := by
  have he : |(0:ℝ)| ≤ H.r := by simpa using H.radius.le
  rw [cost,args,loc,zero_mul,hx,add_zero,F.zero_w hi hδ ht,F.frozen_eq hi hδ hx ht]
  exact R.excess_actual hi (left_mem_Icc.mpr (R.base.entry i hi).order.le)
    (left_mem_Icc.mpr R.radius.le) (mem_closedBall_self R.radius.le)
    (ball_subset_closedBall (F.tube hi hδ he ht).2)

theorem displacement_zero (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) :
    F.displacement i δ 0 = (D i).shift δ :=
  setIntegral_congr_fun measurableSet_Ici (fun _ ht => congrArg (fun p => p.2.1)
    (F.cost_zero hi hδ hx ht))

include F in
theorem frozen_integrable (hi : i ∈ K) (hδ : H.Tiny δ) (hx : X 0 = 0) :
    let P := D i
    IntegrableOn (fun t => P.G P.a P.w₀ (P.frozen δ t) 0) (Ici 0) ∧
      IntegrableOn (fun t => P.k P.a P.w₀ (P.frozen δ t) 0 - P.k₀ P.a) (Ici 0) := by
  have hh := F.cost_integrable hi hδ (show |(0:ℝ)| ≤ H.r from by simpa using H.radius.le)
  exact ⟨IntegrableOn.congr_fun hh.snd.fst (fun _ ht => congrArg (fun p => p.2.1)
    (F.cost_zero hi hδ hx ht)) measurableSet_Ici,
    IntegrableOn.congr_fun hh.fst (fun _ ht => congrArg Prod.fst
    (F.cost_zero hi hδ hx ht)) measurableSet_Ici⟩

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
