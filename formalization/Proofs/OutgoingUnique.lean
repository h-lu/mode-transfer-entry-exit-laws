module

public import Statement
public import Proofs.OutgoingHit
public import Proofs.OutgoingPast
public import Proofs.FlowUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Rigidity of the past coefficient for arbitrary competing frozen orbits -/

set_option synthInstance.maxHeartbeats 180000
namespace Outgoing
open Lyapunov Perron Asymptotics
variable {n : ℕ} {A : Op n} {f g : ℝ → Vec n} {x t s a b K r l d C M : ℝ}

theorem rigid {v : Vec n → Vec n} {L : ℝ≥0} {p : ℝ → Vec n}
    (hd : HasStrictFDerivAt v A 0) (hl : LipschitzWith L v) (hr : absc A < r)
    (hp : Tendsto p atBot (𝓝 0)) (hr' : 0 < r)
    (hf : (fun t => f t - p t) =O[atBot] (fun t => Real.exp (r*t)))
    (hg : (fun t => g t - p t) =O[atBot] (fun t => Real.exp (r*t)))
    (h₁ : ∀ t ≤ s, HasDerivAt f (v (f t)) t) (h₂ : ∀ t ≤ s, HasDerivAt g (v (g t)) t) :
    f s = g s := by
  obtain ⟨d,ha,hb⟩ := exists_between hr
  obtain ⟨K,hk⟩ := metric A ha
  have ht := tolerance_pos hk.pos
  obtain ⟨U,hU,hu⟩ := hd.approximates_deriv_on_nhds
    (c := ⟨tolerance K,ht.le⟩) (Or.inr ht)
  have he : Tendsto (fun t => Real.exp (r*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hr')
  have hf' : Tendsto f atBot (𝓝 0) := by
    simpa using (hf.trans_tendsto he).add hp
  have hg' : Tendsto g atBot (𝓝 0) := by
    simpa using (hg.trans_tendsto he).add hp
  obtain ⟨a,ha⟩ := eventually_atBot.mp
    ((eventually_le_atBot s).and ((hf'.eventually hU).and (hg'.eventually hU)))
  have has := (ha _ le_rfl).1
  have ho : (fun t => f t - g t) =O[atBot] (fun t => Real.exp (r*t)) := by
    simpa only [sub_sub_sub_cancel_right] using hf.sub hg
  have hz : f a = g a := by
    apply sub_eq_zero.mp
    apply past_zero hk hb ho
    intro t ht
    obtain ⟨hs,hm,hn⟩ := ha t ht
    exact ⟨_,(h₁ t hs).sub (h₂ t hs),hu _ hm _ hn⟩
  apply Flow.ivp_unique (v := fun _ => v) (fun _ => hl) hz
  · rw [uIcc_of_le has]; exact fun t ht => h₁ t ht.2
  rw [uIcc_of_le has]; exact fun t ht => h₂ t ht.2

end Outgoing
set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}
variable {a : Launch q n d} {u : Launch q n d × ℝ}

namespace Hit
variable (h : R.Hit r M δ i x σ)
include h

theorem tube : δ < ρ := by
  have he := h.frozen.2.2.1
  exact he.symm.trans_lt (h.regular le_rfl).small

theorem fast_eq {y : Vec n} (hy : ‖y‖ ≤ δ) :
    (R.pulse ((axis D i x).1,y)).2 = (D i).F x (D i).w₀ y 0 :=
  congrArg (fun z => z.2.2) (R.excess_actual h.index (h.side.entry.finish h.join_mem).1
    (left_mem_Icc.mpr R.radius.le) (mem_closedBall_self R.radius.le)
    (mem_closedBall_zero_iff.mpr (hy.trans h.tube.le)))

theorem common {Z W : ExitPath n} (hz : (D i).FrozenExit δ x σ Z)
    (hw : (D i).FrozenExit δ x σ W) (ht : t ≤ Z.2) (ht' : t ≤ W.2) : Z.1 t = W.1 t := by
  let P := D i
  let v := fun y => (R.pulse ((axis D i x).1,y)).2
  obtain ⟨L,hL⟩ := R.pulse_lip
  have hl := LipschitzWith.prod_snd.comp (hL.comp
    ((LipschitzWith.const (α := Vec n) (axis D i x).1).prodMk LipschitzWith.id))
  have hd : HasStrictFDerivAt v (P.A₀ x) 0 := by
    let f := R.component (anchor D (i,x))
    have hc : ContDiff ℝ ∞ f :=
      R.component_cd.comp (f := fun y => (anchor D (i,x),y)) (by fun_prop)
    rw [show P.A₀ x = fderiv ℝ f 0 from R.base_eq h.index (h.side.entry.finish h.join_mem).1]
    exact (hc.contDiffAt.hasStrictFDerivAt_fderiv (by simp)).sub_const (f 0)
  have hh {Z : ExitPath n} (hf : P.FrozenExit δ x σ Z) (hs : t ≤ Z.2) :
      ∀ u ≤ t, HasDerivAt Z.1 (v (Z.1 u)) u := by
    intro u hu
    have hm : ‖Z.1 u‖ ≤ δ := by
      rcases (hu.trans hs).eq_or_lt with he|he
      · rw [he,hf.2.2.1]
      exact (hf.2.2.2 _ he).le
    rw [show v (Z.1 u) = P.F x P.w₀ (Z.1 u) 0 from h.fast_eq hm]
    exact hf.1 _ (hu.trans hs)
  have hp : Tendsto (fun u => (σ*Real.exp (P.lam x*u)) • P.r x) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot h.rate)).const_mul σ).smul_const (P.r x)
  have hr : 0 < P.lam x := h.rate
  exact Outgoing.rigid hd hl (show absc (P.A₀ x) < 2*P.lam x by
    change P.lam x < 2*P.lam x; linarith) hp (by positivity) hz.2.1 hw.2.1 (hh hz ht) (hh hw ht')

theorem unique {Z W : ExitPath n} (hz : (D i).FrozenExit δ x σ Z)
    (hw : (D i).FrozenExit δ x σ W) : Z.2 = W.2 ∧ EqOn Z.1 W.1 (Iic W.2) := by
  have hle {Y T : ExitPath n} (hy : (D i).FrozenExit δ x σ Y)
      (ht : (D i).FrozenExit δ x σ T) : T.2 ≤ Y.2 := by
    by_contra! he
    have hn := ht.2.2.2 _ he
    rw [← h.common hy ht le_rfl he.le,hy.2.2.1] at hn
    exact lt_irrefl _ hn
  exact ⟨le_antisymm (hle hw hz) (hle hz hw),fun _ ht =>
    h.common hz hw ((show _ ≤ W.2 from ht).trans (hle hz hw)) ht⟩

theorem selected : (D i).FrozenExit δ x σ ((D i).out δ x σ) :=
  Classical.epsilon_spec ⟨_,h.frozen⟩

theorem chosen :
    ((D i).out δ x σ).2 = (R.course r δ i x σ).2 ∧
    EqOn ((D i).out δ x σ).1 (R.lane i x σ) (Iic (R.course r δ i x σ).2) :=
  h.unique h.selected h.frozen

end Hit

end Plant
end Passage
end ReturnLaws
