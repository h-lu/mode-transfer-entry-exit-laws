module

public import Statement
public import Proofs.PerronLimit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The invariant graph with the projection fixed at the contact point -/

set_option synthInstance.maxHeartbeats 180000
namespace Perron
variable {n k j i : ℕ} {x e a b r t s ν C D R L M ε σ c d : ℝ}
    {B : Op n} {v : Vec n} {w : Row n}
namespace Scheme
open Split
variable {F : Scheme n} {f g : ℝ → Vec n} {z : Data}
variable (F : Scheme n)

def history (z : Data) (t : ℝ) := (F.H.state z (F.source z) t).2
def graph (z : Data) := F.history z 0
def label (z : Data) (t : ℝ) : Data :=
  ((z.1.1 - t*z.1.2,z.1.2),F.H.w (F.history z t))

theorem center (z : Data) : F.H.w (F.graph z) = z.2 := by
  change F.H.w (z.2 • F.H.v + F.H.past (F.source z) 0) = _
  rw [map_add,map_smul,F.H.wv,F.margin.zero_test (F.source_load z),smul_eq_mul,mul_one,add_zero]

@[simp] theorem label_zero (z : Data) : F.label z 0 = z := by
  rw [label,← graph,center,zero_mul,sub_zero]

theorem graph_cd (hj : j+1 ≤ F.k) : ContDiff ℝ j F.graph := by
  let p := fun i z => F.H.state z (F.iterate i z) 0
  have hu : TendstoUniformly p (fun z => F.H.state z (F.source z) 0) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [(decay_zero (gain F.ν F.C * (2*F.ε) * Real.exp (F.ν*0))).eventually
      (gt_mem_nhds hδ)] with i hi z
    rw [dist_comm,dist_eq_norm]
    exact (F.state_error z i _).trans_lt hi
  have hc : ContDiff ℝ j (fun z => F.H.state z (F.source z) 0) := by
    apply SmoothLimit.smooth hu (fun i => ((F.regular i).state le_rfl).1.of_le
      (by exact_mod_cast hj))
    intro a ha ha'
    have hs := size_pos F.margin.pos
    exact ⟨_,pow_pos (mul_pos hs (Real.exp_pos _)) a,
      fun i => ((F.regular i).state le_rfl).2 a ha (ha'.trans hj)⟩
  exact hc.snd

theorem translate_state (z : Data) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F.H.state (F.label z s) (fun u => F.source z (u+s)) t =
    F.H.state z (F.source z) (t+s) := by
  rw [state,state,label,history,state,F.margin.shift (F.source_load z) ht hs]
  simp only [map_add,map_smul,wv,smul_eq_mul,mul_one,add_smul,project]
  congr 1
  · congr 1; ring
  abel

theorem translated (z : Data) (hs : 0 ≤ s) :
    EqOn (fun u => F.source z (u+s)) (F.source (F.label z s)) (Ici 0) := by
  apply unique ((F.source_load z).shift hs)
  intro t ht
  rw [F.fixed _ (add_nonneg ht hs),step,step,F.translate_state z hs ht]

theorem chart_history (z : Data) (hs : 0 ≤ s) :
    F.graph (F.label z s) = F.history z s := by
  have hh : F.H.past (F.source (F.label z s)) 0 = F.H.past (fun t => F.source z (t+s)) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [← F.translated z hs (Ioi_subset_Ici_self ht)]
  have he : F.H.state (F.label z s) (F.source (F.label z s)) 0 =
      F.H.state z (F.source z) s := by
    have hh' := F.translate_state z hs (le_refl 0)
    rw [zero_add] at hh'
    rw [← hh',state,state,hh]
  rw [graph,history,he]
  rfl


theorem history_slope (z : Data) :
    HasDerivWithinAt (F.history z) (-(F.H.A (F.graph z) + F.source z 0)) (Ici 0) 0 := by
  have hh := (F.margin.derivative (F.source_load z)).const_add (z.2 • F.H.v)
  apply hh.congr_deriv
  rw [graph,history,state,map_add,map_smul,Av,smul_zero,zero_add]

theorem label_slope (z : Data) :
    HasDerivWithinAt (F.label z) (-((z.1.2,0),F.H.w (F.source z 0)) : Data) (Ici 0) 0 := by
  have he := (((hasDerivAt_id' (0:ℝ)).mul_const z.1.2).const_sub z.1.1).prodMk
    (hasDerivAt_const (0:ℝ) z.1.2)
  have ht := he.hasDerivWithinAt.prodMk
    (F.H.w.hasFDerivAt.comp_hasDerivWithinAt 0 (F.history_slope z))
  refine ht.congr_deriv ?_
  simp

theorem invariant (hk : 2 ≤ F.k) (z : Data) :
    fderiv ℝ F.graph z ((z.1.2,0),F.H.w (F.R (z.1,F.graph z))) =
      F.H.A (F.graph z) + F.R (z.1,F.graph z) := by
  have hc := (F.graph_cd (show 1+1 ≤ F.k from hk)).differentiable (by simp)
  have hd := (hc (F.label z 0)).hasFDerivAt.comp_hasDerivWithinAt 0 (F.label_slope z)
  have he := hd.congr (f₁ := F.history z) (fun _ ht => (F.chart_history z ht).symm)
    (F.chart_history z le_rfl).symm
  have hh := (he.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    ((F.history_slope z).derivWithin (uniqueDiffWithinAt_Ici _))
  have h₀ : F.source z 0 = F.R (z.1,F.graph z) := by
    rw [F.fixed z le_rfl,step,graph,history,state]
    simp
  rwa [label_zero,h₀,map_neg,neg_inj] at hh

theorem vanish (hz : ∀ x, F.R (x,0) = 0) (x : ℝ × ℝ) :
    F.graph (x,0) = 0 := by
  have h₀ : Load (fun _ => (0:Vec n)) F.ν 0 :=
    ⟨le_rfl,continuousOn_const,fun _ _ => by simp⟩
  have hu : EqOn (fun _ => (0:Vec n)) (F.source (x,0)) (Ici 0) := by
    apply unique h₀
    intro t _
    simp [step,state,past,hz]
  have he : F.H.past (F.source (x,0)) 0 = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [← hu (Ioi_subset_Ici_self ht),map_zero]
  simp [graph,history,state,he]

end Scheme
end Perron
end ReturnLaws
