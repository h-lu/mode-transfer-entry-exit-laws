module

public import Statement
public import Proofs.EntryWeighted
public import Proofs.OrderedIntegral

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform negativity away from entry for compact families of fixed cuts -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

theorem Rate.action_cont (h : P.Rate e η) : ContinuousOn (P.action e) (Icc P.a P.v) := by
  rw [← uIcc_of_le h.ordered]
  exact intervalIntegral.continuousOn_primitive_interval' h.integrable left_mem_uIcc

theorem Rate.weighted_cont (h : P.Rate e η) (hy : ContinuousOn Y (Icc P.a P.v)) :
    ContinuousOn (weighted e (P.action e) Y) (Icc P.a P.v) :=
  ((h.action_cont.neg.div_const e).rexp).smul hy

namespace Base
variable (h : Base K D γ)
include h

theorem S_cont : ContinuousOn (fun z => (D z.1).S z.2) (sites K D) := by
  let a := fun z : Vec q × ℝ => (D z.1).a
  let f := fun (z : Vec q × ℝ) (t : ℝ) => (D z.1).lam (a z + (z.2-a z)*t)
  have ha : ContinuousOn a (sites K D) :=
    h.entry_cont.comp continuousOn_fst (fun _ hz => hz.1)
  have hw := (continuousOn_snd (s := sites K D)).sub ha
  have hc : ContinuousOn f.uncurry (sites K D ×ˢ Icc 0 1) := by
    have ha' := ha.comp (continuousOn_fst (s := sites K D ×ˢ Icc (0:ℝ) 1)) (fun _ hz => hz.1)
    have hw' := hw.comp (continuousOn_fst (s := sites K D ×ˢ Icc (0:ℝ) 1)) (fun _ hz => hz.1)
    apply h.lam_cont.comp (continuousOn_fst.fst.prodMk (ha'.add (hw'.mul continuousOn_snd)))
    intro z hz
    have hh : a z.1 ≤ z.1.2 := hz.1.2.1
    refine ⟨hz.1.1,le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hh) hz.2.1),?_⟩
    have ht := mul_le_of_le_one_right (sub_nonneg.mpr hh) hz.2.2
    change a z.1 + (z.1.2-a z.1)*z.2 ≤ _
    exact le_trans (by linarith only [ht] : _ ≤ z.1.2) hz.1.2.2
  have hh := param_integral (left_mem_Icc.mpr zero_le_one) (continuousOn_const (c := (1:ℝ)))
    (fun _ _ => right_mem_Icc.mpr zero_le_one) hc
  apply (hw.smul hh).congr
  intro z _
  change (D z.1).S z.2 = (z.2-a z) • ∫ s in (0:ℝ)..1, (D z.1).lam (a z+(z.2-a z)*s)
  rw [intervalIntegral.smul_integral_comp_mul_left (fun u => (D z.1).lam (a z+u)),mul_zero,mul_one,
    intervalIntegral.integral_comp_add_left,add_zero,add_sub_cancel]
  rfl

theorem negative (hl : 0 < l) (hs : ∀ i ∈ K, (D i).Short X l) :
    ∃ c > 0, ∀ i ∈ K, ∀ x ∈ Icc ((D i).a+l) (D i).u, (D i).S x < -c := by
  let T := strip K (fun i => (D i).a+l) (fun i => (D i).u)
  have hk : IsCompact T := strip_compact h.compact (h.entry_cont.add continuousOn_const)
    h.u (fun i hi => (hs i hi).section_lt.le)
  have ht : T ⊆ sites K D := fun z hz =>
    ⟨hz.1,(le_add_of_nonneg_right hl.le).trans hz.2.1,
      hz.2.2.trans (h.entry _ hz.1).uv⟩
  obtain ⟨c,hc,hb⟩ := compact_positive hk (h.S_cont.neg.mono ht)
    (fun z hz => neg_pos.mpr ((h.entry _ hz.1).action_neg
      ⟨(lt_add_of_pos_right _ hl).trans_le hz.2.1,hz.2.2⟩))
  exact ⟨c,hc,fun i hi x hx => lt_neg.mpr (hb (i,x) ⟨hi,hx⟩)⟩

theorem margin (hl : 0 < l) (hs : ∀ i ∈ K, (D i).Short X l) (hσ : 0 < σ) :
    ∃ η > 0, 8*η ≤ σ ∧ Small fun e => ∀ i ∈ K, let P := D i
      P.Rate e η ∧ ∀ x ∈ Icc (P.a+l) P.u, P.action e x ≤ -(8*η) := by
  obtain ⟨c,hc,hb⟩ := h.negative hl hs
  let η := min c σ / 9
  have hp : 0 < η := by unfold η; positivity
  have hn : 9*η ≤ c := by unfold η; linarith [min_le_left c σ]
  refine ⟨η,hp,by unfold η; linarith [min_le_right c σ],?_⟩
  filter_upwards [h.norms hp] with e he i hi
  refine ⟨he i hi,fun x hx => ?_⟩
  have hx' : x ∈ Icc (D i).a (D i).v :=
    ⟨(le_add_of_nonneg_right hl.le).trans hx.1,hx.2.trans (h.entry _ hi).uv⟩
  linarith only [hn,hb i hi x hx,(abs_le.mp ((he i hi).action_close hx')).2]

end Base

end Passage
end ReturnLaws
