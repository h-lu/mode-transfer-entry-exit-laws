module

public import Statement
public import Proofs.GraphRaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The local graph in an independently varying row coordinate -/

set_option synthInstance.maxHeartbeats 180000
namespace Feedback
open Perron
variable {s j p i k : ℕ} {D : Feedback s} {fromU : Bool}
    {a b e d t u x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
    {V : Data → Vec s}

structure Centered (D : Feedback s) (j : ℕ) (V : Data → Vec s) : Prop where
  smooth : ContDiff ℝ j V
  axis : ∀ x, V (x,0) = 0
  proj : ∀ z, D.l₀ D.P.b (V z) = z.2
  invariant : ∀ᶠ z in 𝓝 D.origin, 0 ≤ z.1.2 →
    fderiv ℝ V z ((z.1.2,0),D.l₀ D.P.b (D.field z.1.1 (V z) z.1.2)) =
      D.field z.1.1 (V z) z.1.2

theorem Admissible.centered (h : D.Admissible fromU) (j : ℕ) (hj : 1 ≤ j) :
    ∃ V, D.Centered j V := by
  obtain ⟨g,hg,hz,hd,he⟩ := h.extend_remainder
  obtain ⟨W,hW⟩ := h.split.center_graph hg hz hd j
  let V := fun z : Data => W (z-D.origin)
  refine ⟨V,hW.smooth.comp (contDiff_id.sub contDiff_const),?_,?_,?_⟩
  · intro x
    simpa only [V,origin,Prod.mk_sub_mk,sub_zero] using hW.axis (x-(D.P.b,0))
  · intro z
    change h.split.w (W (z-D.origin)) = z.2
    rw [hW.proj,Prod.snd_sub]
    exact sub_zero _
  have ht : Tendsto (fun z => z-D.origin) (𝓝 D.origin) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const).tendsto D.origin
      (f := fun z => id z - D.origin)
  have hv : Tendsto (fun z : Data => (z.1,W z)) (𝓝 0) (𝓝 (0:Space s)) := by
    have h0 : W 0 = 0 := hW.axis 0
    simpa only [Prod.fst_zero,h0,Prod.mk_zero_zero] using
      (continuous_fst.prodMk hW.smooth.continuous).tendsto 0
  filter_upwards [ht.eventually hW.invariant,ht.eventually (hv.eventually he)] with z hi he' hz'
  have h₁ : g ((z-D.origin).1,W (z-D.origin)) =
      D.field z.1.1 (V z) z.1.2 - h.split.A (V z) := by
    rw [he' (by simpa [origin] using hz')]
    simp only [remainder,Prod.fst_sub,Prod.snd_sub,origin,sub_zero,add_sub_cancel]
    rfl
  have h₂ : h.split.w (h.split.A (V z)) = 0 := by
    rw [← ContinuousLinearMap.comp_apply,h.split.line.1.2.1,zero_smul]
    rfl
  have h₃ : (z-D.origin).1.2 = z.1.2 := sub_zero _
  rw [h₁,h₃,map_sub,h₂,sub_zero,show W (z-D.origin) = V z from rfl,add_sub_cancel] at hi
  have h₄ := (hW.smooth.differentiable (by exact_mod_cast (by omega : j ≠ 0)) (z-D.origin)).hasFDerivAt
  have h₅ : HasFDerivAt V (fderiv ℝ W (z-D.origin)) z := by
    simpa only [ContinuousLinearMap.comp_id] using!
      (h₄.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const D.origin))
  rw [h₅.fderiv]
  exact hi


abbrev Panel (s : ℕ) := (ℝ × ℝ) × Row s
abbrev Point (s : ℕ) := Panel s × ℝ

def base (D : Feedback s) : Panel s := ((D.P.b,0),D.l₀ D.P.b)

structure Chart (D : Feedback s) (j : ℕ) (Y : Point s → Vec s) : Prop where
  smooth : ContDiffAt ℝ j Y (D.base,0)
  axis : ∀ᶠ q in 𝓝 D.base, Y (q,0) = 0
  proj : ∀ᶠ q in 𝓝 (D.base,(0:ℝ)), q.1.2 (Y q) = q.2
  field : ∀ᶠ q in 𝓝 (D.base,(0:ℝ)), 0 ≤ q.1.1.2 → ∀ l : Row s,
    let F := D.field q.1.1.1 (Y q) q.1.1.2
    fderiv ℝ Y q (((q.1.1.2,0),l),q.1.2 F + l (Y q)) = F

namespace Centered

def specify (V : Data → Vec s) (p : Point s × ℝ) :=
  p.1.1.2 (V (p.1.1.1,p.2)) - p.1.2

def label (V : Data → Vec s) (p : Panel s × ℝ) : Point s :=
  (p.1,p.1.2 (V (p.1.1,p.2)))

variable (h : D.Centered j V) (hj : 1 ≤ j)
include h hj

theorem specifying :
    ∃ I : Point s → ℝ, I (D.base,0) = 0 ∧ ContDiffAt ℝ j I (D.base,0) ∧
      (∀ᶠ q in 𝓝 (D.base,(0:ℝ)), q.1.2 (V (q.1.1,I q)) = q.2) ∧
      ∀ᶠ p in 𝓝 (D.base,(0:ℝ)), I (label V p) = p.2 := by
  let a : Point s := (D.base,0)
  have hc : ContDiffAt ℝ j (specify V) (a,0) := by
    have hv := h.smooth
    unfold specify
    fun_prop
  have hn : (j:ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  have he : (fun t => specify V (a,t)) = id := by
    ext t
    exact (sub_zero _).trans (h.proj ((D.P.b,0),t))
  have hi : (fderiv ℝ (specify V) (a,0) ∘L ContinuousLinearMap.inr ℝ (Point s) ℝ).IsInvertible := by
    have hd : HasFDerivAt (fun t => specify V (a,t))
        (fderiv ℝ (specify V) (a,0) ∘L ContinuousLinearMap.inr ℝ (Point s) ℝ) 0 :=
      (hc.differentiableAt hn).hasFDerivAt.comp 0 (f := fun t => (a,t))
        ((hasFDerivAt_const a 0).prodMk (hasFDerivAt_id _))
    rw [he] at hd
    rw [hd.unique (hasFDerivAt_id _)]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,rfl⟩
  let I := hc.implicitFunction hn hi
  have hz : specify V (a,0) = 0 := congrFun he 0
  refine ⟨I,hc.implicitFunction_apply_self hn hi,hc.contDiffAt_implicitFunction hn hi,?_,?_⟩
  · filter_upwards [hc.eventually_apply_implicitFunction hn hi] with q hq
    exact sub_eq_zero.mp (hq.trans hz)
  have ht : Tendsto (fun p : Point s => (label V p,p.2)) (𝓝 a) (𝓝 (a,0)) := by
    have hv := h.smooth.continuous
    have hu : Continuous (fun p : Point s => (label V p,p.2)) := by unfold label; fun_prop
    simpa only [a,label,h.axis,map_zero] using hu.tendsto a
  filter_upwards [ht.eventually (hc.eventually_apply_eq_iff_implicitFunction hn hi)] with p hp
  exact hp.mp ((sub_self _).trans hz.symm)


omit h hj in
theorem pushforward {Y : Point s → Vec s} {p : Point s}
    (hV : DifferentiableAt ℝ V (p.1.1,p.2))
    (hY : DifferentiableAt ℝ Y (label V p))
    (hi : ∀ᶠ q in 𝓝 p, Y (label V q) = V (q.1.1,q.2))
    (l : Row s) (t : ℝ) (F : Vec s) (hF : fderiv ℝ V (p.1.1,p.2) ((p.1.1.2,0),t) = F) :
    fderiv ℝ Y (label V p) (((p.1.1.2,0),l),p.1.2 F + l (V (p.1.1,p.2))) = F := by
  have hd := hasFDerivAt_id (𝕜 := ℝ) p
  have hv := hV.hasFDerivAt.comp p (f := fun q : Point s => (q.1.1,q.2))
    (hd.fst.fst.prodMk hd.snd)
  have hw := hY.hasFDerivAt.comp p (f := label V)
    (hd.fst.prodMk (hd.fst.snd.clm_apply hv))
  have he := hw.unique (hv.congr_of_eventuallyEq hi)
  have ha := congrArg (fun f : Point s →L[ℝ] Vec s => f (((p.1.1.2,0),l),t)) he
  change fderiv ℝ Y (label V p) (((p.1.1.2,0),l),
    p.1.2 (fderiv ℝ V (p.1.1,p.2) ((p.1.1.2,0),t)) + l (V (p.1.1,p.2))) =
    fderiv ℝ V (p.1.1,p.2) ((p.1.1.2,0),t) at ha
  rwa [hF] at ha

theorem chart : ∃ Y, D.Chart j Y := by
  obtain ⟨I,hI,hd,hq,hi⟩ := h.specifying hj
  let Y := fun q : Point s => V (q.1.1,I q)
  have hc : ContDiffAt ℝ j Y (D.base,0) :=
    h.smooth.contDiffAt.comp _ ((contDiffAt_fst.fst).prodMk hd)
  have hy : ∀ᶠ p in 𝓝 (D.base,(0:ℝ)), Y (label V p) = V (p.1.1,p.2) := by
    filter_upwards [hi] with p hp
    unfold Y
    rw [hp]
    rfl
  refine ⟨Y,hc,?_,hq,?_⟩
  · have ht : Tendsto (fun q => (q,(0:ℝ))) (𝓝 D.base) (𝓝 (D.base,0)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [ht.eventually hy] with q hq'
    simpa only [label,h.axis,map_zero] using hq'
  have ht : Tendsto (fun q : Point s => (q.1,I q)) (𝓝 (D.base,0)) (𝓝 (D.base,0)) := by
    simpa only [hI] using (continuousAt_fst.prodMk hd.continuousAt).tendsto
  have hu : Tendsto (fun q : Point s => (q.1.1,I q)) (𝓝 (D.base,0)) (𝓝 D.origin) := by
    simpa only [hI] using! (continuousAt_fst.fst.prodMk hd.continuousAt).tendsto
  have hn : (j:ℕ∞ω) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  filter_upwards [ht.eventually hy.eventually_nhds,hu.eventually h.invariant,hq,
    hc.eventually (by simp)] with q hp hv hw hd' he l
  have hl : label V (q.1,I q) = q := by rw [label,hw]
  have hd'' : DifferentiableAt ℝ Y (label V (q.1,I q)) := hl.symm ▸ hd'.differentiableAt hn
  have ha := pushforward (h.smooth.differentiable hn _) hd'' hp l _ _ (hv he)
  rw [hl] at ha
  exact ha

end Centered

theorem Admissible.chart (h : D.Admissible fromU) (j : ℕ) (hj : 1 ≤ j) :
    ∃ Y, D.Chart j Y := by
  obtain ⟨V,hV⟩ := h.centered j hj
  exact hV.chart hj

end Feedback
end ReturnLaws

