module

public import Statement
public import Proofs.GraphCoefficient

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The four joint surface expansions on a single chart -/

theorem Feedback.Chart.mono {s j k : ℕ} {D : Feedback s} {Y : Feedback.Point s → Vec s}
    (h : D.Chart j Y) (hk : k ≤ j) : D.Chart k Y :=
  ⟨h.smooth.of_le (by exact_mod_cast hk),h.axis,h.proj,h.field⟩

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}

abbrev Adjust (s : ℕ) := Row s × ℝ

def inputs (S : Shot s) (z : ℝ × Plane) :=
  ((panel S z.1 z.2.1,z.2.2),rate S z.1 z.2.1)

def independent (D : Feedback s) (z : (Plane × Adjust s) × ℝ) : Point s × ℝ :=
  ((((z.1.1.1,z.2),D.l₀ z.1.1.1 + z.2 • z.1.2.1),z.1.1.2),D.P.lam z.1.1.1 + z.2*z.1.2.2)

def adjust (D : Feedback s) (e x : ℝ) : Adjust s := (D.leftShift e x,D.P.drift e x)

variable (h : S.D.Admissible S.fromU)
include h

theorem independent_smooth (q : Adjust s) :
    ContDiffAt ℝ ∞ (independent S.D) (((S.D.P.b,0),q),0) := by
  let X := fun z : (Plane × Adjust s) × ℝ => z.1.1.1
  have hd : ContDiffAt ℝ ∞ X (((S.D.P.b,0),q),0) := by unfold X; fun_prop
  have hl := h.row_smooth.comp _ (f := X) hd
  have hr := h.lam_smooth.comp _ (f := X) hd
  exact (((hd.prodMk contDiffAt_snd).prodMk
    (hl.add (contDiffAt_snd.smul contDiffAt_fst.snd.fst))).prodMk
      contDiffAt_fst.fst.snd).prodMk (hr.add (contDiffAt_snd.mul contDiffAt_fst.snd.snd))

theorem independent_near :
    ∀ᶠ z in wedge (S.D.P.b,0), independent S.D (atPoint ((adjust S.D) z.1) z.2,z.1) =
      inputs S z := by
  filter_upwards [(wedge_fst _).eventually (h.regular.rate_eq h.controlled h.regular.span),
      wedge_pos _] with z he hz
  simp only [independent,atPoint,adjust,leftShift,smul_inv_smul₀ hz.ne',add_sub_cancel,
    inputs,panel,dual,rate,ite_eq_right hz.ne',he]

omit h in
theorem independent_zero (q : Plane × Adjust s) :
    independent S.D (q,0) = inputs S (0,q.1) := by
  simp only [independent,zero_smul,zero_mul,add_zero,inputs,panel,dual,rate,ite_true]

theorem expand {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {V : Surface F} {W : Point s × ℝ → F}
    (hw : ContDiffAt ℝ (j+2:ℕ) W ((S.D.base,0),0))
    (he : ∀ᶠ z in slab (S.D.P.b,(0:ℝ)), slice V z.1 z.2 = W (inputs S z)) :
    Expanded V j (S.D.P.b,0) := by
  obtain ⟨g,hg⟩ := h.left_shift j
  let G := fun x => (g x,S.D.P.transport x)
  have hp : JetClose j (adjust S.D) G S.D.P.b :=
    hg.pair (h.regular.drift_close h.controlled h.regular.span j)
  refine of_model (p := (adjust S.D)) (g := G) (W := W ∘ independent S.D) hp ?_ ?_ ?_
  · have h₀ : independent S.D (atPoint G (S.D.P.b,0),0) = ((S.D.base,0),0) := by
      simp [independent,atPoint,h.regular.stationary,base]
    exact ContDiffAt.comp _ (g := W) (f := independent S.D) (by rw [h₀]; exact hw)
      ((independent_smooth h _).of_le (by simp))
  · filter_upwards [(slab_iff.mp he).1,independent_near h] with z hz hw
    rw [Function.comp_apply,hw,hz]
  · filter_upwards [continuousAt_fst.eventually (slab_zero he)] with q hq
    rw [Function.comp_apply,independent_zero (S := S)]
    exact hq.symm


structure Four (G : Graph s) (S : Shot s) : Prop where
  graph : Expanded G.Y 2 (S.D.P.b,0)
  coeff : Expanded (G.coeff S) 3 (S.D.P.b,0)
  field : Expanded (G.f S) 2 (S.D.P.b,0)
  rate : Expanded (G.h S) 2 (S.D.P.b,0)

theorem four (hy : S.D.Chart 6 Y) : (cover S Y).Four S := by
  have hc : ContDiffAt ℝ 5 (S.D.projection Y) (S.D.base,0) := hy.project_smooth h
  have hd : ContDiffAt ℝ 4 (partial₂ (S.D.projection Y)) (S.D.base,0) :=
    Surface.partial_smooth (j := 4) hc
  constructor
  · exact expand (W := fun q => Y q.1) h
      ((hy.smooth.of_le (m := 4) (by norm_num)).comp ((S.D.base,(0:ℝ)),(0:ℝ)) (f := Prod.fst) contDiffAt_fst) (Eventually.of_forall fun _ => rfl)
  · exact expand (W := fun q => S.D.projection Y q.1) h
      (hc.comp ((S.D.base,(0:ℝ)),(0:ℝ)) (f := Prod.fst) contDiffAt_fst) (coeff_cover h hy)
  · apply expand (W := fun q => q.1.2 * (q.2 + q.1.2^S.D.p * S.D.projection Y q.1)) h
    · exact contDiffAt_fst.snd.mul (contDiffAt_snd.add ((contDiffAt_fst.snd.pow _).mul
        ((hc.of_le (m := 4) (by norm_num)).comp ((S.D.base,(0:ℝ)),(0:ℝ)) (f := Prod.fst) contDiffAt_fst)))
    · filter_upwards [coeff_cover h hy] with z hz
      simp only [slice,f,hz,inputs]
  · apply expand (W := fun q => q.1.2^(S.D.p+1) * partial₂ (S.D.projection Y) q.1) h
    · exact (contDiffAt_fst.snd.pow _).mul (hd.comp ((S.D.base,(0:ℝ)),(0:ℝ)) (f := Prod.fst) contDiffAt_fst)
    · exact h_cover h hy

end Graph
end ReturnLaws

