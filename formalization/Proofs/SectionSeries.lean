module

public import Statement
public import Proofs.SectionResidual
public import Proofs.SectionModel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform derivatives of the canonical formal row and scalar rate -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def expansion (δ : ℝ) (i : Vec q) :=
  build (F.model i δ) (D i).r (D i).l

theorem formalExpansion (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    Formal (F.model i δ) (D i).r (D i).l (F.expansion δ i) (H.strip i) :=
  (F.germ hi hδ hx).chart.construct

theorem dualExpansion (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    (D i).Dual X δ (F.expansion δ i) :=
  (F.germ hi hδ hx).is_dual (F.formalExpansion hi hδ hx)

theorem expansion_zero (hδ : H.Tiny δ) (hx : Stop X H.r) :
    All K H.strip (fun i => (F.expansion δ i).row 0) ∧
    All K H.strip (fun i => (F.expansion δ i).α 0) := by
  have hu : ContDiff ℝ ∞ (fun z : Triple n => z.2.2 (z.1 z.2.1)) :=
    contDiff_snd.snd.clm_apply (contDiff_fst.clm_apply contDiff_snd.fst)
  refine ⟨H.frame.map contDiff_snd,(H.signedTrace.map hu).congr
    (fun i hi x ht => ((F.formalExpansion hi hδ hx).rates 0).at_point ht)
    (fun i _ => H.unique i) ?_⟩
  intro i hi x ht
  have ha := (H.early_regular hi ht).1
  change (D i).l x (R.origin i x ((D i).r x)) = (D i).l x (F.model i δ x 0 ((D i).r x))
  rw [F.model_base hi hδ ha,R.origin_eq hi ha]

theorem timeRect (H : R.Gauge) :
    Rect H.strip H.zone.params (fun _ _ e => e) K := widen (parameter H)

theorem expansion_step (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hh : ∀ j ≤ k, All K H.strip (fun i => (F.expansion δ i).row j) ∧
      All K H.strip (fun i => (F.expansion δ i).α j)) :
    All K H.strip (fun i => (F.expansion δ i).row (k+1)) ∧
      All K H.strip (fun i => (F.expansion δ i).α (k+1)) := by
  have hc := residual_jets (T := F.expansion δ) (k := k) H.zone.opened.uniqueDiffOn
    (timeRect H) (F.modelJets hδ hx) (fun j hj => (hh j hj).1) (fun j hj => (hh j hj).2)
  have ht := coefficient hc (fun i _ => H.unique i)
    (show 0 ∈ H.zone.params from ⟨neg_lt_zero.mpr H.radius,H.radius⟩) (k+1)
  have hv := H.frame.map contDiff_fst
  have hw := H.frame.map contDiff_snd
  have hz : ContDiff ℝ ∞ (fun z : Row n × Vec n => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have hs := (ht.pair hv).map hz
  have hg : ContDiff ℝ ∞ (fun z : ((ℝ × Row n) × Row n) × Op n =>
      (z.1.1.1 • z.1.1.2 - z.1.2).comp z.2) :=
    ((contDiff_fst.fst.fst.smul contDiff_fst.fst.snd).sub contDiff_fst.snd).clm_comp contDiff_snd
  have hd := ((((hs.pair hw).pair ht).pair H.inverseJet).map hg)
  refine ⟨hd.congr (fun i hi x h => ((F.formalExpansion hi hδ hx).rows _).at_point h)
    (fun i _ => H.unique i) ?_,hs.congr (fun i hi x h =>
      ((F.formalExpansion hi hδ hx).rates _).at_point h) (fun i _ => H.unique i) ?_⟩
  · intro i hi x hy
    rw [((F.formalExpansion hi hδ hx).recurrence hy k).1]
    change (_ • _ - _ : Row n).comp (clear (R.trace i x)).inverse = _
    have ha := (H.early_regular hi hy).1
    have he : clear (R.trace i x) =
        damp (F.model i δ x 0) (Adjoint.speed (F.model i δ) (D i).r (D i).l x) ((D i).r x) ((D i).l x) := by
      rw [clear,trace,Adjoint.speed,F.model_base hi hδ ha,R.origin_eq hi ha]
    rw [he]
    rfl
  intro i hi x hy
  exact ((F.formalExpansion hi hδ hx).recurrence hy k).2.symm

theorem expansion_jets (hδ : H.Tiny δ) (hx : Stop X H.r) (j : ℕ) :
    All K H.strip (fun i => (F.expansion δ i).row j) ∧
      All K H.strip (fun i => (F.expansion δ i).α j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => exact F.expansion_zero hδ hx
    | succ k => exact F.expansion_step hδ hx (fun l hl => ih l (Nat.lt_succ_of_le hl))

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
