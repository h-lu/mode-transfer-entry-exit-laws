module

public import Statement
public import Proofs.LayerPass

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds for parameter derivatives of all tails -/

set_option synthInstance.maxHeartbeats 180000
namespace Layer
open Metric
variable {ι E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {i : ι} {j k m : ℕ} {e t C r τ : ℝ} {a b c : ι → ℝ}
variable {S : Zone ι} {f g f₁ g₁ : Field ι E} {u u₁ : Field ι F}
    {B B₁ : Field ι (E →L[ℝ] F)} {p : Field ι ℝ}
variable {μ : ℝ}


def timed (f : Field ι E) (i : ι) (e t : ℝ) := f i t e

def suffix (f : Field ι E) (i : ι) (t e : ℝ) :=
  ∫ s in Ici t, f i s e

structure Decaying (S : Zone ι) (a : ι → ℝ) (f : Field ι E) (μ : ℝ) : Prop where
  pos : 0 < μ
  neg : ∀ i ∈ S.family, a i ≤ -(2*μ)
  cont : ∀ i ∈ S.family, ∀ j, ∀ e ∈ S.params, ContinuousOn (variation j (timed f i) e) (Ici 0)
  all : ∀ k, Jet S k a f

namespace Decaying

theorem of_smooth (hμ : 0 < μ) (ha : ∀ i ∈ S.family, a i ≤ -(2*μ))
    (hc : ∀ i ∈ S.family, ContDiff ℝ ∞ (Function.uncurry (timed f i)))
    (h : ∀ k, Jet S k a f) : Decaying S a f μ := by
  refine ⟨hμ,ha,fun i hi j e _ => ?_,h⟩
  exact ((variation_cd (hc i hi) j).continuous.comp
    (f := fun t => (e,t)) (by fun_prop)).continuousOn

variable (h : Decaying S a f μ)
include h

theorem uniform (j : ℕ) : ∃ C > 0, ∀ i ∈ S.family, ∀ t ≥ 0, ∀ e ∈ S.params,
    ‖nth j f i t e‖ ≤ C*Real.exp (-μ*t) := by
  obtain ⟨C,hC,hb⟩ := (h.all j).bound j le_rfl μ h.pos
  refine ⟨C,hC,fun i hi t ht e he => (hb i hi t ht e he).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [h.neg i hi]) ht)) hC.le

theorem controlled (hi : i ∈ S.family) : Controlled (timed f i) S.params := by
  refine ⟨S.opened,fun _ he _ ht => (h.all 0).smooth _ hi _ ht _ he,h.cont _ hi,fun j => ?_⟩
  obtain ⟨C,hC,hj⟩ := h.uniform j
  exact ⟨μ,h.pos,C,hC,hj i hi⟩

theorem suffix_cd (hi : i ∈ S.family) (ht : 0 ≤ t) :
    ContDiffOn ℝ ∞ (suffix f i t) S.params :=
  (h.controlled hi).cd ht

theorem suffix_deriv (hi : i ∈ S.family) (ht : 0 ≤ t) (he : e ∈ S.params) (k : ℕ) :
    nth k (suffix f) i t e = ∫ s in Ici t, nth k f i s e := (h.controlled hi).pass ht k he

theorem suffix_bound (j : ℕ) : Bound S (nth j (suffix f)) := by
  obtain ⟨C,hC,hj⟩ := h.uniform j
  have hp := div_pos hC h.pos
  refine ⟨C/μ,hp,fun i hi t ht e he => ?_⟩
  rw [h.suffix_deriv hi ht he]
  exact (Layer.tail h.pos (fun s hs => hj i hi s (ht.trans hs) e he)).trans
    (mul_le_of_le_one_right hp.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.pos.le) ht)))

theorem suffix_jet (k : ℕ) : Jet S k a (suffix f) := by
  refine ⟨fun i hi t ht e he => (h.suffix_cd hi ht).contDiffAt
    (S.opened.mem_nhds he),fun j _ τ hτ => ?_⟩
  obtain ⟨C,hC,hb⟩ := (h.all j).bound j le_rfl _ (lt_min h.pos hτ)
  refine ⟨C/μ,div_pos hC h.pos,fun i hi t ht e he => ?_⟩
  rw [h.suffix_deriv hi ht he]
  have hd : μ ≤ -(a i + min μ τ) := by linarith only [h.neg i hi,min_le_left μ τ]
  apply (Layer.tail (C := C) (h.pos.trans_le hd) (fun s hs => by
    rw [neg_neg]
    exact hb i hi s (ht.trans hs) e he)).trans
  rw [neg_neg]
  exact mul_le_mul (div_le_div_of_nonneg_left hC.le h.pos hd)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (add_le_add_right (min_le_right _ _) _) ht))
    (Real.exp_pos _).le (div_pos hC h.pos).le

end Decaying

theorem Jet.project (h : Jet S k a f) (L : E →L[ℝ] F) :
    Jet S k a (fun i t e => L (f i t e)) := by
  have hb : Bound S (fun _ _ _ => L) :=
    ⟨‖L‖+1,by positivity,fun _ _ _ _ _ _ => le_add_of_nonneg_right zero_le_one⟩
  have hh := (Jet.fixed k hb.rate).apply h
  rwa [zero_add] at hh

end Layer
end ReturnLaws
