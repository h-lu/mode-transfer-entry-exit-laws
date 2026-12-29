module

public import Statement
public import Proofs.AdjointFormal
public import Proofs.RightOperations

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transport of the adjoint gauge and of its truncations along a moving sampling point -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
open Taylor
variable {V : ℝ → Vec n} {W : ℝ → Row n} {C : ℝ → ℝ → Op n}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ → ℝ → E}

theorem Regular.transport (hr : Regular D j x) (h : Same j (B x) (C x)) :
    term B D j j x = term C D j j x := by
  let φ := fun z : ℝ × Op n =>
    z.1 • change D.row j x z.1 + (poly D.row j x z.1).comp z.2 -
      poly D.α j x z.1 • poly D.row j x z.1
  have h₁ : ContDiffAt ℝ ∞ (fun z : ℝ × Op n => change D.row j x z.1) (0,B x 0) :=
    (change_cd hr.row 0).comp (0,B x 0) (f := fun z : ℝ × Op n => (x,z.1))
      (contDiffAt_const.prodMk contDiffAt_fst)
  have h₂ := ((poly_e D.row j x).comp (contDiff_fst (F := Op n))).contDiffAt (x := (0,B x 0))
  have h₃ := ((poly_e D.α j x).comp (contDiff_fst (F := Op n))).contDiffAt (x := (0,B x 0))
  have hd : ContDiffAt ℝ ∞ φ (0,B x 0) :=
    ((contDiffAt_fst.smul h₁).add (h₂.clm_comp contDiffAt_snd)).sub (h₃.smul h₂)
  exact (((Same.self (contDiffAt_id (x := (0:ℝ))) j).pair h).map hd).match_coeff j le_rfl

theorem Formal.transport (hf : Formal B V W D I) (hc : Chart C V W I)
    (h : ∀ x ∈ I, ∀ j : ℕ, Same j (B x) (C x)) : Formal C V W D I := by
  refine ⟨hc,hf.rows,hf.rates,fun x hx => ⟨(hf.init x hx).1,?_⟩,hf.gauge,fun j x hx => ?_⟩
  · rw [(hf.init x hx).2,speed,speed,(h x hx 0).origin]
  exact ((hf.at_order hx j).transport (h x hx j)).symm.trans (hf.zero j x hx)

variable {z : ℝ → ℝ}

theorem moving_cd (h : ∀ j, ContDiffAt ℝ ∞ (p j) (z 0)) (hz : ContDiffAt ℝ ∞ z 0) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun e => poly p k (z e) e) 0 :=
  (poly_cd (p := p) (k := k) (fun i _ => h i) 0).comp 0 (f := fun e => (z e,e)) (hz.prodMk contDiffAt_id)

theorem moving_trunc (h : ∀ j, ContDiffAt ℝ ∞ (p j) (z 0)) (hz : ContDiffAt ℝ ∞ z 0)
    (hj : j ≤ k) :
    Same j (fun e => poly p k (z e) e) (fun e => poly p j (z e) e) := by
  induction k, hj using Nat.le_induction with
  | base => exact Same.self (moving_cd h hz _) _
  | succ k hk ih =>
    apply Same.trans (g := fun e => poly p k (z e) e) _ ih
    refine ⟨moving_cd h hz _,moving_cd h hz _,fun i hi => ?_⟩
    have hc : ContDiffAt ℝ ∞ (fun e => p (k+1) (z e)) 0 := (h _).comp 0 hz
    have hl : i < k+1 := Nat.lt_succ_of_le (hi.trans hk)
    simp only [poly_step]
    rw [coeff_add (g := fun e => e^(k+1) • p (k+1) (z e)) (moving_cd h hz k) ((contDiffAt_id.pow _).smul hc),
      coeff_monomial hc hl.le,ite_eq_right hl.ne,add_zero]

theorem moving_compare (h : ∀ i, ContDiffAt ℝ ∞ (p i) (z 0))
    (h' : ∀ i, ContDiffAt ℝ ∞ (q i) (z 0)) (hz : ContDiffAt ℝ ∞ z 0)
    (hp : ∀ i ≤ j, EqOn (p i) (q i) I) (hm : ∀ᶠ e in 𝓝[≥] 0, z e ∈ I) (hj : j ≤ k) :
    Same j (fun e => poly p k (z e) e) (fun e => poly q j (z e) e) :=
  (moving_trunc h hz hj).trans (Same.of_equal (moving_cd h hz _) (moving_cd h' hz _)
    (hm.mono (fun e he => poly_congr hp he e)) _)

end Adjoint
end ReturnLaws
