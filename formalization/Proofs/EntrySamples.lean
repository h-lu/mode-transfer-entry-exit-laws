module

public import Statement
public import Proofs.EntryAgreement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Fixed-time row and rate comparisons for distinct stops and different orders -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer
open Taylor
variable {Z : ℝ → ℝ} {U : DualSeries n} {u : ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r)) (G : H.Walk (Stop.reflect Z H.r))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q' : ℕ → ℝ → E} {g g' : ℝ × ℝ → E} {s' r' : ℝ}

include F in
theorem sample_same (hx : Stop X H.r) (ht : 0 ≤ t)
    (hp : ∀ j, ContDiffAt ℝ ∞ (p j) (D i).a)
    (hc : ContDiff ℝ ∞ g)
    (hg : EqOn g (Function.uncurry (Adjoint.poly p k)) ((D i).early s ×ˢ Icc 0 r))
    (hs : MapsTo X (Ici 0) (Icc 0 s)) (hr : 0 < r) (j : ℕ) :
    Same j (sample D (Stop.reflect X H.r) g i t)
      (fun e => Adjoint.poly p k ((D i).a+e*t) e) := by
  apply Same.of_equal
    ((F.sample_cd i hc).contDiffAt.comp 0 (f := fun e : ℝ => (e,t)) (by fun_prop))
    (Adjoint.moving_cd (z := fun e => (D i).a+e*t) (by simpa using hp) (by fun_prop) k)
  filter_upwards [straight ht H.radius hx,Icc_mem_nhdsGE hr] with e he hr'
  have hh : X (e*t) = e*t := he.1 (right_mem_Icc.mpr he.2.1)
  simpa only [hh] using! sample_eq (H := H) hg hs hr' ht

include F G in
theorem sample_compare (hx : Stop X H.r) (hz : Stop Z H.r) (ht : 0 ≤ t)
    (hp : ∀ j, ContDiffAt ℝ ∞ (p j) (D i).a) (hp' : ∀ j, ContDiffAt ℝ ∞ (q' j) (D i).a)
    (hc : ContDiff ℝ ∞ g) (hc' : ContDiff ℝ ∞ g')
    (hg : EqOn g (Function.uncurry (Adjoint.poly p k)) ((D i).early s ×ˢ Icc 0 r))
    (hg' : EqOn g' (Function.uncurry (Adjoint.poly q' j)) ((D i).early s' ×ˢ Icc 0 r'))
    (hs : MapsTo X (Ici 0) (Icc 0 s)) (hs' : MapsTo Z (Ici 0) (Icc 0 s'))
    (hr : 0 < r) (hr' : 0 < r') (hu : 0 < u)
    (hm : ∀ m ≤ j, EqOn (p m) (q' m) ((D i).early u)) (hj : j ≤ k) :
    Same j (sample D (Stop.reflect X H.r) g i t) (sample D (Stop.reflect Z H.r) g' i t) := by
  apply (F.sample_same hx ht hp hc hg hs hr j).trans
  refine Same.trans ?_ (G.sample_same hz ht hp' hc' hg' hs' hr' j).symm
  apply Adjoint.moving_compare (z := fun e => (D i).a+e*t) (by simpa using hp)
    (by simpa using hp') (by fun_prop) hm _ hj
  filter_upwards [straight ht hu hx] with e he
  exact ⟨le_add_of_nonneg_right he.2.1,add_le_add_right he.2.2 _⟩

end Walk
end Gauge
end Plant

theorem Dual.origin (h : P.Dual X δ T) :
    (∀ j, ContDiffAt ℝ ∞ (T.row j) P.a) ∧ (∀ j, ContDiffAt ℝ ∞ (T.α j) P.a) := by
  obtain ⟨s,hs,_,_,hh⟩ := h
  have ha := left_mem_Icc.mpr (le_add_of_nonneg_right hs.le (a := P.a))
  exact ⟨fun j => (hh j).1.at_point ha,fun j => (hh j).2.1.at_point ha⟩

theorem Dual.compare_initial (hd : P.Dual X δ T) (hd' : P.Dual Z δ U) (hu : 0 < u)
    (hm : Adjoint.Match T U j (P.early u)) (hj : j ≤ k) :
    coeff j (ValidIntegral.initial P δ T k) = coeff j (ValidIntegral.initial P δ U j) := by
  have hh := Adjoint.moving_compare (z := fun _ => P.a) hd.origin.1 hd'.origin.1
    contDiffAt_const hm.row (Eventually.of_forall fun _ =>
      left_mem_Icc.mpr (le_add_of_nonneg_right hu.le)) hj
  exact (hh.apply (Same.self (contDiffAt_const (c := δ • P.θ)) j)).match_coeff j le_rfl
end Passage
end ReturnLaws
