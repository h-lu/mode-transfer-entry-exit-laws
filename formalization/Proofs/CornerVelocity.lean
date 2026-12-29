module

public import Statement
public import Proofs.CornerMass
public import Proofs.PoleLog
public import Proofs.SignedTurns
public import Proofs.LeaderLocal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The derivative of the logarithmic weight along an arbitrary unit leading pair -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Window Pole
variable {P : ℝ → Line k} {V U : Vec k} {L : Row k}
local notation "F" => G.circle m

def cvec (V : Vec k) (i : Fin k) : ℂ := ↑(coordinate i V)

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem unit_velocity (hl : Leader (F t) l 0) (hu : UnitLine (F t) l V L) (U : Vec k) :
    (∑ i, mass (gap G.slopes l t) i * (cvec U i / cvec V i)) = ↑(L U) := by
  rw [← row_sum L U,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc.unit_mass hl hu]
  have hn := Complex.ofReal_ne_zero.mpr (hc.unit_components hl hu i)
  unfold cvec
  push_cast
  field_simp

theorem cast_cycle (hu : UnitLine (F t) (absc (F t)) V L) (i : Fin k) :
    ↑(G.edge m i) * cvec V (finRotate k i) = gap G.slopes (absc (F t)) t i * cvec V i := by
  simp only [cvec,gap,← Complex.ofReal_sub,← Complex.ofReal_mul,hc.eigen_cycle hu.1.1]

theorem log_velocity {R : ℝ → Vec k} (hl : Leader (F t) (absc (F t)) 0)
    (hu : UnitLine (F t) (absc (F t)) (R t) L)
    (he : ∀ᶠ s in 𝓝 t, ∃ L, UnitLine (F s) (absc (F s)) (R s) L)
    (hr : HasDerivAt R U t) :
    HasDerivAt (fun x => logWeight (gap G.slopes (absc (F x)) x))
      (coordinate G.lo U / coordinate G.lo (R t) - L U) t := by
  let l := fun s => (absc (F s):ℂ)
  have hd : DifferentiableAt ℝ l t :=
    ((hl.smooth.comp t (G.circle_cd m).contDiffAt).differentiableAt (by simp)).hasDerivAt.ofReal_comp.differentiableAt
  have hv (i) : HasDerivAt (fun s => cvec (R s) i) (cvec U i) t :=
    ((coordinate i).hasFDerivAt.comp_hasDerivAt t hr).ofReal_comp
  have hs : ∀ᶠ s in 𝓝 t, ∀ i, ↑(G.edge m i) * cvec (R s) (finRotate k i) =
      gap G.slopes (l s) s i * cvec (R s) i :=
    he.mono fun _ h => hc.cast_cycle h.choose_spec
  have hn : cvec (R t) G.lo ≠ 0 := Complex.ofReal_ne_zero.mpr (hc.head_ne hu)
  have hh := hc.gap_ne hl.root
  have hm := hc.leader_res hl
  have ht := transport_rate (f := fun s => cvec (R s)) (c := fun i => (G.edge m i:ℂ))
    hc.lo hn hd.hasDerivAt hv hh hm hs
  apply (weight_deriv hd.hasDerivAt (Complex.ofReal_im _) hh hm).congr_deriv
  rw [ht,hc.unit_velocity hl hu U]
  simp only [cvec,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.ofReal_re]

end Chain

end Graded
end ReturnLaws
