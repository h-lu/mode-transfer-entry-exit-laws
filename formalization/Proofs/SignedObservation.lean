module

public import Statement
public import Proofs.SignedRange
public import Proofs.DuoPrimary

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The first coordinate is cyclic, including at a double leading root -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e h l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

namespace Chain
variable (hc : G.Chain m a b)
include hc

theorem next_row (t : ℝ) (v : Vec k) (hij : i.val+1 = j.val) :
    coordinate i (G.circle m t v) = t*G.slopes i * coordinate i v + coordinate j v := by
  have hi : i ≠ G.hi := by have := hc.hi; intro h; subst i; omega
  change G.circle m t v i = t*G.slopes i * v i + v j
  rw [mat_apply,Matrix.mulVec,dotProduct]
  have he (l : Fin k) : i.val+1 = l.val ↔ j = l := by rw [hij]; exact Fin.val_inj
  simp [hc.circle_entry,hi,he,add_mul,Finset.sum_add_distrib,ite_mul]

theorem observes (t : ℝ) : Duo.Observes (G.circle m t) (coordinate G.lo) := by
  intro v hv
  have hh (s : ℕ) (i : Fin k) (hi : i.val = s) :
      ∀ j : ℕ, coordinate i (((G.circle m t)^j) v) = 0 := by
    induction s generalizing i with
    | zero =>
      rw [show i = G.lo from Fin.ext (hi.trans hc.lo.symm)]
      exact hv
    | succ s ih =>
      let l : Fin k := ⟨s,by omega⟩
      intro j
      have h := ih l rfl (j+1)
      rw [pow_succ',mul_apply_eq_comp,hc.next_row _ _ (i := l) (j := i) hi.symm,
        ih l rfl j,mul_zero,zero_add] at h
      exact h
  ext i
  have he := hh i.val i rfl 0
  rw [pow_zero,one_apply_eq_self] at he
  exact he

theorem twin (hr : G.PairRange m l r) (ht : t ∈ Icc l r) :
    Duo.Twin (G.circle m t) (G.leading m t) := by
  have he : (G.leading m t).im = 0 → (cp (G.circle m t)).rootMultiplicity (G.leading m t) = 2 := by
    intro hi
    rcases ht.1.eq_or_lt with h|h
    · exact (hr.ends t (.inl h.symm)).2
    rcases ht.2.eq_or_lt with e|e
    · exact (hr.ends t (.inr e)).2
    exact ((hr.between t ⟨h,e⟩).ne' hi).elim
  have hp := (hc.rightmost_sel t).1.1
  refine ⟨hc.root t,hc.conjugate t,?_,?_,hc.strict_below t⟩
  · split_ifs with h
    · exact he h
    exact (hc.counts (hp.lt_of_ne (Ne.symm h))).1
  · split_ifs with h
    · rw [Complex.conj_eq_iff_im.mpr h]; exact he h
    exact (hc.counts (hp.lt_of_ne (Ne.symm h))).2

theorem in_pair (hr : G.PairRange m l r) (ht : t ∈ Icc l r) :
    ∃ T, SplitPair (G.circle m t) T ∧ InversePair
      (Duo.test (G.circle m t) (coordinate G.lo) T) (Duo.test (G.circle m t) (coordinate G.lo) T).inverse :=
  (hc.twin hr ht).real_split hc.length (hc.observes t)

end Chain

end Graded
end ReturnLaws
