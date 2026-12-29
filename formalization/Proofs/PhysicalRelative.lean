module

public import Statement
public import Proofs.PhysicalLevel
public import Proofs.PhysicalResidual

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Matching the reconstructed linear map below the truncation depth -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g q d k j : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
  {K : Set (Vec q)} {D : Vec q → Passage n d 1} {P : Passage n d 1}
  {X : ℝ → ℝ} {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol : ℝ}
  {R₀ C₀ R CK depth κ χ β l N U μ : ℝ}
open Passage Passage.Plant
variable {f : ℝ → ℝ} {p T H W τ V D₀ y₀ c ξ₀ : ℝ}

namespace Reading
variable (h : Reading P S f γ δ χ M μ C τ p T H W tol)
include h

theorem truncated (hl : loss S.η T ≤ ↑(depth-κ))
    (hd : 0 < D₀) (hs : 4*D₀*S.η ≤ 1/2)
    (ht : Real.exp (-κ/S.η) ≤ S.η)
    (hr : |T-B| ≤ D₀*(|B| * S.η + Real.exp (-depth/S.η))) :
    P.retune f S.e (p*B) ≠ 0 ∧
      sgn (P.retune f S.e (p*B)) = sgn (P.retune f S.e (p*T)) ∧
      |costReal S.e (P.retune f S.e (p*B)) - costReal S.e (P.retune f S.e (p*T))| ≤
        S.e * (2*(4*D₀*S.η)) := by
  have hT := (h.sublevel hl).1
  have hb := below_depth h.tiny.eta_pos hT hl ht
  have hv := ratio_pos hT hs (relative_test h.tiny.eta_pos hd hs hb hr)
  apply ratio_cost h.tiny.eps (retune_ne (mul_ne_zero h.nonzero hT))
  rw [retune,retune,mul_div_mul_right _ _ (Real.exp_pos _).ne',
    mul_div_mul_left _ _ h.nonzero]
  exact hv

theorem approximate (hl : loss S.η T ≤ ↑(depth-κ))
    (hw : (|depth-κ|+1+W+2)*tol ≤ μ) (hd : 0 < D₀) (hs : 4*D₀*S.η ≤ 1/2)
    (ht : Real.exp (-κ/S.η) ≤ S.η) (hq : (8*D₀+4*C)*S.η ≤ 1)
    (hr : |T-B| ≤ D₀*(|B| * S.η + Real.exp (-depth/S.η))) :
    (P.withCut f).HitLaw δ S.e (fun t => (p*B)*P.carry δ t) (S.e*S.η) S.η
      (accuracyCost M δ (8*D₀+4*C)) (fun _ => True) := by
  obtain ⟨hne,hsgn,hcos⟩ := h.correct hl hw
  obtain ⟨a,ha,_⟩ := h.locate hl hw
  obtain ⟨hB,hsB,hcB⟩ := h.truncated hl hd hs ht hr
  have hh := h.bounded_cost hl hw
  have hx := hcB.trans (mul_le_of_le_one_right h.tiny.eps.le (by linarith only [hs]))
  have hy : |costReal S.e (P.retune f S.e (p*B))| ≤ 3*μ := by
    rw [abs_le] at hx hh ⊢
    constructor <;> linarith only [hx.1,hx.2,hh.1,hh.2,h.toBracket.eps]
  obtain ⟨s,hu,_⟩ := h.root hy
  have hb : p*B ≠ 0 := left_ne_zero_of_mul hB
  apply retune_hit h.side.entry h.rate h.tiny.eps hb h.interval
  apply h.compare hne a ha _ hB s hu (hsB.trans hsgn.symm) _ _ h.tiny.e_eta _ hq
  have hw' := mul_le_mul_of_nonneg_left h.tiny.e_eta
    (mul_nonneg h.tiny.eps.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.constant.le))
  rw [abs_le] at hcB hcos ⊢
  constructor <;> linarith only [hcB.1,hcB.2,hcos.1,hcos.2,hw']

end Reading

end Graded
end ReturnLaws
