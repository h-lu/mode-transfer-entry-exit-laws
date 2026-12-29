module

public import Statement
public import Proofs.DuoTest

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A transverse characteristic value forces a simple zero of the discriminant -/

set_option synthInstance.maxHeartbeats 180000
namespace Duo
open Polynomial Metric
open scoped ComplexConjugate Real
variable {n k m g j : ℕ} {A B H T U V : Op n} {p : Row n} {x y : Vec n}
  {z w : ℂ} {P Q R : ℝ[X]} {a b c t s r l e δ ε η σ u v M K : ℝ}

theorem Twin.values (ht : Twin A z) (hn : 3 ≤ n) (ho : Observes A p) (hs : SplitPair A T) :
    (mat (groupBlock 2 (T.inverse * A * T))).trace = 2 * z.re ∧
    (mat (groupBlock 2 (T.inverse * A * T))).det = Complex.normSq z := by
  obtain ⟨R,he⟩ := ht.divides
  have hc : Chart A p z R := ⟨hn,ho,ht,he⟩
  have hv := trace_det hs hc.split
  dsimp only at hv
  rw [hc.invertible.inverse_inverse,hc.head] at hv
  simpa [companion,Matrix.trace_fin_two,Matrix.det_fin_two] using hv

theorem Twin.disc (ht : Twin A z) (hn : 3 ≤ n) (ho : Observes A p) :
    PairCuts.discriminant A = -4*z.im^2 := by
  obtain ⟨T,hs,_⟩ := ht.real_split hn ho
  obtain ⟨h,d⟩ := ht.values hn ho hs
  rw [discriminant hs,h,d,Complex.normSq_apply]
  ring

theorem eval_head (B : Op 2) (x : ℝ) :
    (cp B).eval (x:ℂ) =
      Complex.ofReal ((x - (mat B).trace/2)^2 - ((mat B).trace^2 - 4*(mat B).det)/4) := by
  rw [cp,Matrix.charpoly_map,Matrix.charpoly_fin_two]
  simp only [Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    show ∀ r, algebraMap ℝ ℂ r = (r:ℂ) from fun _ => rfl]
  push_cast
  ring

theorem eval_split (hs : SplitPair A T) (x : ℝ) :
    (cp A).eval (x:ℂ) =
      Complex.ofReal ((x - (mat (groupBlock 2 (T.inverse * A * T))).trace/2)^2 -
        PairCuts.discriminant A/4) *
      (cp (lowerBlock 2 (T.inverse * A * T))).eval (x:ℂ) := by
  rw [discriminant hs,← hs.2.1.similar A,cp_blocks hs.1 hs.2.2.1,eval_mul,eval_head]

theorem double_zero {F : ℝ → Op n} {X : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ F t)
    (hx : ContDiffAt ℝ ∞ X t) (ht : Twin (F t) z) (hn : 3 ≤ n) (ho : Observes (F t) p)
    (hi : z.im = 0) (he : X t = z.re)
    (hd : HasDerivAt (fun s => PairCuts.discriminant (F s)) 0 t) :
    HasDerivAt (fun s => (cp (F s)).eval (X s:ℂ)) 0 t := by
  obtain ⟨T,hT,_⟩ := ht.real_split hn ho
  obtain ⟨S,_,hc,hS⟩ := local_split hT
  let B := fun s => (S (F s)).inverse * F s * S (F s)
  have hq := hf.continuousAt.eventually hS
  have hs : ContDiffAt ℝ ∞ B t := cd_conjugate hf (hc.comp t hf) hq.self_of_nhds.2.1
  let Y := fun s => X s - (mat (groupBlock 2 (B s))).trace/2
  have hy : ContDiffAt ℝ ∞ Y t :=
    hx.sub ((cd_trace.contDiffAt.comp t (cd_head 2 hs)).div_const _)
  have h₀ : Y t = 0 := by
    dsimp only [Y,B]
    rw [he,(ht.values hn ho hq.self_of_nhds).1]
    ring
  let Z := fun s => Y s^2 - PairCuts.discriminant (F s)/4
  have hz : Z t = 0 := by simp only [Z,h₀,ht.disc hn ho,hi]; ring
  have hu : HasDerivAt Z 0 t := by
    have hv := ((hy.differentiableAt (by simp)).hasDerivAt.pow 2).sub (hd.div_const 4)
    simpa only [h₀,show (2:ℕ)-1 = 1 from rfl,pow_one,mul_zero,zero_mul,zero_div,sub_zero]
      using! hv
  have hb := (cp_smooth (n-2)).contDiffAt.comp t ((cd_tail 2 hs).prodMk
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t hx))
  have hv := hu.ofReal_comp.mul (hb.differentiableAt (by simp)).hasDerivAt
  rw [hz,Complex.ofReal_zero,zero_mul,zero_mul,zero_add] at hv
  apply hv.congr_of_eventuallyEq
  exact hq.mono fun s hu => eval_split hu (X s)

end Duo
end ReturnLaws
