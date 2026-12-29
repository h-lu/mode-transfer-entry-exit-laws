module

public import Statement
public import Proofs.WindowBundle
public import Proofs.WindowCyclic

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The leading scalar coefficients in the cyclic chart -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

namespace Cyclic
variable (h : W.Cyclic f t)
include h

theorem head : (coordinate 0).comp (W.M f 0 t) = coordinate 1 := by
  rw [M_zero]
  exact canonical h.split (show test (f t) (W.p t) (W.basis f t) = 1 from h.rows)

theorem chart_zero : W.chart f 0 t = 1 := by rw [chart,h.head,rows_id]

theorem scalar_zero : W.scalar f 0 t = (coordinate 1).comp (W.M f 0 t) := by
  have hi : InversePair (W.chart f 0 t) 1 := by rw [h.chart_zero]; exact ⟨one_mul _,one_mul _⟩
  unfold scalar
  dsimp only
  have hz (D : Op 2) : (0:ℝ) • D = 0 := zero_smul ℝ D
  rw [hi.inv_eq,hz,add_zero]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
    mul_apply_eq_comp,ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun h.head (W.M f 0 t v)

theorem trace_zero : W.traceCoeff f 0 t = (mat (W.M f 0 t)).trace := by
  rw [traceCoeff,h.scalar_zero,ContinuousLinearMap.comp_apply,two_trace h.head]

theorem det_zero : W.scalar f 0 t (axis 0) = -(mat (W.M f 0 t)).det := by
  rw [h.scalar_zero,ContinuousLinearMap.comp_apply,two_det h.head,neg_neg]

theorem potential_zero : W.Q f 0 t = PairCuts.discriminant (f t) / 4 := by
  unfold Q
  dsimp only
  rw [h.det_zero,h.trace_zero,zero_mul,M_zero,Duo.discriminant h.split]
  ring

theorem disc_zero : W.Q f 0 t =
    ((mat (W.M f 0 t)).trace^2 - 4*(mat (W.M f 0 t)).det)/4 := by
  rw [h.potential_zero,Duo.discriminant h.split,M_zero]

end Cyclic

namespace Family
variable (h : W.Family F)
include h

theorem limit (ht : t ∈ Icc W.a W.b) : W.Cyclic (F 0) t :=
  (h.frame ht).self_of_nhds.1

theorem Q_limit (ht : t ∈ Icc W.a W.b) : W.Q (F 0) 0 t = W.disc (F 0) t / 4 := by
  rw [(h.limit ht).potential_zero,Duo.discriminant (h.reference ht)]
  rfl

end Family

end Window
end ReturnLaws
