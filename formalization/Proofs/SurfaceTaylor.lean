module

public import Statement
public import Proofs.SurfaceExpansion
public import Proofs.VectorTaylor

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The divided nonlinearity with an independent radial direction -/

set_option synthInstance.maxHeartbeats 180000
namespace Surface
variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x m e a b r ρ C K : ℝ} {i j k : ℕ}
variable {q : H} {p : ℕ} {v : E} {f : H → E → F}

theorem diagonal {n : ℕ∞ω} {A : H → E [×p]→L[ℝ] F} {u : H → E}
    (hA : ContDiffAt ℝ n A q) (hu : ContDiffAt ℝ n u q) :
    ContDiffAt ℝ n (fun z => A z (fun _ => u z)) q := by
  induction p with
  | zero =>
    have he : (fun z => A z (fun _ => u z)) = (continuousMultilinearCurryFin0 ℝ E F) ∘ A := by
      funext z
      rw [Function.comp_apply,continuousMultilinearCurryFin0_apply]
      congr 1
      funext i
      exact Fin.elim0 i
    rw [he]
    exact (continuousMultilinearCurryFin0 ℝ E F).contDiff.contDiffAt.comp q hA
  | succ p ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p+1) => E) F
    have hh := ih ((L.contDiff.contDiffAt.comp q hA).clm_apply hu)
    have he : (fun z => A z (fun _ => u z)) =
        (fun z => L (A z) (u z) (fun _ => u z)) := by
      funext z
      rw [show L = _ from rfl,continuousMultilinearCurryLeftEquiv_apply]
      congr 1
      funext i
      cases i using Fin.cases <;> simp
    rwa [he]

def divided (p : ℕ) (f : H → E → F) (z : H × E × ℝ) :=
  (p.factorial:ℝ)⁻¹ • ∫ t in (0:ℝ)..1, (1-t)^p •
    (iteratedFDeriv ℝ (p+1) (f z.1) (t • (z.2.2 • z.2.1)) fun _ => z.2.1)

theorem divided_smooth (h : ContDiffAt ℝ ∞ (Function.uncurry f) (q,0))
    (v : E) (p : ℕ) :
    ContDiffAt ℝ ∞ (divided p f) (q,v,0) := by
  apply contDiffAt_infty.mpr
  intro j
  apply ContDiffAt.const_smul
  apply average (a := 0) (b := 1) (g := fun (z : H × E × ℝ) (t : ℝ) => (1-t)^p •
    (iteratedFDeriv ℝ (p+1) (f z.1) (t • (z.2.2 • z.2.1)) fun _ => z.2.1))
  intro t _
  let θ := fun z : (H × E × ℝ) × ℝ => (z.1.1,z.2 • (z.1.2.2 • z.1.2.1))
  have hd : ContDiffAt ℝ j (fun z => iteratedFDeriv ℝ (p+1) (f (θ z).1) (θ z).2)
      ((q,v,0),t) := by
    apply ContDiffAt.comp (g := fun z : H × E => iteratedFDeriv ℝ (p+1) (f z.1) z.2) (f := θ)
    · simpa [θ] using (VectorTaylor.partial_cd h (p+1)).of_le (m := j) (by simp)
    · unfold θ; fun_prop
  exact ((contDiffAt_const (c := (1:ℝ))).sub contDiffAt_snd |>.pow p).smul
    (diagonal hd contDiffAt_fst.snd.fst)


variable [CompleteSpace F]

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem divided_zero (p : ℕ) (f : H → E → F) (q : H) (v : E) :
    divided p f (q,v,0) = VectorTaylor.piece (p+1) (f q) v := by
  have hi : (∫ t in (0:ℝ)..1, (1-t)^p) = 1 / ((p:ℝ)+1) := by
    rw [intervalIntegral.integral_comp_sub_left (fun t => t^p) 1,sub_self,sub_zero,integral_pow]
    simp
  simp only [divided,zero_smul,smul_zero,intervalIntegral.integral_smul_const,
    hi,VectorTaylor.piece,smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  field_simp

omit [NormedAddCommGroup H] [NormedSpace ℝ H] in
theorem divided_eq
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (f q) (t • (m • v)))
    (hz : ∀ i ≤ p, iteratedFDeriv ℝ i (f q) 0 = 0) :
    m^(p+1) • divided p f (q,v,m) = f q (m • v) := by
  have hh := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f q) (x := 0) (y := m • v) (n := p)
    (fun t ht => by rw [zero_add]; exact (h t ht).of_le (by simp))
  have he : ∑ i ∈ Finset.range (p+1), (i.factorial:ℝ)⁻¹ •
      (iteratedFDeriv ℝ i (f q) 0 fun _ => m • v) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [he,zero_add,zero_add] at hh
  rw [hh,divided,smul_comm,← intervalIntegral.integral_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [zero_add,ContinuousMultilinearMap.map_smul_univ _ (fun _ => m) (fun _ => v)]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact smul_comm _ _ _

end Surface
end ReturnLaws

