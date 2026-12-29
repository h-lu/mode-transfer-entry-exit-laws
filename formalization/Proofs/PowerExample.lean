module

public import Statement
public import Proofs.OrderedUpper

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## The fixed-interval power example from Appendix B.2 -/

theorem exists_CBound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) {f : ℝ → E} {r : ℕ} (hf : ContDiffOn ℝ r f (Icc a b)) :
    ∃ M > 0, CBound r a b M f := by
  have h (i : Fin (r+1)) : ∃ K, ∀ x ∈ Icc a b, ‖iteratedDerivWithin i.val f (Icc a b) x‖ ≤ K :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn_iteratedDerivWithin (m := i.val) (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (uniqueDiffOn_Icc hab))
  choose K hK using h
  obtain ⟨M,hM⟩ := (finite_range K).bddAbove
  refine ⟨max 1 M,one_pos.trans_le (le_max_left _ _),hf,fun j hj x hx => ?_⟩
  exact (hK ⟨j,by omega⟩ x hx).trans
    ((hM (mem_range_self _)).trans (le_max_right _ _))

theorem CBound.mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b M K : ℝ} {f : ℝ → E} {r : ℕ} (h : CBound r a b M f) (hle : M ≤ K) :
    CBound r a b K f :=
  ⟨h.1,fun j hj x hx => (h.2 j hj x hx).trans hle⟩

namespace FiniteOrder

def exampleGap (r : ℕ) (x : ℝ) := (-x)^r

theorem example_smooth (r j : ℕ) : ContDiff ℝ j (exampleGap r) := by
  unfold exampleGap
  fun_prop

theorem example_deriv (r : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) :
    |iteratedDerivWithin r (exampleGap r) (Icc (-1) 0) x| = r.factorial := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
    ((example_smooth r r).contDiffAt) hx]
  unfold exampleGap
  rw [iteratedDeriv_comp_neg r (fun t : ℝ => t^r),iteratedDeriv_pow,Nat.descFactorial_self]
  simp [smul_eq_mul,abs_mul,abs_pow]


theorem example_cont (r : ℕ) : ContinuousOn (exampleGap r) (Icc (-1) 0) :=
  (example_smooth r 0).continuous.continuousOn

theorem example_nn (r : ℕ) : ∀ x ∈ Icc (-1 : ℝ) 0, 0 ≤ exampleGap r x :=
  fun _ hx => pow_nonneg (neg_nonneg.mpr hx.2) _

theorem admissible (r : ℕ) :
    let D := excursion (exampleGap r)
    ∃ M > 0, ∃ c > 0, D.Bounded (-1) 0 M M ∧ D.FiniteType r (-1) 0 M c := by
  intro D
  have hab : (-1:ℝ) < 0 := by norm_num
  have cf (i : Fin 2) : ContDiffOn ℝ ((r+1 : ℕ) : ℕ∞ω) (D.rate i) (Icc (-1) 0) := by
    by_cases hi : i = 0
    · simp only [D,excursion,ite_eq_left hi]
      exact contDiffOn_const
    · simp only [D,excursion,ite_eq_right hi]
      exact (example_smooth r (r+1)).neg.contDiffOn
  obtain ⟨M0,h0,b0⟩ := exists_CBound hab (cf 0)
  obtain ⟨M1,h1,b1⟩ := exists_CBound hab (cf 1)
  let M := max (max M0 M1) ‖D.B 0‖
  have h0' : M0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h1' : M1 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hp := h0.trans_le h0'
  have hB : D.Bounded (-1) 0 M M := by
    apply Excursion.bounded (example_cont r) hp _ (le_max_right _ _)
    intro x hx
    have hb := (b1.mono h1').2 0 (by omega) x hx
    simpa [D,excursion,iteratedDerivWithin_zero] using hb
  refine ⟨M,hp,1,one_pos,hB,?_,?_⟩
  · exact Fin.forall_fin_two.mpr ⟨b0.mono h0',b1.mono h1'⟩
  intro i j hij x hx
  refine ⟨r,le_rfl,?_⟩
  have hle : (1:ℝ) ≤ |iteratedDerivWithin r (exampleGap r) (Icc (-1) 0) x| := by
    rw [example_deriv r hx]
    exact Nat.one_le_cast.mpr (Nat.factorial_pos _)
  rcases show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have h : D.rate 0 - D.rate 1 = exampleGap r := by ext y; simp [D,excursion]
    rw [h]
    exact hle
  · have h : D.rate 1 - D.rate 0 = -exampleGap r := by ext y; simp [D,excursion]
    rw [h,iteratedDerivWithin_neg,abs_neg]
    exact hle

end FiniteOrder
end ReturnLaws
