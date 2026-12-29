module

public import Statement
public import Proofs.TripleRates
public import Proofs.NearWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform ordered expansion for the affine family -/

namespace Triple
variable {B : Op 3} {v d e x s t δ : ℝ}

theorem rate_deriv (B : Op 3) (d : ℝ) (i : Fin 3) (x : ℝ) :
    HasDerivAt ((system B d).rate i) (i.val : ℝ) x := by
  fin_cases i
  · simpa only [show (system B d).rate 0 = fun _ => -1 from funext (rate₀ B d),
      Fin.zero_eta,Fin.val_zero,Nat.cast_zero] using hasDerivAt_const x (-1:ℝ)
  · change HasDerivAt ((system B d).rate 1) (↑(1:ℕ)) x
    rw [show (system B d).rate 1 = fun t => t + d from funext (rate₁ B d),Nat.cast_one]
    exact (hasDerivAt_id' x).add_const _
  · change HasDerivAt ((system B d).rate 2) (↑(2:ℕ)) x
    rw [show (system B d).rate 2 = fun t => 2*t + 1 from funext (rate₂ B d),Nat.cast_ofNat]
    simpa using ((hasDerivAt_id' x).const_mul 2).add_const 1

theorem rate_smooth (B : Op 3) (d : ℝ) (i : Fin 3) (k : ℕ) :
    ContDiff ℝ k ((system B d).rate i) := by
  fin_cases i <;> simp only [system] <;> split_ifs <;> fun_prop

theorem rate_bound (B : Op 3) (i : Fin 3) (hd : |d| ≤ 1/4)
    (hx : x ∈ Icc (-2 : ℝ) v) (hv : v ≤ 0.64) : |(system B d).rate i x| ≤ 5 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hd
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk,rate₀,rate₁,rate₂] <;>
    apply abs_le.mpr <;> constructor <;> linarith [hx.1,hx.2]

def size (B : Op 3) := 5 + ‖B‖

theorem size_lb (B : Op 3) : 5 ≤ size B := le_add_of_nonneg_right (norm_nonneg _)

theorem size_pos (B : Op 3) : 0 < size B := by linarith [size_lb B]

theorem bounded (B : Op 3) (hv : v ≤ 0.64) (hd : |d| ≤ 1/4) :
    (system B d).Bounded (-2) v (size B) (size B) := by
  refine ⟨by decide,Function.surjective_id,continuousOn_const,continuousOn_const,fun i =>
    ⟨(rate_smooth B d i 0).continuous.continuousOn,fun _ hx =>
      (rate_bound B i hd hx hv).trans (size_lb B)⟩, fun x _ => ?_⟩
  exact ⟨by simpa [system] using (size_pos B).le,
    le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5),fun i j => by simp [system]⟩


theorem entry_lt (hv : b 0 < v) : -2 < v := by
  have := terminal_lt hv
  unfold u at this
  linarith

theorem finite_type (B : Op 3) (hv : b 0 < v) (hv' : v ≤ 0.64) (hd : |d| ≤ 1/4) :
    (system B d).FiniteType 1 (-2) v (size B) 1 := by
  have hab := entry_lt hv
  have hdif := uniqueDiffOn_Icc hab
  constructor
  · intro i
    refine ⟨(rate_smooth B d i 2).contDiffOn,?_⟩
    intro j hj x hx
    rw [iteratedDerivWithin_eq_iteratedDeriv hdif (rate_smooth B d i j).contDiffAt hx]
    have deriv_eq : deriv ((system B d).rate i) = fun _ => (i.val : ℝ) :=
      funext fun x => (rate_deriv B d i x).deriv
    apply le_trans _ (size_lb B)
    interval_cases j
    · rw [iteratedDeriv_zero,Real.norm_eq_abs]
      exact rate_bound B i hd hx hv'
    · rw [iteratedDeriv_one,deriv_eq]
      simp
      omega
    · rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_eq]
      simp
  · intro i j hij x hx
    refine ⟨1,le_rfl,?_⟩
    rw [iteratedDerivWithin_one,
      ((rate_deriv B d i x).sub (rate_deriv B d j x)).hasDerivWithinAt.derivWithin (hdif x hx)]
    rcases lt_or_gt_of_ne hij with h|h
    · apply le_trans _ (neg_le_abs _)
      have : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast h
      linarith
    · apply le_trans _ (le_abs_self _)
      have : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast h
      linarith


/-- The constants precede the moving offset and all truncation indices. -/
theorem series_bounds (B : Op 3) (hv : b 0 < v) (hv' : v ≤ 0.64) :
    ∃ C > 0, Small fun e => ∀ d : ℝ, |d| ≤ 1/4 →
      (system B d).Series (-2) v e ∧ (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True := by
  obtain ⟨C,hC,h⟩ := FiniteOrder.upper (le_refl 1) 3 3 (-2) v (entry_lt hv)
    (size B) (size_pos B) 1 one_pos
  exact ⟨C,hC,h.mono fun _ he _ hd => he _ (bounded B hv' hd) (finite_type B hv hv' hd)⟩

def coeff (B : Op 3) (e d : ℝ) (p : ℕ) (i : Fin 3) (x : ℝ) :=
  ((system B d).M e p x (-2) input) i

def partialD (B : Op 3) (v e d : ℝ) (p : ℕ) := ∑ j ∈ Finset.range (p+1), coeff B e d j 2 v

theorem partialD_eq (B : Op 3) (v e d : ℝ) (p : ℕ) :
    partialD B v e d p = (system B d).partialSum e p v (-2) input 2 := by
  simp [partialD,Blocks.partialSum,coeff]

theorem entry_bound {n : ℕ} (A : Op n) (i j : Fin n) : |A (axis j) i| ≤ ‖A‖ := by
  apply (coord_le _ i).trans
  simpa using A.le_opNorm (axis j)

theorem remainder_bound {C : ℝ} (hv : b 0 < v)
    (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) (p : ℕ) :
    |D B v e d - partialD B v e d p| ≤ 2*C^(p+2)*jumpScale 1 e (p+1) := by
  have bnd := (h _ (left_mem_Icc.mpr (entry_lt hv).le)
    _ (right_mem_Icc.mpr (entry_lt hv).le) p).2 trivial
  rw [D,partialD_eq]
  exact (entry_bound ((system B d).tail e p v (-2)) 2 0).trans bnd

theorem coarse_tail {C : ℝ} (hv : b 0 < v)
    (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) :
    |D B v e d - partialD B v e d 2| ≤ 2*C^4*Real.sqrt e^3*logScale e := by
  simpa [jumpScale,root_scale,mul_assoc] using remainder_bound hv h 2

theorem fine_tail {C : ℝ} (hv : b 0 < v)
    (h : (system B d).Bounds (-2) v e C 2 (jumpScale 1 e) True) :
    |D B v e d - partialD B v e d 3| ≤ 2*C^5*Real.sqrt e^4*logScale e^2 := by
  simpa [jumpScale,root_scale,mul_assoc] using remainder_bound hv h 3

end Triple
end ReturnLaws
