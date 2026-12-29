module

public import Statement
public import Proofs.Sylvester

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Persistence of strict spectral tests without any simplicity in the middle -/

set_option synthInstance.maxHeartbeats 160000

theorem tube_persist {E F T : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace T] {p : E} {f : E → Set F} {g : E → Set T}
    (hf : UpperHemicontinuousAt f p) (hg : UpperHemicontinuousAt g p)
    (hf₀ : IsCompact (f p)) (hg₀ : IsCompact (g p)) {P : F → T → Prop}
    (ho : IsOpen {z : F × T | P z.1 z.2})
    (h : ∀ a ∈ f p, ∀ b ∈ g p, P a b) :
    ∀ᶠ x in 𝓝 p, ∀ a ∈ f x, ∀ b ∈ g x, P a b := by
  obtain ⟨U,V,oU,oV,hU,hV,hUV⟩ := generalized_tube_lemma hf₀ hg₀ ho
    (fun z hz => h _ hz.1 _ hz.2)
  filter_upwards [upperHemicontinuousAt_iff.mp hf U (oU.mem_nhdsSet.mpr hU),
    upperHemicontinuousAt_iff.mp hg V (oV.mem_nhdsSet.mpr hV)] with x hx hy a ha b hb
  exact hUV (show (a,b) ∈ U ×ˢ V from
    ⟨subset_of_mem_nhdsSet hx ha,subset_of_mem_nhdsSet hy hb⟩)

variable {n d g : ℕ} {E : Type} [TopologicalSpace E] {p : E}

theorem entry_cont (i j : Fin n) : Continuous (fun A : Op n => mat A i j) := by
  simp only [mat_entry]
  exact (coordinate i).continuous.comp (continuous_id.clm_apply continuous_const)

open scoped Matrix.Norms.Operator

def complexMat (A : Op n) : Matrix (Fin n) (Fin n) ℂ :=
  (mat A).map (algebraMap ℝ ℂ)

theorem complexMat_cont : Continuous (complexMat (n := n)) := by
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp (entry_cont i j)

theorem Separated.eventually {A : E → Op n} (h : Separated g (A p))
    (hc : ContinuousAt A p) : ∀ᶠ x in 𝓝 p, Separated g (A x) := by
  let f := fun x => complexMat (groupBlock g (A x))
  let d := fun x => complexMat (lowerBlock g (A x))
  have hf : ContinuousAt f p :=
    complexMat_cont.continuousAt.comp ((continuousAt_const.clm_comp hc).clm_comp continuousAt_const)
  have hd : ContinuousAt d p :=
    complexMat_cont.continuousAt.comp ((continuousAt_const.clm_comp hc).clm_comp continuousAt_const)
  have ho : IsOpen {z : ℂ × ℂ | z.2.re < z.1.re} :=
    isOpen_lt (Complex.continuous_re.comp continuous_snd) (Complex.continuous_re.comp continuous_fst)
  have h₀ : ∀ a ∈ spectrum ℂ (f p), ∀ b ∈ spectrum ℂ (d p), b.re < a.re :=
    fun a ha b hb => h a (Matrix.mem_spectrum_iff_isRoot_charpoly.mp ha)
      b (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hb)
  filter_upwards [tube_persist ((upperHemicontinuous_spectrum ℂ _ _).comp hf)
    ((upperHemicontinuous_spectrum ℂ _ _).comp hd) (spectrum.isCompact _) (spectrum.isCompact _)
    ho h₀] with x hx a ha b hb
  exact hx a (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ha)
    b (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hb)


open Polynomial

/-- Removing an isolated row extracts exactly one linear factor. -/
theorem charpoly_isolated (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (i : Fin (n+1)) (h : ∀ j, i ≠ j → A i j = 0) :
    A.charpoly = (X - C (A i i)) * (A.submatrix i.succAbove i.succAbove).charpoly := by
  have he : A.charmatrix.submatrix i.succAbove i.succAbove =
      (A.submatrix i.succAbove i.succAbove).charmatrix := by
    ext j k
    by_cases hj : j = k
    · subst j
      simp only [Matrix.submatrix_apply,Matrix.charmatrix_apply_eq]
    · have hk := (Fin.succAbove_right_injective (p := i)).ne hj
      simp only [Matrix.submatrix_apply,Matrix.charmatrix_apply_ne _ _ _ hj,
        Matrix.charmatrix_apply_ne _ _ _ hk]
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row _ i,Finset.sum_eq_single i]
  · rw [Matrix.charmatrix_apply_eq,he,← two_mul,pow_mul]
    simp
  · intro j _ hj
    rw [Matrix.charmatrix_apply_ne _ _ _ hj.symm,h j hj.symm,map_zero,neg_zero,mul_zero,zero_mul]
  · simp

def deleted (A : Op (n+1)) (i : Fin (n+1)) :=
  (complexMat A).submatrix i.succAbove i.succAbove

theorem deleted_cont (i : Fin (n+1)) : Continuous (fun A => deleted A i) := by
  apply continuous_matrix
  intro j k
  exact Complex.continuous_ofReal.comp (entry_cont (i.succAbove j) (i.succAbove k))

theorem leader_iff_deleted (A : Op (n+1)) (i : Fin (n+1)) {l : ℝ}
    (hr : ∀ j, i ≠ j → mat A i j = 0) (hd : mat A i i = l) :
    Leader A l 0 ↔ ∀ z ∈ spectrum ℂ (deleted A i), z.re < l := by
  have h : cp A = (X - C (l : ℂ)) * (deleted A i).charpoly := by
    have hi : complexMat A i i = (l : ℂ) := by simp [complexMat,hd]
    change (complexMat A).charpoly = _
    rw [charpoly_isolated _ i (fun j hj => by simp [complexMat,hr j hj]),hi]
    rfl
  have hne : (X - C (l : ℂ)) * (deleted A i).charpoly ≠ 0 :=
    h ▸ (complexMat A).charpoly_monic.ne_zero
  unfold Leader
  rw [h,rootMultiplicity_mul hne,rootMultiplicity_X_sub_C_self,sub_zero]
  constructor
  · rintro ⟨hm,hr⟩ z hz
    have hz' := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    apply hr z
    · rw [eval_mul,hz',mul_zero]
    · rintro rfl
      have hp := (rootMultiplicity_pos (deleted A i).charpoly_monic.ne_zero).mpr hz'
      omega
  · intro h
    constructor
    · have hl : ¬(deleted A i).charpoly.IsRoot (l : ℂ) := by
        intro hl
        simpa using h _ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hl)
      rw [rootMultiplicity_eq_zero hl,add_zero]
    · intro z hz hn
      rw [eval_mul,eval_sub,eval_X,eval_C] at hz
      exact h _ (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)))


theorem Leader.isolated_eventually {A : E → Op n} {l : E → ℝ}
    (h : Leader (A p) (l p) 0)
    (hc : ContinuousAt A p) (hl : ContinuousAt l p) (i : Fin n)
    (hrow : ∀ᶠ x in 𝓝 p, (∀ j, i ≠ j → mat (A x) i j = 0) ∧ mat (A x) i i = l x) :
    ∀ᶠ x in 𝓝 p, Leader (A x) (l x) 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hd := (deleted_cont i).continuousAt.comp hc
    have hs := (leader_iff_deleted _ i hrow.self_of_nhds.1 hrow.self_of_nhds.2).mp h
    have ho : IsOpen {z : ℂ × ℝ | z.1.re < z.2} :=
      isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_snd
    have he : ∀ᶠ x in 𝓝 p, ∀ a ∈ spectrum ℂ (deleted (A x) i), ∀ b ∈ ({l x} : Set ℝ), a.re < b := by
      apply tube_persist ((upperHemicontinuous_spectrum ℂ _ _).comp hd)
        hl.upperHemicontinuousAt (spectrum.isCompact _) isCompact_singleton ho
      rintro a ha _ (rfl : _ = _)
      exact hs a ha
    filter_upwards [he,hrow] with x hx hr
    exact (leader_iff_deleted _ i hr.1 hr.2).mpr (fun z hz => hx _ hz _ rfl)

end ReturnLaws

