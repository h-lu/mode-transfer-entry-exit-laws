module

public import Statement
public import Proofs.GapArc

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Shifting only the simple leading eigenvalue by an arbitrary real amount -/

open Polynomial
variable {n : ℕ} {A : Op n} {l γ s d : ℝ} {v : Vec n} {w : Row n}

theorem EigenLine.displace (h : EigenLine A l v w) (t d : ℝ) (ht : t ≠ l) :
    (mat (A - d • outer v w)).charpoly.eval t * (t-l) =
      (mat A).charpoly.eval t * (t-l+d) := by
  let z := d/(t-l)
  have hn := sub_ne_zero.mpr ht
  have he : t*z-l*z = d := by rw [← sub_mul,mul_div_cancel₀ _ hn]
  have hp : (t • (1:Op n)-A) * (1+z • outer v w) = t • 1-(A-d • outer v w) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [mul_apply_eq_comp,add_apply,sub_apply,smul_apply,outer,
      ContinuousLinearMap.smulRight_apply,show (1:Op n) = ContinuousLinearMap.id ℝ (Vec n) by rfl,
      ContinuousLinearMap.id_apply,map_add,map_smul,h.1]
    rw [← he]
    module
  have hh := congrArg mat hp
  simp only [mat_mul,mat_sub,mat_smul,mat_one,mat_add] at hh
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,
    mat_sub,mat_smul,← hh,Matrix.det_mul]
  have hd := det_rank_one v w z
  rw [mat_add,mat_one,mat_smul,h.2.2] at hd
  rw [hd]
  unfold z
  field_simp

theorem EigenLine.displace_cp (h : EigenLine A l v w) (d : ℝ) :
    cp (A-d • outer v w) * (X-C (l:ℂ)) = cp A * (X-C ((l:ℂ)-d)) := by
  have hh : (mat (A-d • outer v w)).charpoly * (X-C l) = (mat A).charpoly * (X-C (l-d)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite l).mono
    intro t ht
    simp only [Set.mem_ofPred_eq,eval_mul,eval_sub,eval_X,eval_C,sub_sub_eq_add_sub]
    rw [h.displace _ d (ne_of_gt ht)]
    ring
  have he := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hh
  rw [cp,cp,Matrix.charpoly_map,Matrix.charpoly_map]
  simpa using he

theorem Leader.shifted (h : Leader A l γ) (hv : EigenLine A l v w)
    (hd : 0 < d) (hd' : l-d < s) (hs : ∀ z : ℂ, (cp A).eval z = 0 → z ≠ (l:ℂ) → z.re < s) :
    Below (A - d • outer v w) s := by
  have hh := hv.displace_cp d
  have hn (B : Op n) : cp B ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hm := congrArg (rootMultiplicity (l:ℂ)) hh
  have ht : (l:ℂ) ≠ (l:ℂ)-d := by
    intro he
    have h₁ := congrArg Complex.re he
    simp only [Complex.sub_re,Complex.ofReal_re] at h₁
    linarith
  rw [rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),
    rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),h.1,
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C,ite_eq_left rfl,ite_eq_right ht] at hm
  intro z hz
  have he := congrArg (eval z) hh
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  rcases mul_eq_zero.mp he.symm with ha|ha
  · apply hs z ha
    rintro rfl
    have hp := (rootMultiplicity_pos (hn (A-d • outer v w))).mpr (show IsRoot _ _ from hz)
    omega
  rw [sub_eq_zero.mp ha,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re]
  exact hd'

theorem Leader.other (h : Leader A l γ) (hn : 1 < n) :
    ∃ z : ℂ, (cp A).eval z = 0 ∧ z ≠ (l:ℂ) := by
  classical
  by_contra! hh
  have ht : (cp A).roots.count (l:ℂ) = (cp A).roots.card :=
    Multiset.count_eq_card.mpr fun z hz => (hh z ((cp_root _ _).mp hz)).symm
  rw [Polynomial.count_roots,cp_card,h.1] at ht
  exact hn.ne ht

theorem UnitLine.single (h : UnitLine A l v w) (hn : n = 1) (y : Vec n) :
    y - w y • v = 0 := by
  have hf : Module.finrank ℝ (Vec n) = 1 := by rw [finrank_euclideanSpace,Fintype.card_fin,hn]
  have hv : v ≠ 0 := norm_pos_iff.mp (by rw [h.2]; exact one_pos)
  obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one hf hv y
  rw [map_smul,h.1.2.2,smul_eq_mul,mul_one,sub_self]

end ReturnLaws
