module

public import Statement
public import Proofs.LateSpectrum
public import Proofs.LineCompact
public import Proofs.GradeDiagonal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Constructing a dual pair at an algebraically simple real leader -/

set_option synthInstance.maxHeartbeats 180000
open Polynomial
variable {n : ℕ} {A B : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}

theorem Leader.root (h : Leader A l γ) : (cp A).eval (l:ℂ) = 0 :=
  (rootMultiplicity_pos (p := cp A) (Matrix.charpoly_monic _).ne_zero).mp (by rw [h.1]; exact Nat.one_pos)

theorem Leader.absc_eq (h : Leader A l 0) : absc A = l := by
  have h₀ := h.root
  refine le_antisymm (csSup_le ⟨_,l,h₀,rfl⟩ ?_) (re_le_absc h₀)
  rintro _ ⟨z,hz,rfl⟩
  rcases eq_or_ne z (l:ℂ) with rfl|hne
  · exact le_rfl
  simpa using (h.2 _ hz hne).le

theorem Leader.right (h : Leader A l γ) : ∃ v : Vec n, A v = l • v ∧ v ≠ 0 := by
  by_contra! hh
  let M : Op n := l • 1 - A
  have hi : M.IsInvertible := by
    apply Reduction.invertible_of_trivial_kernel
    intro x hx
    exact hh x (sub_eq_zero.mp hx).symm
  have hm : M.inverse * M = 1 := ContinuousLinearMap.ext fun _ =>
    hi.inverse_apply_eq.mpr rfl
  have hn : (mat M).det ≠ 0 := by
    have he := congrArg (fun Q => (mat Q).det) hm
    simp only [mat_mul,Matrix.det_mul,mat_one,Matrix.det_one] at he
    intro heq
    simp [heq] at he
  have he := h.root
  rw [cp,Matrix.charpoly_map,show (l:ℂ) = algebraMap ℝ ℂ l from rfl,eval_map_apply,
    Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal] at he
  apply hn
  rwa [show mat M = l • 1 - mat A by unfold M; rw [mat_sub,mat_smul,mat_one],← Complex.ofReal_eq_zero]

theorem row_normalize (hv : v ≠ 0) : ∃ w : Row n, w v = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hv (by ext i; exact hh i)
  exact ⟨(v i)⁻¹ • coordinate i,inv_mul_cancel₀ hi⟩


theorem Leader.damp_right (h : Leader A l 0) (hv : A v = l • v) (hw : w v = 1) :
    Below (damp A l v w) 0 := by
  have hc := RightShift.shift_cp hv hw
  have hn (B : Op n) : cp B ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hm := congrArg (rootMultiplicity (l:ℂ)) hc
  rw [rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),
    rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),h.1,
    rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C,ite_eq_left rfl,
    ite_eq_right (show (l:ℂ) ≠ l-1 by intro he; apply one_ne_zero (α := ℂ); linear_combination he)] at hm
  intro z hz
  rw [damp,spectral_shift] at hz
  have he := congrArg (eval (z+l)) hc
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  rcases mul_eq_zero.mp he.symm with hu|hu
  · have hne : z+l ≠ (l:ℂ) := by
      intro ht
      rw [ht] at hz
      have hp := (rootMultiplicity_pos (hn (A-outer v w))).mpr (show IsRoot _ _ from hz)
      omega
    have hh := h.2 _ hu hne
    rw [Complex.add_re,Complex.ofReal_re] at hh
    linarith only [hh]
  · have hh := congrArg Complex.re hu
    simp at hh
    linarith

theorem RightShift.leader_of_damp (hv : A v = l • v) (hw : w v = 1)
    (hg : 0 ≤ γ) (hb : Below (damp A l v w) (-γ)) : Leader A l γ := by
  have hc := RightShift.shift_cp hv hw
  have hd (z : ℂ) (hz : (cp (A-outer v w)).eval z = 0) : z.re < l-γ := by
    have hh := hb (z-l) (by rw [damp,spectral_shift,sub_add_cancel]; exact hz)
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    linarith only [hh]
  constructor
  · have hn (B : Op n) : cp B ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have hr : ¬IsRoot (cp (A-outer v w)) (l:ℂ) :=
      fun h => (sub_le_self l hg).not_gt (hd _ h)
    have hh := congrArg (rootMultiplicity (l:ℂ)) hc
    rw [rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),
      rootMultiplicity_mul (mul_ne_zero (hn _) (X_sub_C_ne_zero _)),rootMultiplicity_eq_zero hr,
      rootMultiplicity_X_sub_C,rootMultiplicity_X_sub_C,ite_eq_left rfl,
      ite_eq_right (show (l:ℂ) ≠ l-1 by intro he; apply one_ne_zero (α := ℂ); linear_combination he)] at hh
    omega
  intro z hz hne
  have he := congrArg (eval z) hc
  rw [eval_mul,eval_mul,hz,zero_mul,eval_sub,eval_X,eval_C] at he
  exact hd z ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne))

def partner (A : Op n) (l : ℝ) (v : Vec n) (w : Row n) :=
  -(w.comp (damp A l v w).inverse)

theorem Leader.has_partner (h : Leader A l 0) (hv : A v = l • v) (hw : w v = 1) :
    EigenLine A l v (partner A l v w) := by
  have hi := (h.damp_right hv hw).invertible
  have he (x) : partner A l v w (damp A l v w x) = -w x := by
    rw [partner,neg_apply,ContinuousLinearMap.comp_apply,hi.inverse_apply_eq.mpr rfl]
  have hn : partner A l v w v = 1 := by
    have hh := he v
    rw [show damp A l v w v = -v by simp [damp,hv,hw,outer],map_neg,hw] at hh
    exact neg_inj.mp hh
  refine ⟨hv,?_,hn⟩
  apply ContinuousLinearMap.ext
  intro x
  have hh := he x
  simp [damp,outer,hn] at hh
  change partner A l v w (A x) = l * partner A l v w x
  linarith only [hh]

theorem Leader.pair (h : Leader A l 0) : ∃ v w, EigenLine A l v w := by
  obtain ⟨v,hv,h₀⟩ := h.right
  obtain ⟨w,hw⟩ := row_normalize h₀
  exact ⟨_,_,h.has_partner hv hw⟩

theorem EigenLine.row_eq (h : EigenLine A l v w) (hl : Leader A l 0)
    (hr : u.comp A = l • u) : u = u v • w := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (hl.damped h).invertible.surjective x
  have he : u (A y) = l * u y := DFunLike.congr_fun hr y
  have hh : w (A y) = l * w y := DFunLike.congr_fun h.2.1 y
  simp [damp,outer,he,hh,h.2.2]
  ring

theorem EigenLine.unique (h : EigenLine A l v w) (hl : Leader A l 0)
    (hu : EigenLine A l v u) : u = w := by
  rw [h.row_eq hl hu.2.1,hu.2.2,one_smul]


theorem EigenLine.ne (h : EigenLine A l v w) : v ≠ 0 := by
  intro hv
  have := h.2.2
  simp [hv] at this

theorem EigenLine.rescale (h : EigenLine A l v w) {c : ℝ} (hc : c ≠ 0) :
    EigenLine A l (c • v) (c⁻¹ • w) := by
  refine ⟨by rw [map_smul,h.1,smul_comm],?_,?_⟩
  · rw [ContinuousLinearMap.smul_comp,h.2.1,smul_comm]
  rw [smul_apply,map_smul,h.2.2,smul_eq_mul,smul_eq_mul,mul_one,inv_mul_cancel₀ hc]

theorem EigenLine.normalize (h : EigenLine A l v w) :
    UnitLine A l (‖v‖⁻¹ • v) (‖v‖ • w) := by
  have hn := norm_ne_zero_iff.mpr h.ne
  refine ⟨by simpa only [inv_inv] using h.rescale (inv_ne_zero hn),?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn]

end ReturnLaws
