module

public import Statement
public import Proofs.LineCompact
public import Proofs.MovingFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Differentiating a unit leading column and its dual -/

set_option synthInstance.maxHeartbeats 180000
open Metric
variable {n : ℕ} {A : Op n} {l γ : ℝ} {v r : Vec n} {w u : Row n}
variable {B : Op n} {s : ℝ} {p : Vec n} {q : Row n}

namespace UnitLine

def slope (B : Op n) (v : Vec n) (w : Row n) := w (B v)

def col (A B : Op n) (l : ℝ) (v : Vec n) (w : Row n) :=
  let z := (damp A l v w).inverse (slope B v w • v - B v)
  z - ⟪v,z⟫ • v

def row (A B : Op n) (l : ℝ) (v : Vec n) (w : Row n) :=
  (slope B v w • w - w.comp B + w (col A B l v w) • w).comp (damp A l v w).inverse

theorem deriv_slope (h : UnitLine A l v w)
    (hp : B v + A p = l • p + s • v) : slope B v w = s := by
  have hh := congrArg w hp
  have ht : w (A p) = l*w p := DFunLike.congr_fun h.1.2.1 p
  simp only [map_add,ht,map_smul,smul_eq_mul,h.1.2.2,mul_one] at hh
  unfold slope
  linarith

theorem deriv_col (h : UnitLine A l v w) (hl : Leader A l 0)
    (hp : B v + A p = l • p + s • v) (hn : ⟪v,p⟫ = 0) : col A B l v w = p := by
  have hz : (damp A l v w).inverse (slope B v w • v - B v) = p - w p • v := by
    rw [(hl.damped h.1).invertible.inverse_apply_eq,h.deriv_slope hp,map_sub,map_smul]
    simp only [damp,sub_apply,outer,ContinuousLinearMap.smulRight_apply,smul_apply,
      one_apply_eq_self,h.1.1,h.1.2.2,one_smul]
    rw [show A p = l • p + s • v - B v from eq_sub_of_add_eq' hp]
    module
  simp only [col,hz,inner_sub_right,hn,real_inner_smul_right,real_inner_self_eq_norm_sq,h.2]
  module

theorem deriv_row (h : UnitLine A l v w) (hl : Leader A l 0)
    (hp : B v + A p = l • p + s • v)
    (hq : q.comp A + w.comp B = l • q + s • w)
    (hn : ⟪v,p⟫ = 0) (ht : q v + w p = 0) : row A B l v w = q := by
  apply ContinuousLinearMap.ext
  intro x
  have hi := (hl.damped h.1).invertible
  obtain ⟨y,rfl⟩ := hi.surjective x
  have hh : q (A y) + w (B y) = l * q y + s * w y := DFunLike.congr_fun hq y
  rw [row,ContinuousLinearMap.comp_apply,hi.inverse_apply_eq.mpr rfl,h.deriv_col hl hp hn,
    h.deriv_slope hp]
  simp only [damp,add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,one_apply_eq_self,
    outer,ContinuousLinearMap.smulRight_apply,map_sub,map_smul,smul_eq_mul]
  linear_combination -hh + w y * ht


variable {M : ℝ → Op n} {g : ℝ → ℝ} {V : ℝ → Vec n} {W : ℝ → Row n}
  {x : ℝ} {S : Set ℝ}

theorem along (hx : x ∈ S) (hu : UniqueDiffWithinAt ℝ S x)
    (h : ∀ y ∈ S, UnitLine (M y) (g y) (V y) (W y))
    (hl : Leader (M x) (g x) 0)
    (hM : HasDerivWithinAt M B S x) (hV : HasDerivWithinAt V p S x)
    (hW : HasDerivWithinAt W q S x) :
    HasDerivWithinAt g (slope B (V x) (W x)) S x ∧
    col (M x) B (g x) (V x) (W x) = p ∧ row (M x) B (g x) (V x) (W x) = q := by
  have hh (y) (hy : y ∈ S) : g y = W y (M y (V y)) := by
    rw [(h y hy).1.1,map_smul,(h y hy).1.2.2,smul_eq_mul,mul_one]
  have hg := (hW.clm_apply (hM.clm_apply hV)).congr hh (hh x hx)
  have hv := (hM.clm_apply hV).congr (f₁ := fun y => g y • V y)
    (fun y hy => (h y hy).1.1.symm) (h x hx).1.1.symm
  have hw := (hW.clm_comp hM).congr (f₁ := fun y => g y • W y)
    (fun y hy => (h y hy).1.2.1.symm) (h x hx).1.2.1.symm
  have hp := (hv.derivWithin hu).symm.trans ((hg.fun_smul hV).derivWithin hu)
  have hq := (hw.derivWithin hu).symm.trans ((hg.fun_smul hW).derivWithin hu)
  have h₁ (y) (hy : y ∈ S) : (1:ℝ) = ⟪V y,V y⟫ := by
    rw [real_inner_self_eq_norm_sq,(h y hy).2,one_pow]
  have hn := (((hV.inner ℝ hV).congr h₁ (h₁ x hx)).derivWithin hu).symm.trans
    ((hasDerivWithinAt_const x S (1:ℝ)).derivWithin hu)
  rw [real_inner_comm (V x)] at hn
  have ho : ⟪V x,p⟫ = 0 := by linarith only [hn]
  have ht := (((hW.clm_apply hV).congr (f₁ := fun _ => (1:ℝ))
    (fun y hy => (h y hy).1.2.2.symm) (h x hx).1.2.2.symm).derivWithin hu).symm.trans
    ((hasDerivWithinAt_const x S (1:ℝ)).derivWithin hu)
  exact ⟨by rw [(h x hx).deriv_slope hp]; exact hg, (h x hx).deriv_col hl hp ho,
    (h x hx).deriv_row hl hp hq ho ht⟩



section
variable {E : Type} [TopologicalSpace E] {T : Set E} {m b : E → Op n}
  {l : E → ℝ} {r : E → Vec n} {w : E → Row n}

theorem cont_damp (hm : ContinuousOn m T) (hl : ContinuousOn l T)
    (hr : ContinuousOn r T) (hw : ContinuousOn w T) :
    ContinuousOn (fun z => damp (m z) (l z) (r z) (w z)) T := by
  have hv : ContinuousOn (fun z => outer (r z) (w z)) T :=
    (ContinuousLinearMap.smulRightL ℝ (Vec n) (Vec n)).continuous.comp_continuousOn
      hw |>.clm_apply hr
  exact (hm.sub hv).sub (hl.smul continuousOn_const)

theorem cont_tangents (hm : ContinuousOn m T) (hb : ContinuousOn b T)
    (hl : ContinuousOn l T) (hr : ContinuousOn r T) (hw : ContinuousOn w T)
    (hd : ∀ z ∈ T, Below (damp (m z) (l z) (r z) (w z)) 0) :
    ContinuousOn (fun z => col (m z) (b z) (l z) (r z) (w z)) T ∧
    ContinuousOn (fun z => row (m z) (b z) (l z) (r z) (w z)) T := by
  let H := fun z => damp (m z) (l z) (r z) (w z)
  have hi : ContinuousOn (fun z => (H z).inverse) T := fun z hz =>
    (show ContinuousAt (ContinuousLinearMap.inverse (R := ℝ)) (H z) from
      ((hd z hz).invertible.contDiffAt_map_inverse (n := ∞)).continuousAt).comp_continuousWithinAt
        (cont_damp hm hl hr hw z hz)
  have hp := hw.clm_apply (hb.clm_apply hr)
  have hc : ContinuousOn (fun z => col (m z) (b z) (l z) (r z) (w z)) T := by
    have ht := hi.clm_apply ((hp.smul hr).sub (hb.clm_apply hr))
    exact ht.sub ((hr.inner (𝕜 := ℝ) ht).smul hr)
  exact ⟨hc,(((hp.smul hw).sub (hw.clm_comp hb)).add ((hw.clm_apply hc).smul hw)).clm_comp hi⟩

end
end UnitLine
end ReturnLaws
