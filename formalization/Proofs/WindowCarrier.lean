module

public import Statement
public import Proofs.WindowProduct
public import Proofs.WindowMain

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Incident and outgoing columns in the untransformed space -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded
variable {v : Vec n} {w : Row n}

def input (W : Window n) (f : ℝ → Op n) := (fstC 2 n).comp (W.basis f W.a).inverse
def output (W : Window n) (f : ℝ → Op n) := (W.basis f W.b).comp (insertAt n 2 0)

theorem incoming (hc : W.Cyclic f W.a) (hv : f W.a v = absc (f W.a) • v) :
    (W.basis f W.a).inverse v = insertAt n 2 0 (W.input f v) ∧
    W.input f v = W.p W.a v • ray f W.a := by
  have hh := congrArg (W.basis f W.a).inverse (hc.column hv)
  rw [incident,map_smul,← mul_apply_eq_comp,hc.split.2.1.2,one_apply_eq_self] at hh
  have he : W.input f v = W.p W.a v • ray f W.a := by
    rw [input,ContinuousLinearMap.comp_apply,hh,map_smul,fst_insert hc.split.1]
  exact ⟨by rw [he,map_smul]; exact hh,he⟩

theorem Regular.incident (h : W.Regular f η) (hab : W.a ≤ W.b)
    (hc : W.Cyclic f W.a) (hv : f W.a v = absc (f W.a) • v) :
    W.endpoint f η v = W.output f (W.pairFlow f η W.b W.a (W.input f v)) := by
  rw [endpoint,mul_apply_eq_comp,mul_apply_eq_comp,(incoming hc hv).1,
    h.column (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)]
  rfl

def gain (W : Window n) (f : ℝ → Op n) (η : ℝ) (p : ℝ → Line n) :=
  W.strength f η * W.p W.a (p W.a).r / W.p W.b (p W.b).r

theorem convert_eq (W : Window n) (f : ℝ → Op n) (η : ℝ) (p : ℝ → Line n) :
    W.convert f η p = W.gain f η p • outer (p W.b).r (p W.a).l := rfl

def LineAt (f : ℝ → Op n) (p : ℝ → Line n) (t : ℝ) :=
  UnitLine (f t) (absc (f t)) (p t).r (p t).l

theorem outgoing (ha : W.Cyclic f W.a) (hb : W.Cyclic f W.b)
    (hl : W.link f 0 (ray f W.a) = ray f W.b)
    (hs : LineAt f p W.a) (ht : LineAt f p W.b) (η : ℝ) :
    W.output f (W.main f η (W.input f (p W.a).r)) =
    (W.cosine f η * W.gain f η p) • (p W.b).r := by
  rw [(incoming ha hs.1.1).2,main,smul_apply,map_smul,map_smul,hl,map_smul,smul_smul]
  have he : W.output f (ray f W.b) = (W.p W.b (p W.b).r)⁻¹ • (p W.b).r := by
    exact ((congrArg ((W.p W.b (p W.b).r)⁻¹ • ·) (hb.column ht.1.1)).trans
      (inv_smul_smul₀ (hb.observed ht) _)).symm
  rw [he,smul_smul,gain,div_eq_mul_inv]
  congr 1
  ring

theorem carrier_error {P R : Op 2} (hp : ‖W.input f‖ ≤ K) (hr : ‖W.output f‖ ≤ K)
    (hv : ‖v‖ = 1) (hd : ‖P-R‖ ≤ C*η) :
    ‖W.output f (P (W.input f v)) - W.output f (R (W.input f v))‖ ≤ K*(C*η*K) := by
  have hk := (norm_nonneg _).trans hr
  have he := (W.input f).le_of_opNorm_le hp v
  rw [hv,mul_one] at he
  rw [← map_sub,← sub_apply]
  apply ((W.output f).le_of_opNorm_le hr _).trans
  exact mul_le_mul_of_nonneg_left (((P-R).le_of_opNorm_le hd _).trans
    (mul_le_mul_of_nonneg_left he ((norm_nonneg _).trans hd))) hk

end Window
end ReturnLaws
