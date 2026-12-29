module

public import Statement
public import Proofs.EntranceMargin

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Subtracting the decaying part of the frozen entrance -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def initialTail (i : Vec q) (δ s : ℝ) :=
  let P := D i
  F.Y i δ 0 s - Real.exp (P.lam P.a*s) • P.incident δ • P.r P.a

def adjusted (i : Vec q) (δ e x : ℝ) :=
  let s := (x-(D i).a)/e
  F.Y i δ e s - F.initialTail i δ s

def sourceTail (i : Vec q) (δ e x : ℝ) :=
  let P := D i
  let s := (x-P.a)/e
  F.correction δ i s e - F.correction δ i s 0 +
    (P.A X δ e x - P.A₀ P.a) (F.initialTail i δ s)

theorem adjusted_initial (i : Vec q) (δ e : ℝ) :
    F.adjusted i δ e (D i).a = (D i).incident δ • (D i).r (D i).a := by
  simp [adjusted,initialTail,F.start_y]

theorem tail_deriv (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (s : ℝ) :
    HasDerivAt (F.initialTail i δ)
      ((D i).A₀ (D i).a (F.initialTail i δ s) + F.correction δ i s 0) s := by
  let P := D i
  let v := P.incident δ • P.r P.a
  have hf : R.matrix (F.endpoint δ i s 0) = P.A₀ P.a := by
    change F.model i δ (loc (Stop.reflect X H.r) P 0 s) 0 = _
    rw [loc,zero_mul,Stop.pos_arg X le_rfl,hx.zero,add_zero]
    exact F.model_base hi hδ (left_mem_Icc.mpr (R.base.entry i hi).order.le)
  have hv : P.A₀ P.a v = P.lam P.a • v := by
    have he := ((R.base.entry i hi).spectral (R.base.entry i hi).start).2.1.1
    rw [show v = P.incident δ • P.r P.a by rfl, map_smul]
    exact (congrArg (P.incident δ • ·) he).trans (smul_comm ..)
  have hh := (((hasDerivAt_id' s).const_mul (P.lam P.a)).exp).smul_const v
  apply ((F.y_deriv i δ 0 s).fun_sub hh).congr_deriv
  rw [correction,hf]
  change _ - (Real.exp (P.lam P.a*s)*(P.lam P.a*1)) • v =
    P.A₀ P.a (F.Y i δ 0 s - Real.exp (P.lam P.a*s) • v) +
      ((R.pulse (F.args i δ 0 s)).2 - P.A₀ P.a (F.Y i δ 0 s))
  rw [map_sub,map_smul,hv,mul_one,smul_smul _ _ v]
  abel

theorem tail_bound (hδ : H.Tiny δ) (hx : Stop X H.r) :
    ∃ B > 0, ∀ i ∈ K, let P := D i
      |P.incident δ| ≤ B ∧ ∀ t ≥ 0, ‖F.initialTail i δ t‖ ≤
        B*Real.exp ((P.lam P.a-H.gap)*t) := by
  obtain ⟨L,_,M,_,hm⟩ := H.modes
  let C := |Layer.tailSize H.gap L M H.quadratic|
  have hp : 0 ≤ C := abs_nonneg _
  have h₀ : Stop.reflect X H.r 0 = 0 := (Stop.pos_arg X le_rfl).trans hx.zero
  refine ⟨δ+C,add_pos_of_pos_of_nonneg hδ.1 hp,fun i hi => ?_⟩
  let P := D i
  have hh (t) (ht : 0 ≤ t) : ‖Real.exp (-P.lam P.a*t) • F.Y i δ 0 t -
      P.incident δ • P.r P.a‖ ≤ C*Real.exp (-H.gap*t) := by
    rw [← F.frozen_eq hi hδ h₀ (show t ∈ Ici 0 from ht)]
    exact ((F.incident hi hδ h₀ (hm i hi)).2.2 t ht).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  constructor
  · have hz := hh 0 le_rfl
    rw [mul_zero,Real.exp_zero,one_smul,F.start_y,mul_zero,Real.exp_zero,mul_one,norm_sub_rev] at hz
    have h' := (norm_le_norm_sub_add _ _).trans (add_le_add hz le_rfl)
    have hv : ‖P.r P.a‖ = 1 := ((R.base.entry i hi).spectral (R.base.entry i hi).start).2.2
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hδ.1.le,hv,
      (R.base.entry i hi).unit,mul_one,mul_one,add_comm] at h'
    exact h'
  intro t ht
  have he : F.initialTail i δ t =
      Real.exp (P.lam P.a*t) • (Real.exp (-P.lam P.a*t) • F.Y i δ 0 t -
        P.incident δ • P.r P.a) := by
    rw [smul_sub,smul_smul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_smul]
    rfl
  rw [he,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (hh _ ht) (Real.exp_pos _).le).trans
  rw [mul_left_comm,← Real.exp_add,neg_mul,← sub_eq_add_neg,← sub_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hδ.1.le) (Real.exp_pos _).le

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
