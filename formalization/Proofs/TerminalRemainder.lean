module

public import Statement
public import Proofs.TerminalIncrement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A uniform bound for differences of fast remainders -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

variable {χ ζ c N U : ℝ}

namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
variable {W' : ℝ → Vec d} {Y' : ℝ → Vec n} {w' : Vec d} {y' : Vec n}
namespace Bounds
variable (h : R.Bounds L)
include h

theorem linear_state {v₀ : Vec d} {ε : ℝ} (i : Vec q) (hx : |x-t| ≤ c)
    (hw : ‖w-v₀‖ ≤ c) (he : |e-ε| ≤ c) (hy : ‖y‖ ≤ c) (hy' : ‖y'‖ ≤ c) :
    ‖(R.values i e x w y).2.2 - (R.values i e x w y').2.2 -
      R.linear (address D i t v₀ 0 ε) (y-y')‖ ≤ L*c*‖y-y'‖ := by
  let f := R.component (address D i x w 0 e)
  have hf : ContDiff ℝ ∞ f :=
    R.component_cd.comp (f := fun v => (address D i x w 0 e,v)) (by fun_prop)
  change ‖(f y - f 0) - (f y' - f 0) - _‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  apply (convex_closedBall (0:Vec n) c).norm_image_sub_le_of_norm_fderiv_le'
    (fun v _ => hf.differentiable (by simp) v) _ (by simpa using hy') (by simpa using hy)
  intro v hv
  apply (h.jac (address D i x w v e) (address D i t v₀ 0 ε)).trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  rw [← dist_eq_norm]
  simp only [address,Prod.dist_eq,dist_self,dist_zero_right,Real.dist_eq,max_le_iff]
  exact ⟨(norm_nonneg _).trans hy,hx,by rwa [dist_eq_norm],by simpa using hv,he⟩

theorem linear_pair {v₀ : Vec d} {ε : ℝ} (i : Vec q) (hx : |x-t| ≤ c)
    (hw : ‖w-v₀‖ ≤ c) (he : |e-ε| ≤ c) (hy : ‖y‖ ≤ c) (hy' : ‖y'‖ ≤ c) (w' : Vec d) :
    ‖(R.values i e x w y).2.2 - (R.values i e x w' y').2.2 -
      R.linear (address D i t v₀ 0 ε) (y-y')‖ ≤ L*c*‖y-y'‖ + L*‖y'‖*‖w-w'‖ := by
  have ha := h.linear_state i hx hw he hy hy'
  have hb := h.by_base i e x w w' y'
  have hh := (norm_snd_le _).trans ((norm_snd_le _).trans hb)
  apply le_trans _ (add_le_add ha hh)
  apply le_trans _ (norm_add_le _ _)
  simp only [Prod.snd_sub]
  exact le_of_eq (congrArg norm (by abel))

theorem rest_sub (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (he : e ∈ Icc 0 c) (hw : ‖W x-(D i).w₀‖ ≤ c)
    (hy : ‖Y x‖ ≤ c) (hy' : ‖Y' x‖ ≤ c) (W' : ℝ → Vec d) :
    ‖(R.rest i e W Y - R.rest i e W' Y') x‖ ≤
      L*c*‖(Y-Y') x‖ + L*‖Y' x‖*‖(W-W') x‖ := by
  rw [Pi.sub_apply,rest,rest,sub_sub_sub_comm,← map_sub,R.base_eq hi hx]
  exact h.linear_pair i (show |x-x| ≤ c by simpa using he.1.trans he.2)
    hw (show |e-0| ≤ c by simpa [abs_of_nonneg he.1] using he.2) hy hy' _

theorem rest_le (hi : i ∈ K) (hx : x ∈ Icc (D i).a (D i).v)
    (he : e ∈ Icc 0 c) (hw : ‖W x-(D i).w₀‖ ≤ c) (hy : ‖Y x‖ ≤ c) :
    ‖R.rest i e W Y x‖ ≤ L*c*‖Y x‖ := by
  have hh := h.rest_sub (Y' := 0) hi hx he hw hy
    (by simpa using he.1.trans he.2) W
  have hz : R.rest i e W 0 x = 0 := by simp [rest,values,excess]
  simpa only [Pi.sub_apply,Pi.zero_apply,hz,sub_zero,sub_self,norm_zero,mul_zero,add_zero] using hh

theorem slow_le (i : Vec q) (e x : ℝ) (w : Vec d) (y : Vec n) :
    ‖(R.values i e x w y).2.1‖ ≤ L*‖y‖ :=
  (norm_fst_le _).trans ((norm_snd_le _).trans (h.small i e x w y))

theorem slow_pair (i : Vec q) (e x : ℝ) (w w' : Vec d) (y y' : Vec n) :
    ‖(R.values i e x w y).2.1 - (R.values i e x w' y').2.1‖ ≤
      L*‖y-y'‖ + L*‖y'‖*‖w-w'‖ :=
  (norm_fst_le _).trans ((norm_snd_le _).trans (h.pair i e x w w' y y'))

end Bounds

end Plant
end Passage
end ReturnLaws
