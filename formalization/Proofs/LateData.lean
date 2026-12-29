module

public import Statement
public import Proofs.LateClose

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Smoothness along the true orbit through its first hit -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
variable {s : ℕ} {S : Shot s} {e d x a C : ℝ}

def Lines (S : Shot s) (e : ℝ) :=
  ∀ x ∈ Icc S.left S.right, S.D.P.Line e x ∧ ContDiffAt ℝ 1 (S.D.P.dual e) x

theorem Stage.lines (hs : S.Stage) : Small fun e => S.Lines e := by
  apply compact_tube (s := Icc S.left S.right) isCompact_Icc
  intro x hx
  obtain ⟨t,ht,rfl⟩ := hs.cover hx
  have ha := hs.admissible.controlled
  have hb := hs.coord.mem ht
  filter_upwards [hs.regular.line ha hb,(hs.regular.dual_close ha hb 1).regular,
    Eventually.prod_inl ha.2.1 (𝓝 (S.D.X t))] with z hz hc he
  refine ⟨hz,?_⟩
  rw [show S.D.P.dual z.1 = fun y => sgn (S.D.P.D z.1) • S.D.P.rowDir z.1 y from
    funext (S.D.P.dual_eq he)]
  exact (contDiffAt_const (c := sgn (S.D.P.D z.1))).smul (by simpa using hc)

theorem Lives.smooth_y (h : S.Lives e d a) (hx : x ∈ Icc S.start a) :
    ContDiffAt ℝ ∞ (S.y e d) x := by
  have hh := h.2.2.2.at_point (x := (0,x)) ⟨rfl,hx⟩
  simpa [Function.comp_def] using
    hh.comp (f := fun z : ℝ => ((0:ℝ),z)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem Lives.smooth_variation (h : S.Lives e d a) (hx : x ∈ Icc S.start a) :
    DifferentiableAt ℝ (S.variation e d) x := by
  let F (z : ℝ × ℝ) := S.y e (d*Real.exp z.1) z.2
  have hh : ContDiffAt ℝ ∞ F (0,x) := h.2.2.2.at_point ⟨rfl,hx⟩
  have hd := ((hh.fderiv_right (m := 1) (by simp)).comp (f := fun z : ℝ => ((0:ℝ),z))
    x (contDiffAt_const.prodMk contDiffAt_id)).clm_apply (contDiffAt_const (c := ((1,0):ℝ × ℝ)))
  apply (hd.differentiableAt one_ne_zero).congr_of_eventuallyEq
  have ht : ContinuousAt (fun z : ℝ => ((0:ℝ),z)) x := continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (h.2.2.2.eventually (x := (0,x)) ⟨rfl,hx⟩)] with y hy
  exact (HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun t => (t,y)) (l := F)
    ((hy.differentiableAt (by simp)).hasFDerivAt)
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ y))).deriv

theorem Lives.smooth_m (h : S.Lives e d a) (hs : S.Stage) (ha : a ≤ S.right)
    (hl : S.Lines e) (hx : x ∈ Icc S.left a) :
    ContDiffAt ℝ 1 (S.m e d) x :=
  (hl x ⟨hx.1,hx.2.trans ha⟩).2.clm_apply
    ((h.smooth_y ⟨hs.ordered.trans hx.1,hx.2⟩).of_le (by simp))

theorem Lives.diff_j (h : S.Lives e d a) (hs : S.Stage) (ha : a ≤ S.right)
    (hl : S.Lines e) (hx : x ∈ Icc S.left a) :
    DifferentiableAt ℝ (S.j e d) x :=
  (hl x ⟨hx.1,hx.2.trans ha⟩).1.test.differentiableAt.clm_apply
    (h.smooth_variation ⟨hs.ordered.trans hx.1,hx.2⟩)


theorem Ray.positive (h : S.Ray e C) (hs : S.Stage) (hd : 0 < d)
    (hx : x ∈ Icc S.left S.right) : 0 < S.M e d x := by
  obtain ⟨t,ht,rfl⟩ := hs.cover hx
  exact ((h.2.2.2.2 t ht).2.2.2.2.2.2.2 d hd).1

theorem Lines.diff_M (h : S.Lines e) (hx : x ∈ Icc S.left S.right) (d : ℝ) :
    DifferentiableAt ℝ (S.M e d) x :=
  ((h _ hx).1.size_deriv.const_mul (d/S.dLin e)).differentiableAt

end Shot

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

theorem diff_quotient (h : S.Lives e d a) (hs : S.Stage) (ha : a ≤ S.right)
    (hl : S.Lines e) (hx : x ∈ Icc S.left a) (hm : 0 < S.m e d x)
    (hq : 0 < quotientJ S e d x) :
    DifferentiableAt ℝ (fun y => Real.log (quotientJ S e d y)) x := by
  have hd := (h.smooth_m hs ha hl hx).differentiableAt one_ne_zero
  exact (((h.diff_j hs ha hl hx).mul ((hl.diff_M ⟨hx.1,hx.2.trans ha⟩ d).pow _)).div
    (hd.pow _) (pow_ne_zero _ hm.ne')).log hq.ne'

theorem square_decay (hξ : 0 < ξ) (C : ℝ) :
    Small fun e => C * Real.exp (-ξ/e) ≤ e^2 := by
  simpa only [Small,Real.rpow_two] using (ScaleLimit.exponential hξ C 2).mono (fun _ h => h.le)

end Graph
end ReturnLaws
