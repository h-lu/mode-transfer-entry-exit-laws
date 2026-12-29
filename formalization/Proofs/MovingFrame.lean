module

public import Statement
public import Proofs.StableJets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Transported scalar and complementary coordinates -/

theorem cd_outer {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → F →L[ℝ] ℝ} {v : E → G} {x : E} {j : ℕ∞ω}
    (hu : ContDiffAt ℝ j u x) (hv : ContDiffAt ℝ j v x) :
    ContDiffAt ℝ j (fun y => (u y).smulRight (v y)) x := by
  let D : (F →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] F →L[ℝ] G := ContinuousLinearMap.smulRightL ℝ F G
  have h : ContDiffAt ℝ j D (u x) := (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := F →L[ℝ] ℝ)
    (F := G →L[ℝ] F →L[ℝ] G) D).contDiffAt
  exact (h.comp x hu).clm_apply hv

set_option synthInstance.maxHeartbeats 160000
open Asymptotics Lyapunov
namespace Moving
variable {n : ℕ} {a b d e t s x C K M : ℝ}

structure Frame (n : ℕ) where
  V : ℝ → Vec n
  L : ℝ → Row n
  B : ℝ → Op n
  H : ℝ → ℝ → Op n

namespace Frame
variable (F : Frame n)

structure Regular (a b d : ℝ) : Prop where
  dir : |d| = 1
  span : a < b
  v : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ F.V x
  l : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ F.L x
  block : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ F.B x
  stable : ∀ x ∈ Icc a b, Below (F.B x) 0
  pert : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ (Function.uncurry F.H) (0,x)
  test : ∀ x ∈ Icc a b, F.L x (F.V x) = 1
  left : ∀ x ∈ Icc a b, ∀ z, F.L x (F.B x z) = - F.L x z
  balance : ∀ x ∈ Icc a b, deriv F.L x (F.V x) + F.L x (F.H 0 x (F.V x)) = 0

abbrev fst (n : ℕ) := ContinuousLinearMap.fst ℝ ℝ (Vec n)
def join (x : ℝ) : ℝ × Vec n →L[ℝ] Vec n :=
  (fst n).smulRight (F.V x) + ContinuousLinearMap.snd ℝ ℝ (Vec n)
def P (e x : ℝ) : ℝ × Vec n →L[ℝ] ℝ :=
  (deriv F.L x + (F.L x).comp (F.H e x)).comp (F.join x)
def Q (e x : ℝ) : ℝ × Vec n →L[ℝ] Vec n :=
  (F.H e x).comp (F.join x) - (fst n).smulRight (deriv F.V x) - (F.P e x).smulRight (F.V x)

def amp (y : ℝ → Vec n) (x : ℝ) := F.L x (y x)
def perp (y : ℝ → Vec n) (x : ℝ) := y x - F.amp y x • F.V x
def Flow (y : ℝ → Vec n) (a b d e : ℝ) :=
  ∀ x ∈ Icc a b, HasDerivWithinAt y
    ((d/e) • F.B x (F.perp y x) + F.H e x (y x)) (Icc a b) x

theorem reconstruct (y : ℝ → Vec n) (x : ℝ) :
    F.join x (F.amp y x,F.perp y x) = y x := by
  change F.amp y x • F.V x + (y x - F.amp y x • F.V x) = _
  abel

theorem proj (y : ℝ → Vec n) (e x : ℝ) :
    F.P e x (F.amp y x,F.perp y x) =
      deriv F.L x (y x) + F.L x (F.H e x (y x)) := by
  unfold P
  rw [ContinuousLinearMap.comp_apply,F.reconstruct]
  rfl

theorem residual (y : ℝ → Vec n) (e x : ℝ) :
    F.Q e x (F.amp y x,F.perp y x) =
      F.H e x (y x) - F.amp y x • deriv F.V x -
        F.P e x (F.amp y x,F.perp y x) • F.V x := by
  unfold Q
  simp only [sub_apply,ContinuousLinearMap.comp_apply,F.reconstruct]
  rfl


variable {F} {y : ℝ → Vec n} {Y : ℝ → ℝ → Vec n}
namespace Regular
variable (h : F.Regular a b d)
include h

theorem join_smooth (hx : x ∈ Icc a b) : ContDiffAt ℝ ∞ F.join x :=
  (cd_outer (contDiffAt_const (c := fst n)) (h.v _ hx)).add contDiffAt_const

theorem scalar_smooth (hx : x ∈ Icc a b) :
    ContDiffAt ℝ ∞ (Function.uncurry F.P) (0,x) := by
  have hl := (h.l _ hx).comp ((0:ℝ),x) (f := Prod.snd) contDiffAt_snd
  have hd := (cd_deriv (m := ∞) (h.l _ hx) (by simp)).comp ((0:ℝ),x)
    (f := Prod.snd) contDiffAt_snd
  exact (hd.add (hl.clm_comp (h.pert _ hx))).clm_comp
    ((h.join_smooth hx).comp ((0:ℝ),x) (f := Prod.snd) contDiffAt_snd)

theorem fast_smooth (hx : x ∈ Icc a b) :
    ContDiffAt ℝ ∞ (Function.uncurry F.Q) (0,x) := by
  have hv := (h.v _ hx).comp ((0:ℝ),x) (f := Prod.snd) contDiffAt_snd
  have hd := (cd_deriv (m := ∞) (h.v _ hx) (by simp)).comp ((0:ℝ),x)
    (f := Prod.snd) contDiffAt_snd
  have hj := (h.join_smooth hx).comp ((0:ℝ),x) (f := Prod.snd) contDiffAt_snd
  exact (((h.pert _ hx).clm_comp hj).sub (cd_outer (contDiffAt_const (c := fst n)) hd)).sub
    (cd_outer (h.scalar_smooth hx) hv)

theorem vanish (hx : x ∈ Icc a b) : F.P 0 x (1,0) = 0 := by
  have hj : F.join x (1,0) = F.V x := by
    change (1:ℝ) • F.V x + (0 : Vec n) = _
    simp
  rw [P,ContinuousLinearMap.comp_apply,hj]
  exact h.balance _ hx

theorem orth (hx : x ∈ Icc a b) (y : ℝ → Vec n) : F.L x (F.perp y x) = 0 := by
  simp [perp,amp,h.test _ hx]

theorem dp (hy : F.Flow y a b d e) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (F.amp y) (F.P e x (F.amp y x,F.perp y x)) (Icc a b) x := by
  rw [F.proj]
  have hd := ((h.l _ hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.clm_apply
    (hy x hx)
  simpa only [map_add,map_smul,h.left _ hx,h.orth hx,neg_zero,smul_zero,zero_add] using! hd

theorem dq (hy : F.Flow y a b d e) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (F.perp y)
      ((d/e) • F.B x (F.perp y x) + F.Q e x (F.amp y x,F.perp y x)) (Icc a b) x := by
  rw [F.residual]
  convert (hy x hx).fun_sub ((h.dp hy hx).fun_smul
    ((h.v _ hx).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt) using 1 <;> first | rfl | abel


theorem system (hy : Small fun e => F.Flow (Y e) a b d e) (hx : x ∈ Ioo a b) :
    JetSystem F.B F.P F.Q (fun e => F.amp (Y e)) (fun e => F.perp (Y e)) x d := by
  have hx' := Ioo_subset_Icc_self hx
  have hn := eventually_mem_set.mpr (Ioo_mem_nhds hx.1 hx.2)
  refine ⟨h.block _ hx',h.scalar_smooth hx',h.fast_smooth hx',
    hn.mono fun _ ht => h.vanish (Ioo_subset_Icc_self ht),?_,?_⟩
  · filter_upwards [Eventually.prod_mk hy hn] with z hz
    exact (h.dp hz.1 (Ioo_subset_Icc_self hz.2)).hasDerivAt (Icc_mem_nhds hz.2.1 hz.2.2)
  · filter_upwards [Eventually.prod_mk hy hn] with z hz
    exact (h.dq hz.1 (Ioo_subset_Icc_self hz.2)).hasDerivAt (Icc_mem_nhds hz.2.1 hz.2.2)

end Regular
end Frame
end Moving
end ReturnLaws
