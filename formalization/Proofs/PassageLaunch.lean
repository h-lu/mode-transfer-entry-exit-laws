module

public import Statement
public import Proofs.PassageDuhamel

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A global auxiliary continuation and exact identification inside the physical tube -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ} {H : R.Gauge}
namespace Forward
variable (Z : R.Forward id)

def line (i : Vec q) (δ e x : ℝ) :=
  Z.run ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) ((x-(D i).a)/e)

def slow (i : Vec q) (δ e x : ℝ) := (Z.line i δ e x).1
def fast (i : Vec q) (δ e x : ℝ) := (Z.line i δ e x).2

def data (i : Vec q) (δ e x : ℝ) :=
  (point D i x e (Z.slow i δ e x),Z.fast i δ e x)

theorem start (i : Vec q) (δ e : ℝ) :
    Z.slow i δ e (D i).a = (D i).w₀ ∧ Z.fast i δ e (D i).a = δ • (D i).θ := by
  simp [slow,fast,line,Z.init]

theorem line_deriv (i : Vec q) (δ : ℝ) (he : 0 < e) (x : ℝ) :
    HasDerivAt (Z.line i δ e) ((1/e) • R.pulse (Z.data i δ e x)) x := by
  have hd := Z.ode ((i,(D i).a),e) ((D i).w₀,δ • (D i).θ) ((x-(D i).a)/e)
  have hh := hd.scomp x (((hasDerivAt_id' x).sub_const (D i).a).div_const e)
  simp only [place,id_eq,mul_div_cancel₀ _ he.ne',add_sub_cancel] at hh
  exact hh

theorem line_cont (i : Vec q) (δ : ℝ) (he : 0 < e) : Continuous (Z.line i δ e) :=
  continuous_iff_continuousAt.mpr (fun x => (Z.line_deriv i δ he x).continuousAt)

theorem data_cont (i : Vec q) (δ : ℝ) (he : 0 < e) : Continuous (Z.data i δ e) :=
  (((continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk
    (Z.line_cont i δ he).fst).prodMk (Z.line_cont i δ he).snd)

theorem slow_deriv (i : Vec q) (δ : ℝ) (he : 0 < e) (x : ℝ) :
    HasDerivAt (Z.slow i δ e) ((R.excess (Z.data i δ e x)).2.1) x := by
  apply (ReturnLaws.Flow.fst_deriv (Z.line_deriv i δ he x)).congr_deriv
  let z := Z.data i δ e x
  change (1/e) • (e • (R.φ (input z.1 z.2)).2.1 - e • (R.φ (input z.1 0)).2.1) = _
  rw [← smul_sub,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  rfl

theorem fast_deriv (i : Vec q) (δ : ℝ) (he : 0 < e) (x : ℝ) :
    HasDerivAt (Z.fast i δ e) ((1/e) • (R.excess (Z.data i δ e x)).2.2) x :=
  ReturnLaws.Flow.snd_deriv (Z.line_deriv i δ he x)


theorem motion (hi : i ∈ K) (δ : ℝ) (he : e ∈ Ioc 0 ρ)
    (hb : b ∈ Icc (D i).a (D i).v)
    (ht : ∀ x ∈ Icc (D i).a b, Z.line i δ e x ∈ (D i).nearby ρ) :
    (D i).Motion ρ δ e b (Z.slow i δ e) (Z.fast i δ e) := by
  refine ⟨hb,he,(Z.start i δ e).1,(Z.start i δ e).2,?_,ht⟩
  intro t hs
  have hf : R.excess (Z.data i δ e t) = _ :=
    R.excess_actual hi (Icc_subset_Icc_right hb.2 hs) (Ioc_subset_Icc_self he)
      (ball_subset_closedBall (ht _ hs).1) (ball_subset_closedBall (ht _ hs).2)
  have hh := And.intro (Z.slow_deriv i δ he.1 t) (Z.fast_deriv i δ he.1 t)
  rw [hf] at hh
  exact hh

theorem agrees (F : H.Walk (Stop.reflect X H.r)) (hs : (D i).Short X l)
    (he : 0 < e) (δ : ℝ) : F.Agrees i δ e l (Z.slow i δ e) (Z.fast i δ e) := by
  intro t ht
  let p := ((i,(D i).a),e)
  let z := ((D i).w₀,δ • (D i).θ)
  let v := fun (s : ℝ) (u : Phase n d) => R.pulse (point D i ((D i).a+e*s) e u.1,u.2)
  obtain ⟨M,hM⟩ := R.pulse_lip
  have hl (s : ℝ) : LipschitzWith (M*1) (v s) := by
    refine hM.comp (g := fun u : Phase n d => (point D i ((D i).a+e*s) e u.1,u.2)) ?_
    apply LipschitzWith.mk_one
    intro u w
    simp only [Prod.dist_eq,point,dist_self,max_eq_right dist_nonneg,le_refl]
  have hh : Z.run p z t = F.run p z t := by
    apply ReturnLaws.Flow.ivp_unique (a := 0) hl
    · rw [Z.init,F.init]
    · exact fun s _ => Z.ode p z s
    intro s hu
    rw [uIcc_of_le ht.1] at hu
    have hw := Short.scale he (Icc_subset_Icc_right ht.2 hu)
    have hd := F.ode p z s
    simp only [p,place,Stop.pos_arg X hw.1,hs.identity hw] at hd
    exact hd
  have hz : Z.line i δ e ((D i).a+e*t) = F.run p z t := by
    rw [line,add_sub_cancel_left,mul_div_cancel_left₀ _ he.ne']
    exact hh
  exact ⟨congrArg Prod.fst hz,congrArg Prod.snd hz⟩

end Forward
end Plant
end Passage
end ReturnLaws
