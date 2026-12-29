module

public import Statement
public import Proofs.PassageForce
public import Proofs.TerminalLayer
public import Proofs.TerminalShooting

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth shooting of the auxiliary extension from any prescribed section -/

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

def values (R : Plant K D γ ρ) (i : Vec q) (e x : ℝ) (w : Vec d) (y : Vec n) :=
  R.excess (point D i x e w,y)

def Segment (R : Plant K D γ ρ) (i : Vec q) (e a b : ℝ) (W : ℝ → Vec d) (Y : ℝ → Vec n) :=
  ∀ x ∈ Icc a b, HasDerivAt W (R.values i e x (W x) (Y x)).2.1 x ∧
    HasDerivAt Y ((1/e) • (R.values i e x (W x) (Y x)).2.2) x

theorem launch (R : Plant K D γ ρ) (i : Vec q) (he : 0 < e) (a b : ℝ)
    (w : Vec d) (z : ℝ → Vec n) (hc : Continuous z) :
    ∃ (W : ℝ → ℝ → Vec d) (Y : ℝ → ℝ → Vec n), Continuous (Function.uncurry W) ∧
      Continuous (Function.uncurry Y) ∧ ∀ r, W r a = w ∧ Y r a = z r ∧
        R.Segment i e a b (W r) (Y r) := by
  let X (s : ℝ) := a - (D i).a + s
  have hX : LipschitzWith 1 X := LipschitzWith.mk_one (by
    intro s t
    simp [X])
  obtain ⟨Z⟩ := R.forward (show ContDiff ℝ ∞ X by unfold X; fun_prop) hX
  let p := ((i,(D i).a),e)
  let f (r x : ℝ) := Z.run p (w,z r) ((x-a)/e)
  have h : Continuous (Function.uncurry f) := Z.cd.continuous.comp
    (f := fun v : ℝ × ℝ => (p,(w,z v.1),(v.2-a)/e)) (by fun_prop)
  refine ⟨fun r x => (f r x).1,fun r x => (f r x).2,h.fst,h.snd,fun r => ?_⟩
  have h₀ : f r a = (w,z r) := by simp [f,Z.init]
  refine ⟨congrArg Prod.fst h₀,congrArg Prod.snd h₀,fun x _ => ?_⟩
  let u := (point D i x e (f r x).1,(f r x).2)
  have hd : HasDerivAt (f r) ((1/e) • R.pulse u) x := by
    have h₁ := Z.ode p (w,z r) ((x-a)/e)
    have h₂ := h₁.scomp x (((hasDerivAt_id' x).sub_const a).div_const e)
    simp only [place,p,X,mul_div_cancel₀ _ he.ne',
      show (D i).a + (a - (D i).a + (x - a)) = x by ring] at h₂
    exact h₂
  refine ⟨(ReturnLaws.Flow.fst_deriv hd).congr_deriv ?_,ReturnLaws.Flow.snd_deriv hd⟩
  change (1/e) • (e • (R.φ (input u.1 u.2)).2.1 - e • (R.φ (input u.1 0)).2.1) = _
  rw [← smul_sub,smul_smul,one_div,inv_mul_cancel₀ he.ne',one_smul]
  rfl

theorem segment_iff (hi : i ∈ K) (he : e ∈ Icc 0 ρ)
    (hs : Icc a b ⊆ Icc (D i).a (D i).v)
    (hn : ∀ x ∈ Icc a b, (W x,Y x) ∈ (D i).nearby ρ) :
    R.Segment i e a b W Y ↔ (D i).Straight e a b W Y := by
  unfold Segment Straight values
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  rw [R.excess_actual hi (hs hx) he (ball_subset_closedBall (hn x hx).1)
    (ball_subset_closedBall (hn x hx).2)]

def rest (R : Plant K D γ ρ) (i : Vec q) (e : ℝ) (W : ℝ → Vec d)
    (Y : ℝ → Vec n) (x : ℝ) :=
  (R.values i e x (W x) (Y x)).2.2 - (D i).A₀ x (Y x)

namespace Segment
variable (h : R.Segment i e a b W Y)
include h

theorem restrict (hs : Icc s t ⊆ Icc a b) : R.Segment i e s t W Y :=
  fun _ hx => h _ (hs hx)

theorem slow_cont : ContinuousOn W (Icc a b) :=
  fun _ hx => (h _ hx).1.continuousAt.continuousWithinAt

theorem fast_cont : ContinuousOn Y (Icc a b) :=
  fun _ hx => (h _ hx).2.continuousAt.continuousWithinAt

theorem driven (hi : i ∈ K) (hs : Icc a b ⊆ Icc (D i).a (D i).v) :
    Driven (D i).A₀ e a b Y (R.rest i e W Y) := by
  have hc := (R.base.cont_A hi).mono hs
  have ht : ContinuousOn (fun x => (point D i x e (W x),Y x)) (Icc a b) :=
    (((continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const)).prodMk
      h.slow_cont).prodMk h.fast_cont)
  have hv := R.excess_cd.continuous.comp_continuousOn ht
  refine ⟨hc,hv.snd.snd.sub (hc.clm_apply h.fast_cont),?_⟩
  intro x hx
  rw [rest,add_sub_cancel]
  exact (h _ hx).2

theorem driven_sub (hi : i ∈ K) (hs : Icc a b ⊆ Icc (D i).a (D i).v)
    (h' : R.Segment i e a b W' Y') :
    Driven (D i).A₀ e a b (Y-Y') (R.rest i e W Y - R.rest i e W' Y') := by
  have ha := h.driven hi hs
  have hb := h'.driven hi hs
  refine ⟨ha.1,ha.2.1.sub hb.2.1,fun x hx => ?_⟩
  apply ((ha.2.2 x hx).sub (hb.2.2 x hx)).congr_deriv
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,← smul_sub]
  congr 1
  abel

end Segment

end Plant
end Passage
end ReturnLaws
