module

public import Statement
public import Proofs.PassageTravels

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Jointly smooth pullback with the initial section as an independent argument -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

abbrev Input (q n d : ℕ) := (Vec q × ℝ) × ℝ × Vec d × Vec n × ℝ
abbrev Output (n d : ℕ) := ℝ × Vec d × Vec n
def address (D : Vec q → Passage n d m) (i : Vec q) (x : ℝ) (w : Vec d) (y : Vec n) (e : ℝ) :
    Input q n d := ((i,(D i).a),x,w,y,e)

def anchor (D : Vec q → Passage n d m) (z : Vec q × ℝ) :=
  address D z.1 z.2 (D z.1).w₀ 0 0

theorem Base.anchor_cont (h : Base K D γ) : ContinuousOn (anchor D) (sites K D) := by
  have hi : MapsTo Prod.fst (sites K D) K := fun _ hz => hz.1
  exact (continuousOn_fst.prodMk (h.entry_cont.comp continuousOn_fst hi)).prodMk
    (continuousOn_snd.prodMk ((h.w₀.comp continuousOn_fst hi).prodMk
      (continuousOn_const.prodMk continuousOn_const)))

namespace Atlas
variable (R : Atlas K D)

def lift (z : Input q n d) (w : Vec d) :=
  R.flow.transfer (z.1.1,z.2.2.2.2) z.1.2 z.2.1 w

def jacobian (z : Input q n d) := fderiv ℝ (R.lift z) z.2.2.1

def position (z : Input q n d) : Domain q n d :=
  (z.1.1,z.2.1,R.lift z z.2.2.1,z.2.2.2)

def axisPoint (z : Input q n d) : Domain q n d :=
  (z.1.1,z.2.1,R.lift z z.2.2.1,0,z.2.2.2.2)

def zone := R.position ⁻¹' R.U ∩ R.axisPoint ⁻¹' R.U

def system (z : Input q n d) : Output n d :=
  let v := joint D (R.position z)
  let v₀ := joint D (R.axisPoint z)
  (v.1⁻¹,(R.jacobian z).inverse (v.1⁻¹ • v.2.1 - v₀.1⁻¹ • v₀.2.1),v.1⁻¹ • v.2.2)

theorem lift_smooth : ContDiff ℝ ∞ (Function.uncurry R.lift) := by
  unfold Function.uncurry lift Flow.Solver.transfer
  apply R.flow.cd <;> fun_prop

theorem jacobian_smooth : ContDiff ℝ ∞ R.jacobian :=
  R.lift_smooth.fderiv (g := fun z => z.2.2.1) (by fun_prop) (by simp)

theorem inverse_smooth : ContDiff ℝ ∞ (fun z => (R.jacobian z).inverse) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have ht : (R.jacobian z).IsInvertible :=
    R.flow.invertible (z.1.1,z.2.2.2.2) z.1.2 z.2.2.1 z.2.1
  exact (ht.contDiffAt_map_inverse (n := ∞)).comp z R.jacobian_smooth.contDiffAt

theorem position_smooth : ContDiff ℝ ∞ R.position := by
  have h := R.lift_smooth.comp (f := fun z : Input q n d => (z,z.2.2.1)) (by fun_prop)
  exact contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk
    (h.prodMk contDiff_snd.snd.snd))

theorem axis_smooth : ContDiff ℝ ∞ R.axisPoint := by
  exact contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk
    (R.position_smooth.snd.snd.fst.prodMk (contDiff_const.prodMk contDiff_snd.snd.snd.snd)))

theorem zone_open : IsOpen R.zone :=
  (R.opened.preimage R.position_smooth.continuous).inter
    (R.opened.preimage R.axis_smooth.continuous)

theorem system_smooth : ContDiffOn ℝ ∞ R.system R.zone := by
  have hp : ContDiffOn ℝ ∞ (joint D ∘ R.position) R.zone :=
    R.cd.comp R.position_smooth.contDiffOn (fun _ hx => hx.1)
  have ha : ContDiffOn ℝ ∞ (joint D ∘ R.axisPoint) R.zone :=
    R.cd.comp R.axis_smooth.contDiffOn (fun _ hx => hx.2)
  have hk := hp.fst.inv (fun _ hx => (R.speed _ hx.1).ne')
  have hl := ha.fst.inv (fun _ hx => (R.speed _ hx.2).ne')
  exact hk.prodMk ((R.inverse_smooth.contDiffOn.clm_apply
    ((hk.smul hp.snd.fst).sub (hl.smul ha.snd.fst))).prodMk (hk.smul hp.snd.snd))

variable {R}

theorem ready.system (h : R.ready i x w e) (y : Vec n) :
    R.system (address D i x w y e) =
      ((D i).k x w y e,(D i).G x w y e,(D i).F x w y e) := by
  unfold G F k
  rw [h.eq,h.linear]
  rfl

theorem ready.speed (h : R.ready i x w e) (hz : address D i x w y e ∈ R.zone) :
    0 < (D i).k x w y e := by
  rw [k,h.eq]
  exact inv_pos.mpr (R.speed _ hz.1)

end Atlas
end Passage
end ReturnLaws
