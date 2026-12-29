module

public import Statement
public import Proofs.PassageUnique
public import Proofs.Evolution

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Recovering the selected pre-terminal motion and its elapsed clock -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

structure Motion (P : Passage n d m) (ρ δ e b : ℝ) (W : ℝ → Vec d) (Y : ℝ → Vec n) : Prop where
  last : b ∈ Icc P.a P.v
  eps : e ∈ Ioc 0 ρ
  slow : W P.a = P.w₀
  fast : Y P.a = δ • P.θ
  ode : P.Straight e P.a b W Y
  tube : ∀ x ∈ Icc P.a b, (W x,Y x) ∈ P.nearby ρ

variable {W W' : ℝ → Vec d} {Y Y' : ℝ → Vec n}

theorem Motion.mono (h : P.Motion ρ δ e b W Y) (hx : x ∈ Icc P.a b) :
    P.Motion ρ δ e x W Y :=
  ⟨Icc_subset_Icc_right h.last.2 hx,h.eps,h.slow,h.fast,
    fun _ ht => h.ode _ (Icc_subset_Icc_right hx.2 ht),
    fun _ ht => h.tube _ (Icc_subset_Icc_right hx.2 ht)⟩

theorem enters_congr (hb : a < b) (h : Enters Y a δ) (he : EqOn Y' Y (Icc a b)) :
    Enters Y' a δ := by
  obtain ⟨ha,c,hc,hm⟩ := h
  refine ⟨by rw [he (left_mem_Icc.mpr hb.le),ha],min b c,lt_min hb hc,?_⟩
  intro x hx t ht hxt
  dsimp only
  rw [he (Icc_subset_Icc_right (min_le_left b c) hx),
    he (Icc_subset_Icc_right (min_le_left b c) ht)]
  exact hm (Icc_subset_Icc_right (min_le_right b c) hx)
    (Icc_subset_Icc_right (min_le_right b c) ht) hxt

namespace Plant
variable (R : Plant K D γ ρ)
include R

theorem cont (hi : i ∈ K) (h : (D i).Motion ρ δ e b W Y) :
    ContinuousOn (fun x => (D i).k x (W x) (Y x) e) (Icc (D i).a b) := by
  have hw : ContinuousOn W (Icc (D i).a b) :=
    fun _ hx => (h.ode _ hx).1.continuousAt.continuousWithinAt
  have hy : ContinuousOn Y (Icc (D i).a b) :=
    fun _ hx => (h.ode _ hx).2.continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun x => address D i x (W x) (Y x) e) (Icc (D i).a b) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk (hw.prodMk (hy.prodMk continuousOn_const)))
  refine (R.smooth.continuous.fst.comp_continuousOn ha).congr ?_
  intro x hx
  simp only [Function.comp_apply,R.agrees _ hi _ (Icc_subset_Icc_right h.last.2 hx)
    _ (ball_subset_closedBall (h.tube _ hx).1) _ (ball_subset_closedBall (h.tube _ hx).2)
    _ ⟨(neg_nonpos.mpr R.radius.le).trans h.eps.1.le,h.eps.2⟩]

theorem travels (hi : i ∈ K) (h : (D i).Motion ρ δ e b W Y) :
    ∃ T, (D i).Travels δ e b ⟨W,Y,T⟩ :=
  h.ode.travel (R.chart i hi) h.last h.eps h.slow h.fast
    (fun x hx => ball_subset_closedBall (h.tube x hx).1) (R.cont hi h)
    (fun x hx => R.speed _ hi x (Icc_subset_Icc_right h.last.2 hx)
      _ (ball_subset_closedBall (h.tube _ hx).1) _ (ball_subset_closedBall (h.tube _ hx).2)
      _ ⟨(neg_nonpos.mpr R.radius.le).trans h.eps.1.le,h.eps.2⟩)

theorem identify (hi : i ∈ K) (h : (D i).Motion ρ δ e b W Y)
    {Z : Track n d} (hz : (D i).Travels δ e b Z) :
    EqOn Z.w W (Icc (D i).a b) ∧ EqOn Z.y Y (Icc (D i).a b) ∧
    ∀ t ∈ Icc (D i).a b, Z.T t = (∫ x in (D i).a..t, (D i).k x (W x) (Y x) e)/e := by
  obtain ⟨hw,hy⟩ := R.straight_unique hi (Ioc_subset_Icc_self h.eps) h.last
    (hz.1.trans h.slow.symm) (hz.2.1.trans h.fast.symm) hz.2.2.2.1 h.ode h.tube
  refine ⟨hw,hy,?_⟩
  intro t ht
  have he := (R.cont hi (h.mono ht)).div_const e
  have hd (x) (hx : x ∈ Icc (D i).a t) :
      HasDerivAt Z.T ((D i).k x (W x) (Y x) e/e) x := by
    have hx' := Icc_subset_Icc_right ht.2 hx
    rw [← hw hx',← hy hx']
    exact (hz.2.2.2.2.2.1 x hx').2
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (by rwa [uIcc_of_le ht.1] at hx)) (he.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_div,hz.2.2.1,sub_zero] at hh
  exact hh.symm

theorem incoming (hi : i ∈ K) (h : (D i).Motion ρ δ e (D i).u W Y) :
    let Z := (D i).incoming δ e
    (D i).Travels δ e (D i).u Z ∧ EqOn Z.w W (Icc (D i).a (D i).u) ∧
      EqOn Z.y Y (Icc (D i).a (D i).u) ∧
      ∀ t ∈ Icc (D i).a (D i).u, Z.T t = (∫ x in (D i).a..t, (D i).k x (W x) (Y x) e)/e := by
  obtain ⟨T,hT⟩ := R.travels hi h
  have hz := Classical.epsilon_spec (p := (D i).Travels δ e (D i).u) ⟨_,hT⟩
  exact ⟨hz,R.identify hi h hz⟩

end Plant
end Passage
end ReturnLaws
