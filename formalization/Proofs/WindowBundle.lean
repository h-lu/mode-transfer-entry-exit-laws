module

public import Statement
public import Proofs.WindowFamily
public import Proofs.GradeJets

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The window family as a one-parameter input to the existing reduction -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

open ReturnLaws.Graded Reduction

def bundle (W : Window n) (F : ℝ → ℝ → Op n) : Graded n 2 1 where
  A := fun v _ => F (coordinate 0 v)
  R := fun v => W.basis (F (coordinate 0 v))
  c := 0
  lc := 0
  lo := 0
  hi := 1
  level := Fin.val
  D₀ := 0
  U := 0

def includeParam (r : ℝ) : Vec 1 := r • axis 0

@[simp] theorem readParam (r : ℝ) : coordinate 0 (includeParam r) = r := by
  simp [includeParam]

theorem cd_include : ContDiff ℝ ∞ includeParam := contDiff_id.smul contDiff_const

theorem base_bundle (W : Window n) (F : ℝ → ℝ → Op n) (v : Vec 1) (x : ℝ) :
    (W.bundle F).baseMat v x =
      (W.basis (F (coordinate 0 v)) x).inverse * F (coordinate 0 v) x *
        W.basis (F (coordinate 0 v)) x := rfl

theorem M_zero (W : Window n) (f : ℝ → Op n) (t : ℝ) :
    W.M f 0 t = groupBlock 2 ((W.basis f t).inverse * f t * W.basis f t) :=
  (W.bundle (fun _ => f)).star_zero 3 0 t

theorem M_bundle (W : Window n) (F : ℝ → ℝ → Op n) (r η t : ℝ) :
    (W.bundle F).reduced 3 (includeParam r,η,t) = W.M (F r) η t := by
  change W.M (F (coordinate 0 (includeParam r))) η t = _
  rw [readParam]

namespace Family
variable (h : W.Family F)
include h

theorem rank : 2 ≤ n := (h.reference (left_mem_Icc.mpr h.span.le)).1

theorem near (ht : t ∈ Icc W.a W.b) (J : ℕ) :
    ∀ᶠ p : Args 1 in 𝓝 (0,0,t), Cyclic W (F (coordinate 0 p.1)) p.2.2 ∧
      ∀ j ≤ J, (W.bundle F).Regular j p := by
  let c := coordinate (0 : Fin 1)
  let G := W.bundle F
  let π := fun v : Vec 1 × ℝ => (c v.1,v.2)
  let ρ := fun v : Args 1 => (c v.1,v.2.2)
  have hd : ContDiff ℝ ∞ π := (c.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have he : ContDiff ℝ ∞ ρ := (c.contDiff.comp contDiff_fst).prodMk contDiff_snd.snd
  have hr : ∀ᶠ q in 𝓝 (π (0,t)), Cyclic W (F q.1) q.2 ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => W.basis (F p.1) p.2) q := by
    simpa only [π,map_zero] using h.frame ht
  have hb : ∀ᶠ q in 𝓝 (ρ (0,0,t)), ContDiffAt ℝ ∞ (Function.uncurry F) q := by
    simpa only [ρ,map_zero] using h.smooth t ht
  have hf : ∀ᶠ v in 𝓝 ((0:Vec 1),t), ContDiffAt ℝ ∞ (fun v : Vec 1 × ℝ => G.R v.1 v.2) v :=
    ((hd.continuous.tendsto _).eventually hr).mono fun v hv => hv.2.comp v hd.contDiffAt
  have hg : ∀ᶠ v in 𝓝 ((0:Vec 1),0,t), ContDiffAt ℝ ∞ G.generator v :=
    ((he.continuous.tendsto _).eventually hb).mono fun v hv => hv.comp v he.contDiffAt
  have hs := hr.self_of_nhds.1.split
  have hj (j : ℕ) : ∀ᶠ v in 𝓝 ((0:Vec 1),0,t), G.Regular j v :=
    regular_eventually (G := G) (ξ := 0) (x := t) h.rank hs.2.2.2 (inversePair_iff.mp hs.2.1) hf hg j
  have hw := (he.continuous.tendsto (0,0,t)).eventually hr
  exact (hw.mono fun _ hx => hx.1).and
    ((eventually_all_finite (finite_Iic J)).mpr (fun j _ => hj j))

theorem M_smooth (ht : t ∈ Icc W.a W.b) (η : ℝ) :
    ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (0,η,t),
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => W.M (F q.1) q.2.1 q.2.2) q := by
  let π := fun q : ℝ × ℝ × ℝ => (includeParam q.1,(0:ℝ),q.2.2)
  have hp : ContDiff ℝ ∞ π :=
    (cd_include.comp contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd.snd)
  have he : π (0,η,t) = (0,0,t) := by simp [π,includeParam]
  have hv := h.near ht 3
  rw [← he] at hv
  filter_upwards [(hp.continuous.tendsto _).eventually hv] with q hq
  have hy : (W.bundle F).Regular 3 (includeParam q.1,0,q.2.2) := hq.2 3 le_rfl
  have hh : ContDiffAt ℝ ∞ (fun u : ℝ × ℝ × ℝ => (includeParam u.1,u.2)) q :=
    (cd_include.contDiffAt.comp q contDiffAt_fst).prodMk contDiffAt_snd
  have hj : ContDiffAt ℝ ∞ ((W.bundle F).reduced 3) (includeParam q.1,q.2) :=
    Graded.Regular.reduced_smooth (G := W.bundle F) (ξ := includeParam q.1) (x := q.2.2) hy q.2.1
  have hc := hj.comp q (f := fun u : ℝ × ℝ × ℝ => (includeParam u.1,u.2)) hh
  apply hc.congr_of_eventuallyEq
  apply Eventually.of_forall
  rintro ⟨r,u,v⟩
  rw [Function.comp_apply,M_bundle]

end Family

end Window
end ReturnLaws
