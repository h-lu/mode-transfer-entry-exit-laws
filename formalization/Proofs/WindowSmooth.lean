module

public import Statement
public import Proofs.WindowZero

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth current scalar potential including the two moving-frame derivatives -/

set_option synthInstance.maxHeartbeats 180000
namespace Window
open Metric Duo
variable {n k j i : ℕ} {W : Window n} {F : ℝ → ℝ → Op n} {A B T U : Op n}
  {f : ℝ → Op n} {p : ℝ → Line n} {s t a b l r x y η ε α β δ σ C M K e : ℝ}

abbrev Param := ℝ × ℝ
abbrev Site := Param × ℝ

def potential (W : Window n) (F : ℝ → ℝ → Op n) (p : Param) := W.Q (F p.1) p.2
def traceRate (W : Window n) (F : ℝ → ℝ → Op n) (p : Param) := W.traceCoeff (F p.1) p.2

theorem cd_spatial {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {G : E → ℝ → H} {q : E × ℝ}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry G) q) (i : ℕ) :
    ContDiffAt ℝ ∞ (fun s : E × ℝ => iteratedDeriv i (G s.1) s.2) q := by
  apply partial_iterated (f := fun s : E × ℝ => G s.1) (g := Prod.snd) _ contDiffAt_snd
  exact hg.comp (q,q.2) (f := fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) (by fun_prop)

theorem cd_spatial_deriv {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {G : E → ℝ → H} {q : E × ℝ}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry G) q) :
    ContDiffAt ℝ ∞ (fun s : E × ℝ => deriv (G s.1) s.2) q := by
  simpa only [iteratedDeriv_one] using cd_spatial hg 1

def familyM (W : Window n) (F : ℝ → ℝ → Op n) (p : Param) := W.M (F p.1) p.2
def familyChart (W : Window n) (F : ℝ → ℝ → Op n) (p : Param) := W.chart (F p.1) p.2

structure Coefficients (W : Window n) (F : ℝ → ℝ → Op n) (q : Site) : Prop where
  matrix : ContDiffAt ℝ ∞ (Function.uncurry (W.familyM F)) q
  chart : ContDiffAt ℝ ∞ (Function.uncurry (W.familyChart F)) q
  valid : InversePair (W.familyChart F q.1 q.2) (W.familyChart F q.1 q.2).inverse

theorem scalar_rule {M H : Param → ℝ → Op 2} {q : Site}
    (hm : ContDiffAt ℝ ∞ (Function.uncurry M) q)
    (hc : ContDiffAt ℝ ∞ (Function.uncurry H) q)
    (hi : InversePair (H q.1 q.2) (H q.1 q.2).inverse) :
    ContDiffAt ℝ ∞ (fun z : Site =>
      ((coordinate 0).comp (M z.1 z.2 * M z.1 z.2 + z.1.2 • deriv (M z.1) z.2)).comp
        (H z.1 z.2).inverse) q := by
  have hr := (hm.mul hm).add (contDiffAt_fst.snd.smul (cd_spatial_deriv hm))
  have hu := ((inversePair_iff.mp hi).contDiffAt_map_inverse (n := ∞)).comp q hc
  exact ((contDiffAt_const (c := coordinate (0 : Fin 2))).clm_comp hr).clm_comp hu

theorem potential_rule {R L : Param → ℝ → ℝ} {q : Site}
    (hb : ContDiffAt ℝ ∞ (Function.uncurry R) q)
    (ha : ContDiffAt ℝ ∞ (Function.uncurry L) q) :
    ContDiffAt ℝ ∞ (fun z : Site =>
      R z.1 z.2 + (L z.1 z.2)^2/4 - z.1.2 * deriv (L z.1) z.2 / 2) q := by
  exact (hb.add ((ha.pow 2).div_const 4)).sub
    ((contDiffAt_fst.snd.mul (cd_spatial_deriv ha)).div_const 2)

namespace Coefficients
variable {q : Site} (hh : W.Coefficients F q)
include hh

theorem scalar : ContDiffAt ℝ ∞ (fun z : Site => W.scalar (F z.1.1) z.1.2 z.2) q := by
  have hv := scalar_rule hh.matrix hh.chart hh.valid
  apply hv.congr_of_eventuallyEq
  filter_upwards with z
  simp only [Window.scalar,familyM,familyChart]

theorem trace : ContDiffAt ℝ ∞ (Function.uncurry (W.traceRate F)) q :=
  hh.scalar.clm_apply contDiffAt_const

theorem smooth : ContDiffAt ℝ ∞ (Function.uncurry (W.potential F)) q := by
  let B := fun p : Param => fun s => W.scalar (F p.1) p.2 s (axis 0)
  have hb : ContDiffAt ℝ ∞ (Function.uncurry B) q :=
    hh.scalar.clm_apply (contDiffAt_const (c := axis 0))
  have hv := potential_rule hb hh.trace
  apply hv.congr_of_eventuallyEq
  filter_upwards with z
  simp only [Function.uncurry,potential,Q,traceRate,B]

end Coefficients

namespace Family
variable (h : W.Family F)
include h

theorem matrix (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ q : Site in 𝓝 (0,t), ContDiffAt ℝ ∞ (Function.uncurry (W.familyM F)) q := by
  let b := fun q : Site => (q.1.1,q.1.2,q.2)
  have hb : ContDiff ℝ ∞ b := by unfold b; fun_prop
  filter_upwards [(hb.continuous.tendsto (0,t)).eventually (h.M_smooth ht 0)] with q hq
  have hh := hq.comp q (f := b) hb.contDiffAt
  exact hh

theorem chart_smooth (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ q : Site in 𝓝 (0,t), ContDiffAt ℝ ∞ (Function.uncurry (W.familyChart F)) q := by
  filter_upwards [h.matrix ht] with q hq
  exact contDiffAt_const.add (cd_outer (contDiffAt_const.clm_comp hq) contDiffAt_const)

theorem coefficients (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ q : Site in 𝓝 (0,t), W.Coefficients F q := by
  have hi : (W.familyChart F 0 t).IsInvertible := by
    apply inversePair_iff.mp
    have hl : W.familyChart F 0 t = 1 := (h.limit ht).chart_zero
    have he : InversePair (W.familyChart F 0 t) 1 := by rw [hl]; exact ⟨one_mul _,one_mul _⟩
    rw [he.inv_eq]
    exact he
  have hv : (Function.uncurry (W.familyChart F) (0,t)).IsInvertible := by
    simpa only [Function.uncurry] using hi
  filter_upwards [h.matrix ht,h.chart_smooth ht,
    (h.chart_smooth ht).self_of_nhds.continuousAt.eventually hv.eventually_nhds] with q hm hc hu
  exact ⟨hm,hc,inversePair_iff.mpr (by simpa only [Function.uncurry] using hu)⟩

theorem potential_smooth (ht : t ∈ Icc W.a W.b) :
    ∀ᶠ q : Site in 𝓝 (0,t), ContDiffAt ℝ ∞ (Function.uncurry (W.potential F)) q :=
  (h.coefficients ht).mono fun _ hq => hq.smooth

end Family

end Window
end ReturnLaws
