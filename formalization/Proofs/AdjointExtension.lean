module

public import Statement
public import Proofs.AdjointPhysical
public import Proofs.LayerLocal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Smooth row and rate on a small parameter interval with an explicit lower bound -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
variable {V : ℝ → Vec n} {W : ℝ → Row n} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ → ℝ → E} {c : ℝ}


theorem poly_near (h : ∀ j, SmoothNear (p j) I) (k : ℕ) :
    SmoothNear (Function.uncurry (poly p k)) (I ×ˢ univ) := by
  apply SmoothNear.of_eventually
  intro z hz
  have hh : ∀ᶠ x in 𝓝 z.1, ∀ j : Fin (k+1), ContDiffAt ℝ ∞ (p j) x :=
    eventually_all.mpr fun j => (h _).eventually hz.1
  filter_upwards [continuousAt_fst.eventually hh] with y hy
  exact poly_cd (fun i hi => hy ⟨i,Nat.lt_succ_of_le hi⟩) _

theorem thin {U : Set (ℝ × ℝ)} (hI : IsCompact I) (ho : IsOpen U) (hs : I ×ˢ {0} ⊆ U) :
    ∃ r > 0, I ×ˢ Icc 0 r ⊆ U := by
  obtain ⟨A,V,_,hv,ha,ht,hu⟩ := generalized_tube_lemma hI isCompact_singleton ho hs
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (ht (mem_singleton 0)))
  refine ⟨r,hr,Subset.trans ?_ hu⟩
  intro z hz
  exact ⟨ha hz.1,hh (Metric.mem_closedBall.mpr (by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hz.2.1]; exact hz.2.2))⟩

structure Extension (D : DualSeries n) (k : ℕ) (I : Set ℝ) (c : ℝ) where
  row : ℝ × ℝ → Row n
  rate : ℝ × ℝ → ℝ
  radius : ℝ
  pos : 0 < radius
  row_cd : ContDiff ℝ ∞ row
  rate_cd : ContDiff ℝ ∞ rate
  lower : ∀ z, c ≤ rate z
  row_eq : EqOn row (Function.uncurry (poly D.row k)) (I ×ˢ Icc 0 radius)
  rate_eq : EqOn rate (Function.uncurry (poly D.α k)) (I ×ˢ Icc 0 radius)

theorem Formal.extend (h : Formal B V W D I) (hI : IsCompact I)
    (hc : ∀ x ∈ I, c < D.α 0 x) (k : ℕ) : Nonempty (Extension D k I c) := by
  let f := Function.uncurry (poly D.α k)
  have hs : I ×ˢ ({0} : Set ℝ) ⊆ I ×ˢ (univ : Set ℝ) := prod_mono Subset.rfl (subset_univ _)
  have hp : ∀ z ∈ I ×ˢ ({0} : Set ℝ), c < f z := by
    rintro ⟨x,e⟩ ⟨hx,(rfl : e = 0)⟩
    simpa only [f,Function.uncurry_apply_pair,poly_zero] using hc x hx
  have ha := (poly_near h.rates k).mono hs
  have hg : SmoothNear (fun z => Real.sqrt (f z - c)) (I ×ˢ {0}) := by
    apply SmoothNear.of_eventually
    intro z hz
    have hh : ∀ᶠ y in 𝓝 z, c < f y :=
      (ha.at_point hz).continuousAt.eventually (lt_mem_nhds (hp z hz))
    filter_upwards [ha.eventually hz,hh] with y hy hy'
    exact (hy.sub contDiffAt_const).sqrt (sub_pos.mpr hy').ne'
  have ht := hI.prod (isCompact_singleton (x := (0:ℝ)))
  obtain ⟨g,hg,_,U,hu,hs₁,he⟩ := Flow.extend ht hg
  obtain ⟨q,hq,_,A,hA,hs₂,hq'⟩ := Flow.extend ht ((poly_near h.rows k).mono hs)
  obtain ⟨r,hr,hsub⟩ := thin hI ((hu.inter hA).inter (isOpen_interior (s := {z | c < f z})))
    (fun z hz => ⟨⟨hs₁ hz,hs₂ hz⟩,mem_interior_iff_mem_nhds.mpr
      ((ha.at_point hz).continuousAt.eventually (lt_mem_nhds (hp _ hz)))⟩)
  refine ⟨⟨q,fun z => c+(g z)^2,r,hr,hq,contDiff_const.add (hg.pow _),
    fun _ => le_add_of_nonneg_right (sq_nonneg _),
    hq'.mono (fun _ hz => (hsub hz).1.2),?_⟩⟩
  intro z hz
  have hh : c < f z := interior_subset (hsub hz).2
  change c+(g z)^2 = f z
  rw [he (hsub hz).1.1,Real.sq_sqrt (sub_nonneg.mpr hh.le),add_sub_cancel]

end Adjoint
end ReturnLaws
