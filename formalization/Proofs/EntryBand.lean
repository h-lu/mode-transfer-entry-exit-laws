module

public import Statement
public import Proofs.AdjointExtension
public import Proofs.EntryRemainder

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A common rate bound for all sufficiently short stops -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}

def Narrow (H : R.Gauge) (r : ℝ) :=
  0 < r ∧ r ≤ H.r ∧ ∀ i ∈ K, ∀ x ∈ (D i).early r,
    (D i).lam (D i).a - 2*H.μ < (D i).lam x

theorem narrow (H : R.Gauge) : ∃ r, H.Narrow r := by
  obtain ⟨u,hu,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (R.base.sites_compact.uniformContinuousOn_of_continuous R.base.lam_cont) H.μ H.damping
  refine ⟨min H.r (u/2),lt_min H.radius (half_pos hu),min_le_left _ _,?_⟩
  intro i hi x hx
  have hx' := (Icc_subset_Icc_right (add_le_add_right (min_le_left H.r (u/2)) (D i).a) hx)
  have ha := left_mem_Icc.mpr (R.base.entry i hi).order.le
  have hs := hd (i,(D i).a) ⟨hi,ha⟩ (i,x) ⟨hi,(H.early_regular hi hx').1⟩ (by
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,abs_sub_comm (D i).a x,
      abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact max_lt hu (lt_of_le_of_lt (sub_le_iff_le_add'.mpr hx.2)
      ((min_le_right _ _).trans_lt (half_lt_self hu))))
  change dist ((D i).lam (D i).a) ((D i).lam x) < H.μ at hs
  rw [Real.dist_eq] at hs
  linarith [(abs_lt.mp hs).2,H.damping]

theorem Narrow.stop (hr : H.Narrow r) (hx : Stop X r) : Stop X H.r :=
  ⟨hx.1,fun _ ht => Icc_subset_Icc_right hr.2.1 (hx.2.1 ht),hx.2.2⟩

variable {T : DualSeries n}

theorem Narrow.extension (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hd : (D i).Dual X δ T) (k : ℕ) :
    ∃ s > 0, MapsTo X (Ici 0) (Icc 0 s) ∧
      Nonempty (Adjoint.Extension T k ((D i).early s) ((D i).lam (D i).a - 2*H.μ)) := by
  obtain ⟨F⟩ := H.walk (hr.stop hx)
  obtain ⟨u,_,hg,hf⟩ := (F.germ hi hδ (hr.stop hx)).common hd
  have he : (D i).early (min r u) ⊆ (D i).early u :=
    Icc_subset_Icc_right (add_le_add_right (min_le_right _ _) _)
  refine ⟨min r u,lt_min hr.1 hg.radius,fun _ ht =>
    ⟨(hg.stop ht).1,le_min (hx.2.1 ht).2 (hg.stop ht).2⟩,
    (hf.restrict he).extend isCompact_Icc ?_ k⟩
  intro x h
  rw [(hf.init x (he h)).2,hg.speed_eq _ (he h)]
  exact hr.2.2 i hi x (Icc_subset_Icc_right (add_le_add_right (min_le_left _ _) _) h)

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def sample (D : Vec q → Passage n d m) (Z : ℝ → ℝ) (g : ℝ × ℝ → E) :
    Field (Vec q) E :=
  fun i t e => g (location D Z i t e).2

include F in
theorem sample_jet (hδ : H.Tiny δ) (hx : Stop X H.r) {g : ℝ × ℝ → E}
    (hc : ContDiff ℝ ∞ g) (k : ℕ) : Jet H.zone k 0 (sample D (Stop.reflect X H.r) g) := by
  have hl : Bound H.zone (location D (Stop.reflect X H.r)) := by
    obtain ⟨C,hC,h⟩ := F.data_bound hδ
    exact ⟨C,hC,fun i hi t ht e he => (norm_fst_le (F.data δ i t e).1).trans
      ((norm_fst_le _).trans (h i hi t ht e he))⟩
  exact (F.location_jet (Stop.reflect_jet H.radius hx) k).map hl (hc.comp contDiff_snd)

include F in
theorem sample_cd (i : Vec q) {g : ℝ × ℝ → E} (hc : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Function.uncurry (timed (sample D (Stop.reflect X H.r) g) i)) :=
  hc.comp (F.args_cd i 0).fst.fst.snd

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
