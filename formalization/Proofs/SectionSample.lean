module

public import Statement
public import Proofs.SectionSampling
public import Proofs.SectionTruncate
public import Proofs.EntryIntegrand
public import Proofs.LayerExpansion

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Sampling a finite formal series on a common open interval of positive parameters -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {χ ζ c N U z μ : ℝ}
namespace Plant
open SectionJet
variable (R : Plant K D γ ρ)
namespace Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}
open Adjoint
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

open Layer
def positiveZone (K : Set (Vec q)) (s : ℝ) : Zone (Vec q) :=
  ⟨K,Ioo 0 s,isOpen_Ioo⟩

theorem zone_in (hs : s ≤ H.r) : (positiveZone K s).params ⊆ H.zone.params :=
  fun _ ht => ⟨(neg_lt_zero.mpr H.radius).trans ht.1,ht.2.trans_le hs⟩

def posSample (X : ℝ → ℝ) (P : Passage n d m) (e t : ℝ) := P.a + X (e*t)

theorem pos_mem (hx : Stop X r) (ht : 0 ≤ t) (he : 0 ≤ e) (P : Passage n d m) :
    posSample X P e t ∈ P.early r := by
  have hh := hx.2.1 (mul_nonneg he ht)
  exact ⟨le_add_of_nonneg_right hh.1,add_le_add_right hh.2 _⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {p : Vec q → ℕ → ℝ → B}

def Sampled (K : Set (Vec q)) (D : Vec q → Passage n d m) (X : ℝ → ℝ)
    (s : ℝ) (p : Vec q → ℕ → ℝ → B) (k : ℕ) (y : Layer.Field (Vec q) B) :=
  (∀ j, Jet (positiveZone K s) j 0 y) ∧
  (∀ i ∈ K, ContDiff ℝ ∞ (Function.uncurry (timed y i))) ∧
    ∀ i ∈ K, ∀ t ≥ 0, ∀ e ∈ Ioo 0 s, y i t e = poly (p i) k (posSample X (D i) e t) e

include F in
theorem sampled (hx : Stop X H.r) (hs : s ≤ H.r)
    (hp : ∀ j, All K H.strip (fun i => p i j))
    (hc : ∀ i ∈ K, ∀ j, SmoothNear (p i j) (H.strip i)) (k : ℕ) :
    ∃ y, Sampled K D X s p k y := by
  have hh (i : Vec q) : ∃ g : ℝ × ℝ → B, ContDiff ℝ ∞ g ∧ (i ∈ K →
      EqOn g (Function.uncurry (poly (p i) k)) (H.strip i ×ˢ Icc 0 s)) := by
    by_cases hi : i ∈ K
    · have ht : IsCompact (H.strip i ×ˢ Icc 0 s) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨g,hg,_,_,_,hu,he⟩ := Flow.extend ht ((poly_near (hc i hi) k).mono
        (prod_mono Subset.rfl (subset_univ _)))
      exact ⟨g,hg,fun _ => he.mono hu⟩
    exact ⟨fun _ => 0,contDiff_const,fun h => (hi h).elim⟩
  choose g hg he using hh
  let z : Layer.Field (Vec q) (ℝ × ℝ) :=
    fun i t e => (location D (Stop.reflect X H.r) i t e).2
  have hz (i : Vec q) (t : ℝ) (ht : 0 ≤ t) (e : ℝ) (he' : e ∈ Ioo 0 s) :
      z i t e = (posSample X (D i) e t,e) := by
    simp only [z,location,loc,posSample,Stop.pos_arg _ (mul_nonneg he'.1.le ht)]
  let y : Layer.Field (Vec q) B := fun i t e => g i (z i t e)
  have hy (i) (hi : i ∈ K) (t) (ht : 0 ≤ t) (e) (he' : e ∈ Ioo 0 s) :
      y i t e = poly (p i) k (posSample X (D i) e t) e := by
    unfold y
    rw [hz i t ht e he']
    exact he i hi (x := (posSample X (D i) e t,e))
      ⟨pos_mem hx ht he'.1.le _,Ioo_subset_Icc_self he'⟩
  refine ⟨y,?_,fun i _ => F.sample_cd i (hg i),hy⟩
  intro j
  have hw : Jet (positiveZone K s) j 0 z :=
    ((F.location_jet (Stop.reflect_jet H.radius hx) j).project
      (ContinuousLinearMap.snd ℝ (Vec q × ℝ) (ℝ × ℝ))).pull (σ := id) (mapsTo_id K) (zone_in hs)
  have hf := polynomial (p := p) (k := k) H.zone.opened.uniqueDiffOn
    (timeRect H) (fun j _ => hp j)
  have hm : ∀ i ∈ K, ∀ t ≥ 0, MapsTo (z i t) (Ioo 0 s) (H.strip i ×ˢ H.zone.params) := by
    intro i _ t ht e he'
    rw [hz i t ht e he']
    exact ⟨pos_mem hx ht he'.1.le _,zone_in hs he'⟩
  apply (hw.sample hf hm).congr
  intro i hi t ht e he'
  dsimp only
  rw [hy i hi t ht e he',hz i t ht e he']
  rfl

end Walk

end Gauge

end Plant

end Passage
end ReturnLaws
