module

public import Statement
public import Proofs.AirySide

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Two continuous spatial derivatives on a moving closed interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Airy
open Metric
open scoped ComplexConjugate Real
variable {x y t r s a b u v w h p q ε C K M α β δ η ρ σ : ℝ} {j n m : ℕ}
  {z c d f g l Z D E F : ℂ} {Q : ℝ → ℝ}

variable {𝒦 : Set (ℝ → ℝ)}

namespace Side
variable {S : Side a b 𝒦} {i : Member a b 𝒦}

/-- Continuous families of derivatives taken within the closed moving interval. -/
def Joint (S : Side a b 𝒦) (f : (Member a b 𝒦) → ℝ → ℝ) := ContinuousOn f.uncurry S.tube

structure Diff (S : Side a b 𝒦) (f g : (Member a b 𝒦) → ℝ → ℝ) : Prop where
  self : S.Joint f
  slope : S.Joint g
  dx : ∀ i, ∀ x ∈ S.span i, HasDerivWithinAt (f i) (g i x) (S.span i) x

structure Twice (S : Side a b 𝒦) (f : (Member a b 𝒦) → ℝ → ℝ) where
  d : (Member a b 𝒦) → ℝ → ℝ
  dd : (Member a b 𝒦) → ℝ → ℝ
  first : S.Diff f d
  second : S.Diff d dd

variable {f g f' g' : (Member a b 𝒦) → ℝ → ℝ}

theorem Joint.slice (hf : S.Joint f) (i : (Member a b 𝒦)) : ContinuousOn (f i) (S.span i) := by
  unfold Joint at hf
  exact hf.comp (f := fun x => (i,x)) (continuous_const.prodMk continuous_id).continuousOn fun _ ht => ht

theorem Diff.scale (hf : S.Diff f f') (c : ℝ) :
    S.Diff (fun i x => f i x*c) (fun i x => f' i x*c) :=
  ⟨ContinuousOn.mul hf.self continuousOn_const,ContinuousOn.mul hf.slope continuousOn_const,
    fun i x hx => (hf.dx i x hx).mul_const _⟩

theorem Diff.add (hf : S.Diff f f') (hg : S.Diff g g') :
    S.Diff (fun i x => f i x+g i x) (fun i x => f' i x+g' i x) :=
  ⟨ContinuousOn.add hf.self hg.self,ContinuousOn.add hf.slope hg.slope,
    fun i x hx => (hf.dx i x hx).add (hg.dx i x hx)⟩

theorem Diff.mul (hf : S.Diff f f') (hg : S.Diff g g') :
    S.Diff (fun i x => f i x*g i x) (fun i x => f' i x*g i x + f i x*g' i x) :=
  ⟨ContinuousOn.mul hf.self hg.self,
    (ContinuousOn.mul hf.slope hg.self).add (ContinuousOn.mul hf.self hg.slope),
    fun i x hx => (hf.dx i x hx).mul (hg.dx i x hx)⟩

theorem Diff.power (hf : S.Diff f f') (hp : ∀ i, ∀ x ∈ S.span i, 0 < f i x) (c : ℝ) :
    S.Diff (fun i x => f i x ^ c) (fun i x => f' i x*c*f i x ^ (c-1)) := by
  have h (p : ℝ) : S.Joint (fun i x => f i x ^ p) :=
    ContinuousOn.rpow_const hf.self fun z hz => Or.inl (hp _ _ hz).ne'
  exact ⟨h _,ContinuousOn.mul (hf.scale c).slope (h _),
    fun i x hx => (hf.dx i x hx).rpow_const (.inl (hp i x hx).ne')⟩

def Twice.mul (hf : S.Twice f) (hg : S.Twice g) : S.Twice (fun i x => f i x*g i x) :=
  ⟨_,_,hf.first.mul hg.first,(hf.second.mul hg.first).add (hf.first.mul hg.second)⟩

def Twice.power (hf : S.Twice f) (hp : ∀ i, ∀ x ∈ S.span i, 0 < f i x) (c : ℝ) :
    S.Twice (fun i x => f i x ^ c) :=
  ⟨_,_,hf.first.power hp c,(hf.second.scale c).mul (hf.first.power hp (c-1))⟩

theorem potential (S : Side a b 𝒦) (hn : n ≤ 3) :
    S.Joint (fun i => i.jetAt n) :=
  Member.evaluate hn continuousOn_fst continuousOn_snd fun p hp => S.sub p.1 hp

theorem potential_diff (S : Side a b 𝒦) (hn : n ≤ 2) :
    S.Diff (fun i => i.jetAt n) (fun i => i.jetAt (n+1)) :=
  ⟨S.potential (by omega),S.potential (by omega),
    fun i x hx => (i.next hn (S.sub i hx)).mono (S.sub i)⟩

def slopeData (S : Side a b 𝒦) : S.Twice (fun i x => i.jetAt 1 x * S.σ) :=
  ⟨_,_,(S.potential_diff (by decide : 1 ≤ 2)).scale S.σ,(S.potential_diff le_rfl).scale S.σ⟩

end Side

end Airy
end ReturnLaws
