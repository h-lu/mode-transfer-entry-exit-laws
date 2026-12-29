module

public import Statement
public import Proofs.MiddleFamily

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Identification of the selected physical trajectory and exclusion through u -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))
variable (Z : R.Forward id)

def Recognized (Z : R.Forward id) (i : Vec q) (δ e : ℝ) :=
  let P := D i
  let U := P.incoming δ e
  (P.Motion ρ δ e P.u (Z.slow i δ e) (Z.fast i δ e)) ∧
  P.Travels δ e P.u U ∧ Enters U.y P.a δ ∧ Inside U.y δ P.a P.u ∧
  EqOn U.w (Z.slow i δ e) (Icc P.a P.u) ∧ EqOn U.y (Z.fast i δ e) (Icc P.a P.u)

theorem recognize (hi : i ∈ K) (hs : (D i).Short X l) (hδ : H.Tiny δ)
    (he : e ∈ Ioc 0 H.r) (hd : F.Inward δ e)
    (ht : ∀ x ∈ Icc ((D i).a+l) (D i).u, Z.line i δ e x ∈ (D i).nearby ρ ∧
      ‖Z.fast i δ e x‖ < δ) : Recognized Z i δ e := by
  have ha := R.base.entry _ hi
  have h₀ : ∀ x ∈ Icc (D i).a (D i).u, Z.line i δ e x ∈ (D i).nearby ρ := by
    intro x hx
    rcases le_total x ((D i).a+l) with hl|hl
    · exact F.early_tube Z hi hδ hs he ⟨hx.1,hl⟩
    exact (ht _ ⟨hl,hx.2⟩).1
  have hm := Z.motion hi δ ⟨he.1,he.2.trans H.sub⟩ ⟨ha.au.le,ha.uv⟩ h₀
  obtain ⟨hu,hw,hy,_⟩ := R.incoming hi hm
  have hi' := (Z.agrees F hs he.1 δ).entrance he.1 hs.pos (hd _ hi).1 (hd _ hi).2
  refine ⟨hm,hu,enters_congr ha.au hi'.1 hy,?_,hw,hy⟩
  intro x hx
  rw [hy (Ioc_subset_Icc_self hx)]
  rcases le_total x ((D i).a+l) with hl|hl
  · exact hi'.2 x ⟨hx.1,hl⟩
  exact (ht _ ⟨hl,hx.2⟩).2

theorem recognized (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hl : 0 < l) (hs : ∀ i ∈ K, (D i).Short X l) (hd : Small (F.Inward δ)) :
    Small fun e => ∀ i ∈ K, Recognized Z i δ e := by
  obtain ⟨C,hC,M,hM,B,hB,η,hη,hf⟩ := F.middle Z hr hx hδ hl hs
  filter_upwards [Ioo_mem_nhdsGT H.radius,hd,hf,ScaleLimit.mul_small H.r (half_pos R.radius),
    slack_small hη (1+C*M) (half_pos R.radius),slack_small hη 1 hδ.1]
    with e he hi₀ hb h₀ h₁ h₂ i hi
  refine F.recognize Z hi (hs _ hi) hδ ⟨he.1,he.2.le⟩ hi₀ (fun x hx' => ?_)
  have hw := F.displaced hi hδ (hr.stop hx) (Ioo_subset_Icc_self he)
  rw [one_mul] at h₂
  rw [mul_comm] at h₀
  exact (hb i hi).stays hx' (hw.trans h₀.le) h₁ h₂ (hδ.2.1.le.trans H.sub)

theorem Recognized.agrees {Z : R.Forward id} (hz : Recognized Z i δ e)
    (F : H.Walk (Stop.reflect X H.r)) (hl : (D i).Short X l) (he : 0 < e) :
    let Y := (D i).incoming δ e
    F.Agrees i δ e l Y.w Y.y := by
  dsimp only
  intro t ht
  have hv := Short.scale he ht
  have hs : (D i).a+e*t ∈ Icc (D i).a (D i).u :=
    ⟨le_add_of_nonneg_right hv.1,(add_le_add le_rfl hv.2).trans hl.section_lt.le⟩
  rw [hz.2.2.2.2.1 hs,hz.2.2.2.2.2 hs]
  exact Z.agrees F hl he δ t ht

theorem selected_incoming (hr : H.Narrow r) (hx : Stop X r) (hδ : H.Tiny δ)
    (hd : Small (F.Inward δ)) :
    Small fun e => ∀ i ∈ K, Recognized Z i δ e := by
  obtain ⟨l,hl⟩ := R.base.short hx
  rcases K.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact Eventually.of_forall (by simp [h])
  exact F.recognized Z hr hx hδ (hl i hi).pos hl hd

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
