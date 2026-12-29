module

public import Statement
public import Proofs.EntryBand

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Integrable variations of the full nonlinear incident integrand -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer


structure ValidIntegral (P : Passage n d m) (X : ℝ → ℝ) (δ : ℝ) (T : DualSeries n) (k : ℕ) where
  f : ℝ → ℝ → ℝ
  U : Set ℝ
  r : ℝ
  radius : 0 < r
  inside : Icc 0 r ⊆ U
  control : Controlled f U
  agrees : ∀ e ∈ Icc 0 r, EqOn (f e) (P.integrand X δ T k e) (Ici 0)

namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

variable (A : Adjoint.Extension T k ((D i).early s) ((D i).lam (D i).a - 2*H.μ))

def test (δ : ℝ) (e t : ℝ) :=
  Layer.factor (sample D (Stop.reflect X H.r) A.rate) i t e *
    sample D (Stop.reflect X H.r) A.row i t e (F.correction δ i t e)

theorem test_controlled (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    Controlled (F.test A δ) H.zone.params := by
  apply controlled_product (S := H.zone) (a := fun _ => -((D i).lam (D i).a - 2*H.μ))
    (b := H.rate + H.rate) (p := sample D (Stop.reflect X H.r) A.rate)
    (l := sample D (Stop.reflect X H.r) A.row) (N := F.correction δ) (i := i)
    hi _ (F.sample_cd i A.row_cd) (fun j _ => F.sample_cd j A.rate_cd)
    (fun e he t _ => F.correction_cd hi hδ hx he t) _
    (F.sample_jet hδ hx A.row_cd) (F.sample_jet hδ hx A.rate_cd)
    (F.correction_jet hδ (Stop.reflect_jet H.radius hx))
  · rw [Pi.add_apply,rate]
    linarith only [H.damping,H.start hi]
  intro j _ t _ e _
  rw [neg_neg]
  exact A.lower _

theorem sample_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × ℝ → E} {p : ℕ → ℝ → E}
    (hg : EqOn g (Function.uncurry (Adjoint.poly p k)) ((D i).early s ×ˢ Icc 0 r))
    (hs : MapsTo X (Ici 0) (Icc 0 s)) (he : e ∈ Icc 0 r) (ht : 0 ≤ t) :
    sample D (Stop.reflect X H.r) g i t e =
      trunc k (fun j => p j ((D i).a + X (e*t))) e := by
  have h := hs (mul_nonneg he.1 ht)
  rw [sample,location]
  dsimp only [loc]
  rw [Stop.pos_arg _ (mul_nonneg he.1 ht)]
  exact hg (x := ((D i).a + X (e*t),e))
    ⟨⟨le_add_of_nonneg_right h.1,add_le_add_right h.2 _⟩,he⟩

theorem test_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hs : MapsTo X (Ici 0) (Icc 0 s))
    (he : e ∈ Icc 0 H.r) (he' : e ∈ Icc 0 A.radius) (ht : 0 ≤ t) :
    F.test A δ e t = (D i).integrand X δ T k e t := by
  rw [test,sample_eq (H := H) A.row_eq hs he' ht,F.correction_eq_remainder hi hδ hx he ht]
  unfold integrand Layer.factor Layer.integrate primitive
  congr 3
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  exact fun z hz => sample_eq (H := H) A.rate_eq hs he' hz.1

end Walk

theorem Narrow.valid_integral (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hd : (D i).Dual X δ T) (k : ℕ) :
    Nonempty ((D i).ValidIntegral X δ T k) := by
  obtain ⟨F⟩ := H.walk (hr.stop hx)
  obtain ⟨s,_,hs,⟨A⟩⟩ := hr.extension hi hδ hx hd k
  have hh := half_lt_self H.radius
  refine ⟨⟨F.test A δ,H.zone.params,min (H.r/2) A.radius,lt_min (half_pos H.radius) A.pos,
    fun e he => ⟨(neg_lt_zero.mpr H.radius).trans_le he.1,
      (he.2.trans (min_le_left _ _)).trans_lt hh⟩,
    F.test_controlled A hi hδ (hr.stop hx),?_⟩⟩
  exact fun e he t ht => F.test_eq A hi hδ (hr.stop hx) hs
    ⟨he.1,(he.2.trans (min_le_left _ _)).trans hh.le⟩ ⟨he.1,he.2.trans (min_le_right _ _)⟩ ht

end Gauge
end Plant
end Passage
end ReturnLaws
