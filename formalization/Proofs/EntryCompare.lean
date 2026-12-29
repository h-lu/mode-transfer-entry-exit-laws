module

public import Statement
public import Proofs.EntrySamples

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## All incident coefficients agree for different stops and sufficient truncations -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer
open Taylor
variable {Z : ℝ → ℝ} {U : DualSeries n} {u : ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r)) (G : H.Walk (Stop.reflect Z H.r))
variable {s' : ℝ}
variable (A : Adjoint.Extension T k ((D i).early s) ((D i).lam (D i).a - 2*H.μ))
  (A' : Adjoint.Extension U j ((D i).early s') ((D i).lam (D i).a - 2*H.μ))

theorem test_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (hz : Stop Z H.r)
    (hd : (D i).Dual X δ T) (hd' : (D i).Dual Z δ U)
    (hs : MapsTo X (Ici 0) (Icc 0 s)) (hs' : MapsTo Z (Ici 0) (Icc 0 s'))
    (hu : 0 < u) (hm : Adjoint.Match T U j ((D i).early u)) (hj : j ≤ k) (ht : 0 ≤ t) :
    Same j (fun e => F.test A δ e t) (fun e => G.test A' δ e t) := by
  have hrow := F.sample_compare G hx hz ht hd.origin.1 hd'.origin.1 A.row_cd A'.row_cd
    A.row_eq A'.row_eq hs hs' A.pos A'.pos hu hm.row hj
  have hp := Same.primitive (f := timed (sample D (Stop.reflect X H.r) A.rate) i)
    (g := timed (sample D (Stop.reflect Z H.r) A'.rate) i)
    (F.sample_cd i A.rate_cd) (G.sample_cd i A'.rate_cd) ht
    (fun _ hv => F.sample_compare G hx hz hv.1 hd.origin.2 hd'.origin.2
      A.rate_cd A'.rate_cd A.rate_eq A'.rate_eq hs hs' A.pos A'.pos hu hm.scalar hj)
  exact (hp.map (φ := fun x => Real.exp (-x)) (contDiffAt_id.neg.exp)).mul
    (hrow.apply (F.correction_match G hi hδ hx hz ht j))

theorem test_coeff (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hs : MapsTo X (Ici 0) (Icc 0 s)) (ht : 0 ≤ t) (j : ℕ) :
    coeff j (fun e => F.test A δ e t) =
      coeff j (fun e => (D i).integrand X δ T k e t) := by
  apply Adjoint.right_coeff
  filter_upwards [Icc_mem_nhdsGE A.pos,Icc_mem_nhdsGE H.radius] with e he he'
  exact F.test_eq A hi hδ hx hs he' he ht

end Walk

theorem Narrow.compare (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X r)
    (hz : Stop Z r) (hd : (D i).Dual X δ T) (hd' : (D i).Dual Z δ U) (hj : j ≤ k) :
    coeff j ((D i).seriesValue X δ T k) = coeff j ((D i).seriesValue Z δ U j) := by
  have hx' := hr.stop hx
  have hz' := hr.stop hz
  obtain ⟨F⟩ := H.walk hx'
  obtain ⟨G⟩ := H.walk hz'
  obtain ⟨u,hu,hm⟩ := F.dual_match G hi hδ hx' hz' hd hd'
  obtain ⟨L⟩ := hr.valid_integral hi hδ hx hd k
  obtain ⟨M⟩ := hr.valid_integral hi hδ hz hd' j
  apply L.compare M (hd.compare_initial hd' hu (hm j) hj)
  intro t ht
  obtain ⟨_,_,hs,⟨A⟩⟩ := hr.extension hi hδ hx hd k
  obtain ⟨_,_,hs',⟨A'⟩⟩ := hr.extension hi hδ hz hd' j
  rw [← F.test_coeff A hi hδ hx' hs ht,← G.test_coeff A' hi hδ hz' hs' ht]
  exact (F.test_match G A A' hi hδ hx' hz' hd hd' hs hs' hu (hm j) hj ht).match_coeff j le_rfl

theorem Narrow.jet_data (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X r) :
    (D i).JetData X δ := by
  have hd := H.dual_exists hi hδ (hr.stop hx)
  refine ⟨hd,H.incident_coeff hi hδ (hr.stop hx),fun T ht => ⟨fun j => ?_,fun _ _ hj =>
    hr.compare hi hδ hx hx ht hd hj⟩⟩
  obtain ⟨L⟩ := hr.valid_integral hi hδ hx ht j
  exact ⟨L.r,L.radius,L.regular⟩

theorem Narrow.incident_same (hr : H.Narrow r) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X r) (hz : Stop Z r) : (D i).E X δ = (D i).E Z δ := by
  funext j
  exact hr.compare hi hδ hx hz (H.dual_exists hi hδ (hr.stop hx))
    (H.dual_exists hi hδ (hr.stop hz)) (le_refl j)

theorem Narrow.uniform_jets (hr : H.Narrow r) : Small fun δ =>
    ∀ i ∈ K, ∀ X, Stop X r → (D i).JetData X δ ∧
    ∀ Z, Stop Z r → (D i).E X δ = (D i).E Z δ :=
  H.tiny.mono fun _ hδ _ hi _ hx =>
    ⟨hr.jet_data hi hδ hx,fun _ hz => hr.incident_same hi hδ hx hz⟩

end Gauge
end Plant
end Passage
end ReturnLaws
