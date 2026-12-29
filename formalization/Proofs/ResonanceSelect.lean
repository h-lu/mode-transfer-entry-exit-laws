module

public import Statement
public import Proofs.ResonanceTarget
public import Proofs.ResonanceHit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Exact mixed cancellations and the sequence for each prescribed target -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Branch Metric
open scoped Real ComplexConjugate
variable {n k m : ℕ} {G : Graded n k 0} {i j : Fin k}
  {a b e l r t u v s x y p q ε η α β σ δ ρ M K : ℝ} {z w : ℂ}

open Passage Passage.Plant
variable {d j₀ : ℕ} {P : Passage n d 1} {X f : ℝ → ℝ}
  {χ γ C L μ B N U H τ tol R c ξ D : ℝ}
local notation "u₀" => P.left onlyCut
local notation "v₀" => P.right onlyCut

theorem Chain.realize (hc : G.Chain m u₀ v₀)
    (hf : Alternates k m (P.fixedAmp δ χ))
    (hs : Small fun e => P.HitControl γ δ e χ M μ)
    (ha : Small fun e => P.Travels δ e P.u (P.incoming δ e) ∧ ContinuousAt (P.rawAmp δ χ) e)
    (hC : 0 < C) (hξ : 0 < ξ)
    (hm : Small fun e => (P.signedRate G m).MixedData X δ e η C ξ ∧
      (P.signedRate G m).rawAmp δ η e = P.rawAmp δ χ e) :
    (P.signedRate G m).Resonance X δ η := by
  have hv : Small fun e => ContinuousAt (P.fixedAmp δ χ) e :=
    (ScaleLimit.pos.and ha).mono fun _ h => fixed_cont h.1 h.2.2
  constructor
  · obtain ⟨e,he,ht⟩ := hf.zeros hv (hs.and (ha.and hm))
    refine ⟨e,he,C,hC,ξ,hξ,fun j => ?_⟩
    obtain ⟨⟨h,⟨hu,_⟩,h₁,h₂⟩,hz⟩ := ht j
    have h₀ := (P.fixed_zero ..).mp hz
    have hz' : P.rawAmp δ χ (e j) = 0 :=
      (mul_eq_zero.mp h₀).resolve_left (Real.exp_pos _).ne'
    exact ⟨hu,h₁,by rw [amp_raw,h₂,hz',mul_zero],
      h.exclude _ h.side.v_mem (fun hn => (hn h₀).elim)⟩
  intro b' hb
  have h₀ : b' ∈ Ico P.b P.v := hb
  obtain ⟨_,h⟩ := hs.exists
  have hstep := (((ScaleLimit.id_zero.const_mul M).add hc.vanishing_space).const_mul M)
  have hlimit := (ScaleLimit.id_zero.const_mul (Passage.Plant.reach M δ)).add hstep
  simp only [mul_zero,add_zero] at hstep hlimit
  obtain ⟨e,he,ht⟩ := hf.target hv (h.after h₀).2
    (hs.and (hstep.eventually (gt_mem_nhds (sub_pos.mpr h₀.2))))
  have hh (j) := (ht j).1.1.delayed h₀
    (Real.rpow_pos_of_pos (he.2.1 j) (exponent k m)).le (ht j).1.2.le (ht j).2.1 (ht j).2.2
  choose x hx Y hY ho hd using hh
  refine ⟨e,x,he,?_,fun j => ⟨hx j,Y j,hY j,ho j⟩⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (Real.norm_eq_abs _).le.trans (hd j))
    (hlimit.comp he.2.2)

end Graded
end ReturnLaws
