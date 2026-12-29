module

public import Statement
public import Proofs.PassageTime

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Actual physical trajectories obtained from the straightened system -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

variable {W : ℝ → Vec d} {Y : ℝ → Vec n} {Z : Track n d}

theorem Straight.travel (h : P.Straight e P.a b W Y) (hc : P.Chart ρ) (hb : b ∈ Icc P.a P.v)
    (he : e ∈ Ioc 0 ρ) (hi : W P.a = P.w₀) (hj : Y P.a = δ • P.θ)
    (hw : ∀ x ∈ Icc P.a b, W x ∈ Metric.closedBall P.w₀ ρ)
    (hk : ContinuousOn (fun x => P.k x (W x) (Y x) e) (Icc P.a b))
    (hp : ∀ x ∈ Icc P.a b, 0 < P.k x (W x) (Y x) e) :
    ∃ T, P.Travels δ e b ⟨W,Y,T⟩ := by
  obtain ⟨B⟩ := build_clock hb.1 (hk.div_const e) (fun _ hx => div_pos (hp _ hx) he.1)
  refine ⟨B.time,hi,hj,B.zero,h,B.mono.strictMonoOn _,fun x hx => ⟨hp x hx,B.slope _ hx⟩,
    Function.invFun B.time,fun _ _ => Function.leftInverse_invFun B.mono.injective _,?_⟩
  intro t ht
  let X := Function.invFun B.time
  let u := X t
  let z := P.Z u (W u) e
  obtain ⟨hu,hT⟩ := B.value ht
  change u ∈ Icc P.a b at hu
  have hd := B.inverse _ hu
  rw [hT] at hd
  have hg : 0 < P.g u z (Y u) e := inv_pos.mp (hp u hu)
  have he' := he.1.ne'
  have hv : HasDerivAt X (e * P.g u z (Y u) e) t := by
    simpa only [k,inv_div,div_inv_eq_mul] using hd
  have hw' := hc.lift (Icc_subset_Icc_right hb.2 hu) (Ioc_subset_Icc_self he)
    (hw _ hu) (h u hu).1
  have hz : HasDerivAt ((fun v => P.Z v (W v) e) ∘ X)
      (e • P.H u z (Y u) e) t := by
    have hn : HasDerivAt ((fun v => P.Z v (W v) e) ∘ X)
        ((e*P.g u z (Y u) e) • (P.k u (W u) (Y u) e • P.H u z (Y u) e)) t :=
      hw'.scomp (h := X) t hv
    rw [smul_smul,show e*P.g u z (Y u) e * P.k u (W u) (Y u) e = e from
      mul_inv_cancel_right₀ hg.ne' e] at hn
    exact hn
  have hy : HasDerivAt (Y ∘ X) ((e*P.g u z (Y u) e) •
      ((1/e) • P.F u (W u) (Y u) e)) t := (h u hu).2.scomp t hv
  rw [smul_smul,Passage.F,smul_smul,show e*P.g u z (Y u) e*(1/e)*P.k u (W u) (Y u) e = 1 by
    change e*P.g u z (Y u) e*(1/e)*(P.g u z (Y u) e)⁻¹ = 1
    field_simp] at hy
  rw [one_smul] at hy
  exact ⟨hu,hT,hv,hz,hy⟩

theorem Travels.time_eq (h : P.Travels δ e b Z) (hb : P.a ≤ b)
    (hc : ContinuousOn (fun x => P.k x (Z.w x) (Z.y x) e) (Icc P.a b)) :
    Z.T b = (∫ x in P.a..b, P.k x (Z.w x) (Z.y x) e)/e := by
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := Z.T) (f' := fun x => P.k x (Z.w x) (Z.y x) e / e)
    (fun x hx => (h.2.2.2.2.2.1 _ (by rwa [uIcc_of_le hb] at hx)).2)
    ((hc.div_const e).intervalIntegrable_of_Icc hb)
  rw [intervalIntegral.integral_div,h.2.2.1,sub_zero] at hd
  exact hd.symm

end Passage
end ReturnLaws
