module

public import Statement
public import Proofs.LateImplicit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## An exact product identity before taking the prefactor limit -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
variable {u v₀ w₀ q l h₀ x₀ M₀ P F Z X : ℝ} {T₀ : Timer s}
variable {g : ℝ → ℝ} {U : Plane → ℝ}
variable {V W₀ : Surface ℝ} {κ μ σ ν : ℝ}
open Shot
variable {tol c₁ c₂ : ℝ}
variable {ε Δ τ d₀ : ℕ → ℝ}

def normalSlope (S : Shot s) (e d x : ℝ) :=
  Shot.radial (S.y e d x) (normalized S e d x)

theorem normalSlope_eq (hj : 0 < S.j e d x) :
    S.j e d x * normalSlope S e d x = S.responseAt e d x := by
  rw [normalSlope,normalized,radial_smul,mul_inv_cancel_left₀ hj.ne',responseAt]

theorem exp_corrected (hs : S.Stage) (hr : S.Ray e C) (hd : 0 < S.target e t)
    (ht : t ∈ Icc (-S.T₁) S.T₁)
    (hj : 0 < S.j e (S.target e t) (S.D.X t)) (hl : 0 < G.level S (S.D.X t)) :
    let x := S.D.X t
    let d := S.target e t
    let p := S.D.p
    G.level S x^(p+1) * Real.exp (G.corrected S e t) * Real.exp (G.I S t/e) =
      S.j e d x * (S.δ*d*S.D.P.R S.D.n e t)^p := by
  obtain ⟨hM,hρ⟩ := (hr.2.2.2.2 t ht).2.2.2.2.2.2.2 _ hd
  have hx : S.D.P.S (S.D.X t) = S.D.α*t^S.D.n := (hs.coord.2.2.2.2 t ht).2.2
  dsimp only
  rw [corrected,logValue,Real.exp_sub,Real.exp_log (by positivity),add_div,mul_div_assoc (S.D.p:ℝ),
    Real.exp_add,Real.exp_nat_mul,hx,hρ,mul_pow]
  field_simp

def scaleDen (G : Graph s) (S : Shot s) (e t : ℝ) :=
  let x := S.D.X t
  normalSlope S e (S.target e t) x * (S.D.p*S.D.c) *
    G.level S x^(S.D.p+1) * Real.exp (G.corrected S e t)

def scaleNum (S : Shot s) (e t : ℝ) :=
  deriv S.D.X t * S.speedAt e (S.target e t) (S.D.X t) *
    S.mass e (S.target e t) t * S.D.P.R S.D.n e t^S.D.p

theorem exact_product (hs : S.Stage) (hr : S.Ray e C) (hsht : S.Shooting T e)
    (ht : t ∈ Icc 0 T) (hj : 0 < S.j e (S.target e t) (S.D.X t))
    (hl : 0 < G.level S (S.D.X t)) :
    G.scaledSlope S T e t * G.scaleDen S e t = scaleNum S e t := by
  have he := hsht.pos
  have hx := exp_corrected hs hr (hsht.target_pos ht)
    (Ioc_subset_Icc_self (hsht.hit ht).1) hj hl
  have hi := hsht.implicit_eq hs ht
  dsimp only at hi hx
  let d := S.target e t
  let x := S.D.X t
  let p := S.D.p
  calc
    _ = S.sensitivity T e t * S.w e * S.J (t/S.w e) * normalSlope S e d x * (p*S.D.c) *
        (G.level S x^(p+1) * Real.exp (G.corrected S e t) * Real.exp (G.I S t/e)) := by
          unfold scaledSlope scaleDen
          dsimp only [p,d,x]
          ring
    _ = e * S.sensitivity T e t * S.responseAt e d x *
        S.mass e d t * S.D.P.R S.D.n e t^p := by
          rw [hx,← normalSlope_eq hj]
          unfold mass Shot.G
          dsimp only [p,d,x]
          rw [mul_pow,mul_pow]
          field_simp
    _ = _ := by rw [hi]; rfl


theorem Static.mass_limit (h : G.Static S r T) (he : NullSeq ε)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc 0 T) :
    Tendsto (fun i => S.mass (ε i) (S.target (ε i) (τ i)) (τ i)) atTop (𝓝 1) := by
  obtain ⟨C,_,hh⟩ := h.shots allowed
  have hl := (h.stage.E₀_tendsto.comp he).const_mul C
  rw [mul_zero] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [he.eventually hh,ht] with i hi hx
  rw [Real.norm_eq_abs,h.stage.mass_tune hi.1.pos]
  exact (hi.2.2 _ hx).2.2

theorem Strip.R_limit (h : G.Strip S r T) (he : NullSeq ε)
    (ht : t ∈ Icc 0 T) (hu : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun i => S.D.P.R S.D.n (ε i) (τ i)) atTop (𝓝 (S.D.P.reference (S.D.X t))) :=
  by
    have hh : Tendsto (fun i => (ε i,τ i)) atTop (tube t) := he.prodMk hu
    have hb := h.stage.regular.R_close h.stage.admissible.controlled h.stage.coord (h.time ht) 0
    have hl := hb.limit.comp hh
    exact hl

theorem Tracked.product (h : G.Tracked S r T H) :
    Small fun e => ∀ t ∈ Icc 0 T,
      G.scaledSlope S T e t * G.scaleDen S e t = scaleNum S e t := by
  obtain ⟨_,_,_,_,hh⟩ := h.traces
  filter_upwards [hh,h.static.shooting] with e he hs t ht
  have hv := he t ht
  have hj := (hv.tracks _ (.inl (hs.hit ht)) _
    (right_mem_Icc.mpr (h.channel.span ht).le)).2.1
  exact exact_product h.stage hv.ray hs ht hj (h.strip.levels _ (h.strip.coord ht)).pos

end Graph
end ReturnLaws
