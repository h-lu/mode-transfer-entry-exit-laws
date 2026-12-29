module

public import Statement
public import Proofs.LateHorizontal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniformity over all observation times by compactness -/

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

theorem uniform_interval {P : ℝ → ℝ → Prop}
    (h : ∀ ε τ : ℕ → ℝ, ∀ t ∈ Icc a b, NullSeq ε → (∀ i, τ i ∈ Icc a b) →
      Tendsto τ atTop (𝓝 t) → ∀ᶠ i in atTop, P (ε i) (τ i)) :
    Small fun e => ∀ t ∈ Icc a b, P e t := by
  by_contra hh
  have hf : ∃ᶠ e in 𝓝[>] (0:ℝ), ∃ t ∈ Icc a b, ¬P e t := by
    unfold Small at hh
    rw [not_eventually] at hh
    simpa only [not_forall,exists_prop] using hh
  obtain ⟨ε,he,hp⟩ := frequently_iff_seq_forall.mp hf
  choose τ ht hv using hp
  obtain ⟨t,hu,φ,hφ,hτ⟩ := isCompact_Icc.tendsto_subseq ht
  have hx := h (ε ∘ φ) (τ ∘ φ) t hu (he.comp hφ.tendsto_atTop) (fun _ => ht _) hτ
  obtain ⟨i,hi⟩ := hx.exists
  exact hv (φ i) hi

theorem limit_by_error {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 x))
    (he : NullSeq ε) (hg : ∀ᶠ i in atTop, |g i - f i| ≤ C*ε i) :
    Tendsto g atTop (𝓝 x) := by
  have hv := (tendsto_nhds_of_tendsto_nhdsWithin he).const_mul C
  rw [mul_zero] at hv
  have ht : Tendsto (fun i => g i - f i) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hg hv
  simpa using! ht.add hf

def AtHit (S : Shot s) (ε τ : ℕ → ℝ) (i : ℕ) := S.target (ε i) (τ i)

structure AllShots (G : Graph s) (S : Shot s) (r T H : ℝ) : Prop where
  channel : G.Channel S r T H
  shots : Small fun e => ∀ t ∈ Icc (0:ℝ) T, G.Traverse S r T H e (S.target e t) t
  terminal : ∃ C > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T,
    |S.m e (S.target e t) (S.D.X t) - G.level S (S.D.X t)| ≤ C*e

theorem AllShots.run (h : G.AllShots S r T H) (he : NullSeq ε)
    (ht : ∀ᶠ i in atTop, τ i ∈ Icc 0 T) (hu : t ∈ Icc 0 T) (hl : Tendsto τ atTop (𝓝 t)) :
    G.Run S r T H ε (AtHit S ε τ) τ t := by
  refine ⟨h.channel,he,hu,hl,?_,?_⟩
  · filter_upwards [he.eventually h.shots,ht] with i hh hx
    exact hh _ hx
  obtain ⟨C,_,hv⟩ := h.terminal
  have hn := h.channel.strip.level_cont t hu
  have hh := hn.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,ht⟩)
  apply limit_by_error (C := C) hh he
  filter_upwards [ht,he.eventually hv] with i hx hi
  exact hi _ hx

def averaged (G : Graph s) (S : Shot s) (V : Surface ℝ) (e t : ℝ) :=
  (∫ x in S.left..S.D.X t, G.integrandDiff S V e (S.target e t) x) / e

theorem Response.uniform (h : G.Response S V r T H K) (ha : G.AllShots S r T H)
    (htol : 0 < tol) :
    Small fun e => ∀ t ∈ Icc (0:ℝ) T,
      IntervalIntegrable (G.integrandDiff S V e (S.target e t)) volume S.left (S.D.X t) ∧
      |G.averaged S V e t - G.L S V t| ≤ tol := by
  obtain ⟨ρ,hρ,C,_,hv⟩ := h.expansion
  apply uniform_interval
  intro ε τ t ht he hi hh
  have hu : ∀ᶠ i in atTop, τ i ∈ Icc 0 T := Eventually.of_forall hi
  have hl := h.integral_limit (ha.run he hu ht hh)
  have hw := h.rates.L_continuous t ht
  have hx := hl.sub (hw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hh,hu⟩))
  rw [sub_self] at hx
  filter_upwards [he.eventually ha.shots,
    (tendsto_nhds_of_tendsto_nhdsWithin he).eventually (gt_mem_nhds hρ),
    hx.abs.eventually (gt_mem_nhds (by rwa [abs_zero] : |(0:ℝ)| < tol))]
      with i hs he' hi'
  exact ⟨(h.regular (hs _ (hi i)) hv he'.le).1,hi'.le⟩

end Graph
end ReturnLaws
