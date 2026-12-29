module

public import Statement
public import Proofs.GradeTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Uniform bounded propagation and a nonvanishing reference amplitude -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}
variable {f : ℝ → ℝ} {T : ℝ → Op g} {D₁ D₂ : Op g} {R₀ C₀ : ℝ}
variable {Y₀ Z : ℝ → Vec n} {P : Op g}
variable {CK : ℝ} {N : ℕ}
variable {P₀ P₁ : TailArgs g q k}
open Lyapunov

def freeCost (M : ℝ) := transBound M*M+M*(1+M)
def feedback (M : ℝ) := transError M+gain M*forceCost M
def steady (M : ℝ) := 2*freeCost M
def angleCost (M : ℝ) := slopeCost M * (2*transBound M)
def compressCost (M : ℝ) := M+1+forceCost M+angleCost M * steady M

theorem steady_pos (hp : 0 < M) : 0 < steady M := by
  have hh := transBound_pos M
  unfold steady freeCost
  positivity

theorem angleCost_pos (hp : 0 < M) : 0 < angleCost M := by
  exact mul_pos (slopeCost_pos hp) (mul_pos (by norm_num) (transBound_pos _))

theorem compressCost_pos (hp : 0 < M) : 0 < compressCost M := by
  have hf := zero_lt_one.trans_le (forceCost_large hp)
  have ha := angleCost_pos hp
  have hs := steady_pos hp
  unfold compressCost
  positivity

structure RegularTail (G : Graded n g q) (k : ℕ) (a b R₀ M : ℝ) (S : Scale q) : Prop
    extends G.Tail k a b R₀ M S where
  absorb : feedback M * S.η ≤ 1/2
  straight : transError M * steady M * S.η ≤ 1/(2*transBound M)
  damped : gain M * compressCost M * S.η ≤ 1/2

theorem Short.regular_tail (hs : G.Short k a b) (hr : ScaleRange k ζ L) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ R₀ : ℝ in atTop, ∀ᶠ S in G.scales k ζ L,
      G.RegularTail k a b R₀ M S := by
  filter_upwards [hs.tail hr] with M hm
  filter_upwards [hm] with R₀ hh
  have ht := Short.eta G hr
  have hp := transBound_pos M
  filter_upwards [hh,ht.eventually (ScaleLimit.mul_small (feedback M)
      (by norm_num : (0:ℝ) < 1/2)),
    ht.eventually (ScaleLimit.mul_small (transError M * steady M)
      (show 0 < 1/(2*transBound M) by positivity)),
    ht.eventually (ScaleLimit.mul_small (gain M * compressCost M)
      (by norm_num : (0:ℝ) < 1/2))] with S hT h₁ h₂ h₃
  exact ⟨hT,h₁.le,h₂.le,h₃.le⟩

namespace Tail
variable (hT : G.Tail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem modal_simple (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    |G.modal k S t (Z t)| ≤ transBound M*M*gauge g (Z u) + transError M*S.η*C := by
  have hu := left_mem_Icc.mpr hw.span.le
  have hh := hT.transport hw hZ hB ht
  have h := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at h
  have hh' := mul_le_mul (hT.growth_range hw hu ht).2 (hT.modal_bound (hw.loc _ hu) (Z u))
    (abs_nonneg _) (transBound_pos _).le
  linarith only [h,hh']

theorem rough (hZ : G.Travels k S σ u v Z) (hB : ∀ x ∈ Icc u v, gauge g (Z x) ≤ C)
    (ht : t ∈ Icc u v) :
    gauge g (Z t) ≤ freeCost M*gauge g (Z u)+feedback M*S.η*C := by
  have hc := (gauge_nonneg _ _).trans (hB t ht)
  have hp := hT.pos
  have he := hT.phys.tiny.eta_pos
  have hg := gain_pos hp
  have hz := gauge_nonneg g (Z u)
  have hf := forceCost_large hp
  have hf' := zero_lt_one.trans_le hf
  have ha := hT.fade_small ht
  have hw' := hT.radius (hw.loc _ ht)
  apply max_le
  · have h₁ := hT.modal_simple hw hZ hB ht
    have h₂ := hT.transverse_simple hw hZ hB ht
    have h₄ := norm_add_le (G.transverse k S t (Z t)) (G.modal k S t (Z t) • G.pCol k S t)
    rw [transverse_eq,sub_add_cancel,norm_smul,Real.norm_eq_abs,pCol,hT.column (hw.loc _ ht),
      mul_one,← pCol,← transverse_eq] at h₄
    have h₅ := div_le_self (mul_nonneg hf'.le hc) hw'
    unfold freeCost feedback
    linarith only [h₁,h₂,h₄,mul_le_of_le_one_right
      (show 0 ≤ M*(1+M)*gauge g (Z u) by positivity) ha,
      mul_le_mul_of_nonneg_left h₅ (show 0 ≤ gain M*S.η by positivity)]
  have h₁ := hT.bottom_simple hw hZ hB ht
  have ht' := transBound_pos M
  have he' := transError_pos hp
  unfold freeCost feedback
  linarith only [h₁,mul_le_of_le_one_right (show 0 ≤ M*gauge g (Z u) by positivity) ha,
    show 0 ≤ (transBound M*M+M^2)*gauge g (Z u) by positivity,
    show 0 ≤ transError M*S.η*C by positivity,
    mul_le_mul_of_nonneg_right hf (show 0 ≤ gain M*S.η*C by positivity)]

end Tail

def reference (G : Graded n g q) (k : ℕ) (S : Scale q) (u t : ℝ) :=
  G.outside k S t u (G.pureCol k S u)

namespace RegularTail
variable (hT : G.RegularTail k a b R₀ M S)
variable (hw : G.Wing a b R₀ S σ u v)
include hT hw

theorem propagation (hZ : G.Travels k S σ u v Z) (t) (ht : t ∈ Icc u v) :
    gauge g (Z t) ≤ steady M * gauge g (Z u) := by
  obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hw.span.le)
    hZ.gauge_cont
  have hh := hT.rough hw hZ (fun _ hy => hmax hy) hx
  have h := mul_le_mul_of_nonneg_right hT.absorb (gauge_nonneg g (Z x))
  refine le_trans (show gauge g (Z t) ≤ gauge g (Z x) from hmax ht) ?_
  unfold steady
  linarith only [h,hh]

theorem amplitude (hZ : G.Travels k S σ u v Z) (ht : t ∈ Icc u v) :
    |G.modal k S t (Z t) - Real.exp (∫ x in u..t, G.drift k S x)*G.modal k S u (Z u)| ≤
      transError M * steady M * S.η * gauge g (Z u) := by
  refine (hT.transport hw hZ (hT.propagation hw hZ) ht).trans_eq ?_
  ring

theorem ref_travels : G.Travels k S σ u v (G.reference k S u) :=
  hT.travel hw (hw.loc _ (left_mem_Icc.mpr hw.span.le)).2 _

theorem ref_initial : G.reference k S u u = G.pureCol k S u := by
  rw [reference,hT.outside_initial (hw.loc _ (left_mem_Icc.mpr hw.span.le)),one_apply_eq_self]

theorem ref_gauge (ht : t ∈ Icc u v) : gauge g (G.reference k S u t) ≤ steady M := by
  have h := hT.propagation hw (hT.ref_travels hw) t ht
  rwa [hT.ref_initial hw,hT.pure_gauge (hw.loc _ (left_mem_Icc.mpr hw.span.le)),mul_one] at h

theorem ref_lower (ht : t ∈ Icc u v) :
    1/(2*transBound M) ≤ G.modal k S t (G.reference k S u t) := by
  have hu := left_mem_Icc.mpr hw.span.le
  have he := hT.amplitude hw (hT.ref_travels hw) ht
  rw [hT.ref_initial hw,hT.modal_col (hw.loc _ hu),mul_one,hT.pure_gauge (hw.loc _ hu),
    mul_one] at he
  have hh := (abs_le.mp (he.trans hT.straight)).1
  have hp := (hT.growth_range hw hu ht).1
  rw [show 1/transBound M = 2*(1/(2*transBound M)) by ring] at hp
  linarith only [hh,hp]

theorem ref_pos (ht : t ∈ Icc u v) : 0 < G.modal k S t (G.reference k S u t) :=
  lt_of_lt_of_le (by have := transBound_pos M; positivity) (hT.ref_lower hw ht)

end RegularTail
end Graded
end ReturnLaws
