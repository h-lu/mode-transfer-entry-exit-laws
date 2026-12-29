module

public import Statement
public import Proofs.GradeErrors
public import Proofs.FrozenBound
public import Proofs.GradeCore

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Compact central bounds for the unreplaced scaled group generator -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

structure Central (G : Graded n g q) (k : ℕ) (R M : ℝ) (S : Scale q) : Prop where
  bound : ∀ t ∈ Icc (-R) R, ‖G.F (gradeOrder k) S S.e t‖ ≤ M
  lipschitz : ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R,
    ‖G.F (gradeOrder k) S S.e s-G.F (gradeOrder k) S S.e t‖ ≤ M*|s-t|
  rate : ∀ t ∈ Icc (-R) R, |G.f (gradeOrder k) S S.e t| ≤ M

def curve (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) : Data g q k :=
  (t,S.α,S.x G.c t,S.ξ,S.e,G.coeffs k S S.e)

theorem curve_dist (G : Graded n g q) (k : ℕ) (ha : 0 < S.α) (ha' : S.α ≤ 1)
    (s t : ℝ) : ‖G.curve k S s-G.curve k S t‖ ≤ |s-t| := by
  have hh : |S.x G.c s - S.x G.c t| ≤ |s-t| := by
    rw [Scale.x,Scale.x,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos ha]
    exact mul_le_of_le_one_left (abs_nonneg _) ha'
  simp only [curve,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
    Real.norm_eq_abs,max_le_iff]
  grind [abs_nonneg]

theorem Short.central_bounds (hs : G.Short k a b) (hr : ScaleRange k ζ L) (R : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, G.Central k R M S := by
  have hk := G.compact_centerSet k R (L^k)
  obtain ⟨C,hC,hb,hl,hf⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((compact_sup hk (f := G.model k) (fun _ hx => (hs.center_smooth hx).continuousAt)).and
    ((compact_lipschitz hk (f := G.model k) (fun _ hx => (hs.center_smooth hx).of_le
      (by simp))).and (compact_sup hk (f := fun d => absc (G.model k d))
      (fun _ hx => (absc_continuous G.dim_pos).continuousAt.comp
        (hs.center_smooth hx).continuousAt))))).exists
  obtain ⟨δ,hδ,hb',hl',hf'⟩ := ((show Small fun d => 0 < d from self_mem_nhdsWithin).and
    (hb.and (hl.and hf))).exists
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop ((C+C)/δ)] with M hm hm'
  filter_upwards [hs.inBox ζ L hδ,hs.center_small hr R hδ] with S hS hh
  let X := G.coeffs k S S.e
  have hX : ‖X‖ ≤ L^k := hs.coeff_bound hr hS.ok (by simp)
  have eq (t : ℝ) (ht : t ∈ Icc (-R) R) :
      G.F (gradeOrder k) S S.e t = G.model k (G.curve k S t) :=
    hs.F_model hS.ok.pos (hh.2.2 t ht).1 (hS.regular _ (by simp) _ (hh.2.2 t ht).1)
  have near (s t : ℝ) (ht : t ∈ Icc (-R) R) (hd : |t-s| < δ) :
      G.curve k S t ∈ ball (s,0,G.c,0,0,X) δ := by
    have h := center_ball (X := X) hδ hS.ok.pos hh.1 hS.param
      (hS.slice (e := S.e) (by simp)) (hh.2.2 t ht).2 (by simpa using hδ : ‖X-X‖ < δ)
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at h ⊢
    exact ⟨by rwa [Real.dist_eq],h.2⟩
  have hn (t : ℝ) (ht : t ∈ Icc (-R) R) := near t t ht (by simpa using hδ)
  have bd (t : ℝ) (ht : t ∈ Icc (-R) R) := hb' _ (G.centerSet_mem ht hX) _ (hn t ht)
  refine ⟨fun t ht => by rw [eq t ht]; exact (bd t ht).trans hm,?_,?_⟩
  · intro s hs t ht
    rw [eq s hs,eq t ht]
    by_cases h : |s-t| < δ
    · refine (hl' _ (G.centerSet_mem ht hX) _ (near t s hs h) _ (hn t ht)).trans ?_
      exact mul_le_mul hm (curve_dist G k hS.ok.pos hh.2.1 s t) (norm_nonneg _) (hC.le.trans hm)
    exact (norm_sub_le _ _).trans ((add_le_add (bd s hs) (bd t ht)).trans
      (((div_le_iff₀ hδ).mp hm').trans (mul_le_mul_of_nonneg_left (le_of_not_gt h)
        (hC.le.trans hm))))
  intro t ht
  rw [f,eq t ht,← Real.norm_eq_abs]
  exact (hf' _ (G.centerSet_mem ht hX) _ (hn t ht)).trans hm

end Graded
end ReturnLaws

