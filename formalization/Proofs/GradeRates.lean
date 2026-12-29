module

public import Statement
public import Proofs.GradeTails
public import Proofs.GradeDecay
public import Proofs.GradeSplit

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Identifying the current unperturbed physical rate on the full short interval -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

def Split (G : Graded n g q) (ξ : Vec q) (x : ℝ) :=
  Separated g (G.baseMat ξ x) ∧ InversePair (G.R ξ x) (G.R ξ x).inverse ∧
    blockPart g (G.baseMat ξ x) = G.baseMat ξ x

theorem Short.split (hs : G.Short k a b) :
    ∀ᶠ ξ in 𝓝 0, ∀ x ∈ Icc a b, G.Split ξ x := by
  obtain ⟨s,hs',ht⟩ := tube_args (fun x hx => hs.near hx 0)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,hu,hw⟩ := hs.1
  filter_upwards [ball_mem_nhds _ hs',ball_mem_nhds _ hu] with ξ hξ hξ' x hx
  exact ⟨(ht ξ hξ 0 ⟨le_rfl,hs'.le⟩ x hx).self_of_nhds.1,hw ξ hξ' x hx⟩

theorem Split.lam (h : G.Split ξ x) (hg : g ≤ n) :
    G.lam ξ x = absc (groupBlock g (G.baseMat ξ x)) := by
  rw [← h.1.absc_eq hg G.dim_pos h.2.2,baseMat,h.2.1.absc]
  rfl

theorem Split.frozen (h : G.Split S.ξ x) (hg : g ≤ n) (ha : 0 < S.α) (J : ℕ) :
    G.lam S.ξ x = G.lc + S.α * G.f J S 0 (S.t G.c x) := by
  rw [G.f_eq ha,Scale.x,Scale.t,mul_div_cancel₀ _ ha.ne',add_sub_cancel,
    mul_div_cancel₀ _ ha.ne',add_sub_cancel,star_zero]
  exact h.lam hg

def diff (G : Graded n g q) (k : ℕ) (S : Scale q) (t : ℝ) :=
  G.f (gradeOrder k) S S.e t - G.f (gradeOrder k) S 0 t

def augmented (G : Graded n g q) (k : ℕ) (R C : ℝ) (S : Scale q) (t : ℝ) :=
  G.diff k S t + bump g R C S.η t

theorem Split.diff (h : G.Split S.ξ x) (hg : g ≤ n) (ha : 0 < S.α) (k : ℕ) :
    G.rate (gradeOrder k) S x - G.lam S.ξ x = S.α * G.diff k S (S.t G.c x) := by
  rw [G.rate_eq ha,h.frozen hg ha (gradeOrder k),Graded.diff]
  ring

theorem Split.augmented (h : G.Split S.ξ x) (hg : g ≤ n) (ha : 0 < S.α) (k : ℕ) (R C : ℝ) :
    G.plusRate k R C S x - G.lam S.ξ x = S.α * G.augmented k R C S (S.t G.c x) := by
  rw [G.plus_eq k R C ha,Graded.augmented,mul_add,← h.diff hg ha k]
  ring


theorem Short.diff_cont (hs : G.Short k a b) (ζ L : ℝ) :
    ∀ᶠ S in G.scales k ζ L, ContinuousOn (G.diff k S) (Icc (S.t G.c a) (S.t G.c b)) := by
  let J := gradeOrder k
  obtain ⟨r,hr,hh⟩ := tube_args (P := fun p => ContDiffAt ℝ ∞ (G.reduced J) p)
    (fun x hx => hs.reduced_near hx J 0)
  filter_upwards [G.scale_ok k ζ L,(G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr),
    (G.scale_xi k ζ L).eventually (Metric.ball_mem_nhds _ hr)] with S hS he hξ t ht
  have hv (e) (he' : e ∈ Icc 0 r) : ContinuousAt (G.f J S e) t := by
    simp_rw [show G.f J S e = fun t => (absc (G.star J S.ξ e (S.x G.c t))-G.lc)/S.α
      from funext (G.f_eq hS.pos J e)]
    have hd := (hh _ hξ e he' _ (x_mem hS.pos ht)).self_of_nhds
    have hc : ContinuousAt (fun y => G.star J S.ξ e (S.x G.c y)) t :=
      hd.continuousAt.comp (f := fun y => (S.ξ,e,S.x G.c y)) (by unfold Scale.x; fun_prop)
    exact (((absc_continuous G.dim_pos).continuousAt.comp hc).sub continuousAt_const).div_const _
  exact ((hv S.e ⟨hS.eps.le,he.le⟩).sub (hv 0 ⟨le_rfl,hr.le⟩)).continuousWithinAt

theorem Short.density_cont (hs : G.Short k a b) (S : Scale q) :
    Continuous (G.density k S) := by
  have hv (X : Coeff g k) : Continuous (fun t => absc (G.model k (t,0,G.c,0,0,X))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := hs.model_smooth (Ioo_subset_Icc_self hs.center) t 0 X
    exact (absc_continuous G.dim_pos).continuousAt.comp
      (hd.continuousAt.comp (f := fun t => (t,0,G.c,0,0,X)) (by fun_prop))
  unfold density
  simp_rw [hs.p_zero,hs.p_one]
  exact (hv _).sub (hv _)

theorem t_mono (ha : 0 < S.α) (c : ℝ) : StrictMono (S.t c) :=
  fun _ _ h => div_lt_div_of_pos_right (sub_lt_sub_right h _) ha

theorem Ends.scaled (he : G.Ends a b h u v) (ha : 0 < S.α) :
    Icc (S.t G.c u) (S.t G.c v) ⊆ Icc (S.t G.c a) (S.t G.c b) :=
  Icc_subset_Icc ((t_mono ha G.c).monotone he.1.1) ((t_mono ha G.c).monotone he.2.2)

end Graded
end ReturnLaws
