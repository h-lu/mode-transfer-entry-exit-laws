module

public import Statement
public import Proofs.UniformTaylor
public import Proofs.GradeFullJet

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Compact estimates for the full moving basis and the untruncated equation -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Reduction
variable {n g q k i j l m J : ℕ} {G : Graded n g q} {S : Scale q} {ξ : Vec q}
    {a b x y u v s t h ζ L R C K γ η α e r δ σ z d ρ tol : ℝ}
open Metric Spectral
variable {w D M : ℝ} {d₀ d₁ d₂ : Data g q k} {X Y : Coeff g k}

theorem Short.full_error (hs : G.Short k a b) (J : ℕ) (ζ L : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc a b,
      ‖G.remainder J (S.ξ,S.e,x)‖ ≤ C*S.e^(J+1) := by
  let H := fun z : Vec q × ℝ => fun e => G.transformed J (z.1,e,z.2)
  let K := ({0} : Set (Vec q)) ×ˢ Icc a b
  have hk : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hd (z) (hz : z ∈ K) :
      ∀ᶠ p in 𝓝 (z,(0:ℝ)), ContDiffAt ℝ ∞ (Function.uncurry H) p := by
    rcases z with ⟨ξ,x⟩
    obtain ⟨(rfl : ξ = 0),hx⟩ := hz
    let f := fun p : (Vec q × ℝ) × ℝ => (p.1.1,p.2,p.1.2)
    have hc : ContDiff ℝ ∞ f := by unfold f; fun_prop
    filter_upwards [hc.continuous.continuousAt.eventually (hs.near hx J)] with p hp
    exact (hp.2 J le_rfl).full_smooth.comp p hc.contDiffAt
  filter_upwards [uniform_taylor hk hd J] with C hh
  obtain ⟨r,hr,hh'⟩ := ((show Small fun r => 0 < r from self_mem_nhdsWithin).and hh).exists
  filter_upwards [G.scale_ok k ζ L,(G.scale_xi k ζ L).eventually (ball_mem_nhds _ hr),
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr)] with S hS hξ he x hx
  have hp : (S.ξ,x) ∈ ball ((0:Vec q),x) r := by
    rw [mem_ball,Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hξ,hr⟩
  exact hh' (0,x) ⟨rfl,hx⟩ _ hp S.e ⟨hS.eps,he⟩

theorem Short.all_regular (hs : G.Short k a b) (J : ℕ) (ζ L : ℝ) :
    ∀ᶠ S in G.scales k ζ L, ∀ x ∈ Icc a b, ∀ t ∈ Icc 0 S.e,
      G.Regular J (S.ξ,t,x) := by
  obtain ⟨r,hr,hh⟩ := tube_args (fun x hx => hs.near hx J)
  filter_upwards [(G.scale_xi k ζ L).eventually (ball_mem_nhds _ hr),
    (G.scale_e₀ k ζ L).eventually (gt_mem_nhds hr)] with S hξ he x hx t ht
  exact ((hh _ hξ t ⟨ht.1,ht.2.trans he.le⟩ x hx).self_of_nhds.2 J le_rfl)

def baseSet (q : ℕ) (a b : ℝ) : Set (Args q) := {0} ×ˢ {0} ×ˢ Icc a b

theorem base_compact (q : ℕ) (a b : ℝ) : IsCompact (baseSet q a b) :=
  isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Args q → E}

structure Bounds (f : Args q → E) (a b R C : ℝ) (S : Scale q) : Prop where
  norm : ∀ x ∈ Icc a b, ‖f (S.ξ,S.e,x)‖ ≤ C
  change : ∀ x ∈ Icc a b, ‖f (S.ξ,S.e,x)-f (S.ξ,0,x)‖ ≤ C*S.e
  move : ∀ x ∈ Icc a b, ∀ y, |y-x| ≤ R*S.α →
    ‖f (S.ξ,S.e,x)-f (0,0,y)‖ ≤ C * max ‖S.ξ‖ (max S.e |y-x|)

theorem Short.bounds (hs : G.Short k a b) (hr : ScaleRange k ζ L)
    (hR : 0 < R) (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ ∞ f (0,0,x)) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ S in G.scales k ζ L, Bounds f a b R C S := by
  have h (p) (hp : p ∈ baseSet q a b) : ContDiffAt ℝ ∞ f p := by
    rcases p with ⟨ξ,e,x⟩
    obtain ⟨rfl,rfl,hx⟩ := hp
    exact hf x hx
  have ht := (G.scale_xi k ζ L).norm.add (G.scale_e₀ k ζ L)
  have hu := ht.add ((tendsto_nhds_of_tendsto_nhdsWithin (hs.alpha hr)).const_mul R)
  rw [norm_zero,mul_zero,zero_add,zero_add] at hu
  have hk := base_compact q a b
  filter_upwards [compact_sup hk (f := f) (fun x hx => (h _ hx).continuousAt),
    compact_lipschitz hk (f := f) (fun _ hx => (h _ hx).of_le (by simp))] with C hc hl
  obtain ⟨δ,hδ,hc',hl'⟩ := ((show Small fun δ => 0 < δ from self_mem_nhdsWithin).and
    (hc.and hl)).exists
  filter_upwards [G.scale_ok k ζ L,hu.eventually (gt_mem_nhds hδ)]
    with S hS hsmall
  have he := hS.eps
  have ha := mul_pos hR hS.pos
  have hv : ‖S.ξ‖+S.e+R*S.α < δ := hsmall
  have hm (x : ℝ) : (S.ξ,S.e,x) ∈ ball ((0:Vec q),(0:ℝ),x) δ := by
    simp only [mem_ball,Prod.dist_eq,dist_self,dist_zero_right,Real.norm_eq_abs,abs_of_pos he,
      max_lt_iff]
    exact ⟨by linarith,by linarith [norm_nonneg S.ξ],hδ⟩
  refine ⟨fun x hx => hc' (0,0,x) ⟨rfl,rfl,hx⟩ _ (hm x),?_,?_⟩
  · intro x hx
    have hn : (S.ξ,(0:ℝ),x) ∈ ball ((0:Vec q),(0:ℝ),x) δ := by
      simp only [mem_ball,Prod.dist_eq,dist_self,dist_zero_right,max_lt_iff]
      exact ⟨by linarith,hδ⟩
    simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
      Real.norm_eq_abs,abs_of_pos he,max_eq_left he.le,max_eq_right he.le] using
      hl' (0,0,x) ⟨rfl,rfl,hx⟩ _ (hm x) _ hn
  intro x hx y hy
  have hn : ((0:Vec q),(0:ℝ),y) ∈ ball ((0:Vec q),(0:ℝ),x) δ := by
    simp only [mem_ball,Prod.dist_eq,dist_self,Real.dist_eq,max_lt_iff]
    exact ⟨hδ,hδ,by linarith [norm_nonneg S.ξ]⟩
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,
    abs_of_pos he,abs_sub_comm x y] using hl' (0,0,x) ⟨rfl,rfl,hx⟩ _ (hm x) _ hn

end
end Graded
end ReturnLaws
