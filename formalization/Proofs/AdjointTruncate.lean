module

public import Statement
public import Proofs.AdjointSpeed

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Truncated rows and scalar rates on compact intervals -/

set_option synthInstance.maxHeartbeats 180000
namespace Adjoint
variable {n : ℕ} {A : Op n} {l b x e s t a γ : ℝ} {v : Vec n} {w u z : Row n}
    {i j k m : ℕ} {D T : DualSeries n} {B : ℝ → ℝ → Op n} {I : Set ℝ}
variable {V : ℝ → Vec n} {W : ℝ → Row n} {C r : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ → ℝ → E}

theorem poly_split (p : ℕ → ℝ → E) (k : ℕ) (x e : ℝ) :
    poly p (k+1) x e = p 0 x + e • poly (fun i => p (i+1)) k x e := by
  unfold poly trunc
  rw [Finset.sum_range_succ',pow_zero,one_smul,add_comm,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ',mul_smul]

theorem poly_diff (hp : ∀ i, SmoothNear (p i) I) (hx : x ∈ I) (k : ℕ) (e : ℝ) :
    HasDerivAt (fun t => poly p k t e) (change p k x e) x :=
  (((poly_cd (k := k) (fun i _ => (hp i).at_point hx) e).comp x (f := fun t => (t,e))
    (by fun_prop)).differentiableAt (by simp)).hasDerivAt

theorem poly_cont (hp : ∀ i, SmoothNear (p i) I) (k : ℕ) (e : ℝ) :
    ContinuousOn (fun t => poly p k t e) I :=
  fun _ hx => (poly_diff hp hx k e).continuousAt.continuousWithinAt

theorem poly_bound (hI : IsCompact I) (hp : ∀ i, SmoothNear (p i) I) (k : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ I, ∀ e ∈ Icc (0:ℝ) 1, ‖poly p k x e‖ ≤ C := by
  have ht : ContinuousOn (Function.uncurry (poly p k)) (I ×ˢ Icc 0 1) :=
    fun z hz => (poly_cd (k := k) (fun i _ => (hp i).at_point hz.1) z.2).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hI.prod isCompact_Icc).exists_bound_of_continuousOn ht
  filter_upwards [eventually_ge_atTop M] with C hc x hx e he
  exact (hM (x,e) ⟨hx,he⟩).trans hc

theorem poly_close (hI : IsCompact I) (hp : ∀ i, SmoothNear (p i) I) (k : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ I, ∀ e ∈ Icc (0:ℝ) 1, ‖poly p (k+1) x e - p 0 x‖ ≤ C * e := by
  filter_upwards [poly_bound hI (p := fun i => p (i+1)) (fun i => hp _) k]
    with C hc x hx e he
  rw [poly_split,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.1,mul_comm]
  exact mul_le_mul_of_nonneg_right (hc x hx e he) he.1

def extra (D : DualSeries n) (j : ℕ) (e x : ℝ) :=
  poly (fun i => D.α (i+1)) (j+1) x e

theorem rate_split (D : DualSeries n) (j : ℕ) (x e : ℝ) :
    poly D.α (j+2) x e = D.α 0 x + e * extra D j e x := by
  rw [poly_split,smul_eq_mul]
  rfl

end Adjoint

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}
open Adjoint
variable {T : DualSeries n} {j k : ℕ} {B : ℝ → ℝ → Op n}

structure RowBounds (P : Passage n d m) (X : ℝ → ℝ) (δ l : ℝ) (T : DualSeries n)
    (j : ℕ) (e C : ℝ) : Prop where
  size : 0 < C
  small : e ∈ Ioc 0 1
  rows : ∀ i, SmoothNear (T.row i) (P.early l)
  rates : ∀ i, SmoothNear (T.α i) (P.early l)
  zero : ∀ x ∈ P.early l, T.α 0 x = P.lam x
  row : ∀ x ∈ P.early l, ‖poly T.row (j+2) x e - P.l x‖ ≤ C*e
  scalar : ∀ x ∈ P.early l, |extra T j e x| ≤ C
  close : ∀ x ∈ P.early l, |extra T j e x - P.transport δ x| ≤ C*e
  error : ∀ x ∈ P.early l, ‖residual (fun x e => P.A X δ e x) T (j+2) x e‖ ≤ C*e^(j+3)

theorem row_bounds (hl : 0 < l) (hf : Formal B P.r P.l T (P.early l))
    (hb : ∀ x ∈ P.early l, ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ (Function.uncurry B) z)
    (h₀ : ∀ x ∈ P.early l, speed B P.r P.l x = P.lam x)
    (hd : ∀ x ∈ P.early l, HasDerivAt (B x) (P.A₁ δ x) 0)
    (hs : Small fun e => ∀ x ∈ P.early l, B x e = P.A X δ e x) (j : ℕ) :
    ∃ C > 0, Small fun e => P.RowBounds X δ l T j e C := by
  have hi : IsCompact (P.early l) := isCompact_Icc
  obtain ⟨L,hL,herr⟩ := hf.error hi hb (j+2)
  let p := fun i : ℕ => T.α (i+1)
  have hp (i : ℕ) : SmoothNear (p i) (P.early l) := hf.rates _
  obtain ⟨C,hr,hb',hc,hw⟩ := ((poly_close hi hf.rows (j+1)).and
    ((poly_bound hi hp (j+1)).and ((poly_close hi hp j).and (eventually_ge_atTop L)))).exists
  refine ⟨C,hL.trans_le hw,?_⟩
  filter_upwards [hs,herr,Ioo_mem_nhdsGT one_pos] with e he he' hu
  have ht := Ioo_subset_Icc_self hu
  refine ⟨hL.trans_le hw,⟨hu.1,hu.2.le⟩,hf.rows,hf.rates,
    fun x hx => (hf.init _ hx).2.trans (h₀ _ hx),?_,?_,?_,?_⟩
  · intro x hx
    rw [← (hf.init _ hx).1]
    exact hr x hx e ht
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact hb' x hx e ht
  · intro x hx
    have ht' : p 0 x = P.transport δ x :=
      hf.first_rate hx (uniqueDiffOn_Icc (lt_add_of_pos_right _ hl)) (hd x hx)
    rw [← ht',← Real.norm_eq_abs]
    exact hc x hx e ht
  intro x hx
  have hh := he' _ hx
  simp only [Adjoint.residual,he x hx] at hh ⊢
  have := hu.1
  exact hh.trans (mul_le_mul_of_nonneg_right hw (by positivity))


namespace Plant.Gauge.Walk
variable {R : Plant K D γ ρ} {H : R.Gauge} (F : H.Walk (Stop.reflect X H.r))

include F in
theorem tested (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hs : (D i).Short X l) (hd : (D i).Dual X δ T) (j : ℕ) :
    ∃ C > 0, Small fun e => (D i).RowBounds X δ l T j e C := by
  obtain ⟨s,_,hg,hf⟩ := (F.germ hi hδ hx).common hd
  have hw : l ≤ s :=
    (hs.identity (right_mem_Icc.mpr hs.pos.le)).symm.le.trans
      (hg.stop (show l ∈ Ici (0:ℝ) from hs.pos.le)).2
  have hu : (D i).early l ⊆ (D i).early s := Icc_subset_Icc_right (add_le_add_right hw _)
  apply row_bounds hs.pos (hf.restrict hu) _ (fun _ ht => hg.speed_eq _ (hu ht)) _ _ j
  · intro x _
    have hm : H.zone.params ∈ 𝓝 (0:ℝ) :=
      H.zone.opened.mem_nhds ⟨neg_lt_zero.mpr H.radius,H.radius⟩
    filter_upwards [continuousAt_snd.preimage_mem_nhds hm] with z hz
    exact F.model_cd hi hδ hx _ hz
  · intro x ht
    exact ReturnLaws.Flow.fst_deriv (ReturnLaws.Flow.snd_deriv
      (F.curve_deriv hi hδ hx (hg.regular (hu ht)).1))
  filter_upwards [Ioo_mem_nhdsGT H.radius] with e he x ht
  exact F.model_eq hi hδ hx (hg.regular (hu ht)).1 (Ioo_subset_Icc_self he)
end Plant.Gauge.Walk

end Passage
end ReturnLaws
