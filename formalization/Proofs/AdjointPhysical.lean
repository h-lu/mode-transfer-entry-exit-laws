module

public import Statement
public import Proofs.EntryData
public import Proofs.AdjointFormal

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## A smooth representative for the exact one-sided physically displaced linearization -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}


def early (P : Passage n d m) (r : ℝ) := Icc P.a (P.a+r)

structure Germ (P : Passage n d m) (X : ℝ → ℝ) (δ r : ℝ) (B : ℝ → ℝ → Op n) : Prop where
  chart : Adjoint.Chart B P.r P.l (P.early r)
  radius : 0 < r
  stop : MapsTo X (Ici 0) (Icc 0 r)
  regular : P.early r ⊆ P.regularSet
  base : ∀ x ∈ P.early r, B x 0 = P.A₀ x
  speed_eq : ∀ x ∈ P.early r, Adjoint.speed B P.r P.l x = P.lam x
  agrees : ∀ x ∈ P.early r, B x =ᶠ[𝓝[≥] 0] fun e => P.A X δ e x

namespace Germ
variable (h : P.Germ X δ r B)
include h

theorem is_dual (hf : Adjoint.Formal B P.r P.l T (P.early r)) : P.Dual X δ T := by
  refine ⟨r,h.radius,h.stop,h.regular,fun j => ⟨hf.rows j,hf.rates j,fun x hx => ?_⟩⟩
  refine ⟨(hf.init x hx).1,(hf.init x hx).2.trans (h.speed_eq x hx),
    fun hj => hf.gauge _ hj _ hx,?_⟩
  exact (Adjoint.term_congr (B := B) (C := fun x e => P.A X δ e x) T j j (h.agrees x hx)).symm.trans (hf.zero _ _ hx)

theorem valid : P.Dual X δ (P.dual X δ) :=
  Classical.epsilon_spec ⟨_,h.is_dual h.chart.construct⟩

theorem restrict (hs : 0 < s) (hsr : s ≤ r) (hx : MapsTo X (Ici 0) (Icc 0 s)) :
    P.Germ X δ s B := by
  have he : P.early s ⊆ P.early r := Icc_subset_Icc_right (add_le_add_right hsr _)
  exact ⟨⟨h.chart.col.mono he,h.chart.row.mono he,h.chart.regular,
    fun _ hu => h.chart.spec _ (he hu)⟩,hs,hx,he.trans h.regular,fun _ hu => h.base _ (he hu),
    fun _ hu => h.speed_eq _ (he hu),fun _ hu => h.agrees _ (he hu)⟩

theorem common (hd : P.Dual X δ T) :
    ∃ s ≤ r, P.Germ X δ s B ∧ Adjoint.Formal B P.r P.l T (P.early s) := by
  obtain ⟨u,hu,hstop,_,ht⟩ := hd
  have hm : MapsTo X (Ici 0) (Icc 0 (min r u)) :=
    fun _ hy => ⟨(h.stop hy).1,le_min (h.stop hy).2 (hstop hy).2⟩
  have hg := h.restrict (lt_min h.radius hu) (min_le_left _ _) hm
  have he : P.early (min r u) ⊆ P.early u := Icc_subset_Icc_right
    (add_le_add_right (min_le_right _ _) _)
  refine ⟨min r u,min_le_left _ _,hg,⟨hg.chart,fun j => (ht j).1.mono he,
    fun j => (ht j).2.1.mono he,fun x hx => ⟨( (ht 0).2.2 x (he hx)).1,
      ((ht 0).2.2 x (he hx)).2.1.trans (hg.speed_eq x hx).symm⟩,
    fun j hj x hx => ((ht j).2.2 x (he hx)).2.2.1 hj,?_⟩⟩
  intro j x hx
  exact (Adjoint.term_congr (B := B) (C := fun x e => P.A X δ e x) T j j (hg.agrees x hx)).trans ((ht j).2.2 x (he hx)).2.2.2

end Germ

namespace Plant.Gauge
variable {R : Plant K D γ ρ} {H : R.Gauge}

theorem early_regular (H : R.Gauge) (hi : i ∈ K) :
    (D i).early H.r ⊆ (D i).regularSet := by
  intro x hx
  exact ⟨⟨hx.1,hx.2.trans ((H.early i hi).1.le.trans (R.base.entry i hi).uv)⟩,
    fun j h => ((hx.2.trans_lt ((H.early i hi).2 j)).not_ge h.1.le)⟩

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def model (i : Vec q) (δ x e : ℝ) :=
  R.linear (address D i x (F.terminal i δ e) 0 e)

theorem model_cd (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (x : ℝ) (he : e ∈ H.zone.params) :
    ContDiffAt ℝ ∞ (Function.uncurry (F.model i δ)) (x,e) := by
  have hd : ContDiffAt ℝ ∞ (F.terminal i δ) e := (F.terminal_cd hi hδ (Stop.reflect_jet H.radius hx)).contDiffAt
    (H.zone.opened.mem_nhds he)
  exact R.linear_cd.contDiffAt.comp (x,e) (f := fun z => address D i z.1
    (F.terminal i δ z.2) 0 z.2) (contDiffAt_const.prodMk (contDiffAt_fst.prodMk
      ((hd.comp (x,e) (f := Prod.snd) (g := F.terminal i δ) contDiffAt_snd).prodMk (contDiffAt_const.prodMk contDiffAt_snd))))

theorem terminal_near (hi : i ∈ K) (hδ : H.Tiny δ) (he : |e| ≤ H.r) :
    F.terminal i δ e ∈ closedBall (D i).w₀ ρ := by
  have hh := F.w_tail hi hδ he (le_refl 0)
  rw [F.start_w,mul_zero,Real.exp_zero,mul_one,mul_div_assoc] at hh
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev]
  have := H.Lpos
  have := H.Mpos
  have := H.damping
  have := hδ.1
  exact hh.trans ((mul_le_of_le_one_left (by positivity) (he.trans H.small)).trans
    (hδ.2.2.2.le.trans H.sub))

theorem model_eq (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : x ∈ Icc (D i).a (D i).v) (he : e ∈ Icc 0 H.r) :
    F.model i δ x e = (D i).A X δ e x := by
  have he' : |e| ≤ H.r := by rw [abs_of_nonneg he.1]; exact he.2
  rw [A,F.selected_star hi hδ hx he]
  exact (R.linear_eq hi hz (F.terminal_near hi hδ he') (abs_le.mp (he'.trans H.sub))).symm

theorem model_base (hi : i ∈ K) (hδ : H.Tiny δ) (hz : x ∈ Icc (D i).a (D i).v) :
    F.model i δ x 0 = (D i).A₀ x := by
  rw [model,F.zero_terminal hi hδ,R.base_eq hi hz]
  rfl

theorem germ (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    (D i).Germ X δ H.r (F.model i δ) := by
  have hs := H.early_regular hi
  have hb (x) (hz : x ∈ (D i).early H.r) := F.model_base hi hδ (hs hz).1
  have hp := R.base.entry i hi
  have hw (x) (hz : x ∈ (D i).early H.r) :
      Adjoint.speed (F.model i δ) (D i).r (D i).l x = (D i).lam x := by
    obtain ⟨_,hv⟩ := hp.spectral (hs hz)
    rw [Adjoint.speed,hb x hz,hv.1.1,map_smul,hv.1.2.2,smul_eq_mul,mul_one]
  refine ⟨⟨hp.vec.mono hs,hp.row.mono hs,fun x => F.model_cd hi hδ hx x
      ⟨neg_lt_zero.mpr H.radius,H.radius⟩,?_⟩,H.radius,hx.2.1,hs,hb,hw,?_⟩
  · intro x hz
    rw [hw x hz,hb x hz]
    obtain ⟨hl,hv⟩ := hp.spectral (hs hz)
    exact ⟨hl.weaken R.base.pos.le,hv⟩
  intro x hz
  filter_upwards [Icc_mem_nhdsGE H.radius] with e he
  exact F.model_eq hi hδ hx (hs hz).1 he

end Walk

theorem dual_exists (H : R.Gauge) (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    (D i).Dual X δ ((D i).dual X δ) := by
  obtain ⟨F⟩ := H.walk hx
  exact (F.germ hi hδ hx).valid

end Plant.Gauge
end Passage
end ReturnLaws
