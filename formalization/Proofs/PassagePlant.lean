module

public import Statement
public import Proofs.PassagePullback

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A bounded smooth system agreeing with the exact pullback on a common tube -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}
open Metric

theorem supported_extend {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {A U : Set E} {f : E → H} (ha : IsCompact A) (ho : IsOpen U)
    (hs : A ⊆ U) (hd : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → H, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∃ V, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ EqOn g f V := by
  obtain ⟨h,hc,_,W,hw,ha',he⟩ := Flow.extend ha ⟨U,ho,hs,hd⟩
  obtain ⟨V,hv,hV,h₀,hs'⟩ :=
    exists_open_between_and_isCompact_closure ha (hw.inter ho) (subset_inter ha' hs)
  obtain ⟨B,hB,hb,h₁,_⟩ := exists_open_between_and_isCompact_closure ha hv hV
  obtain ⟨χ,hχ,_,hχs,hχ₀⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hv isClosed_closure h₁
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hs' (hχs.subset.trans subset_closure)
  have hu := subset_closure.trans (h₁.trans (subset_closure.trans h₀))
  refine ⟨χ • h,hχ.smul hc,hχc.smul_right,B,hB,hb,hu.trans inter_subset_right,?_⟩
  intro x hx
  change χ x • h x = f x
  rw [(hχ₀ _).mp (subset_closure hx),one_smul,he (hu hx).1]

structure Plant (K : Set (Vec q)) (D : Vec q → Passage n d m) (γ ρ : ℝ) where
  base : Base K D γ
  radius : 0 < ρ
  chart : ∀ i ∈ K, (D i).Chart ρ
  φ : Input q n d → Output n d
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  speed : ∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v, ∀ w ∈ closedBall (D i).w₀ ρ,
    ∀ y ∈ closedBall (0 : Vec n) ρ, ∀ e ∈ Icc (-ρ) ρ, 0 < (D i).k x w y e
  agrees : ∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v, ∀ w ∈ closedBall (D i).w₀ ρ,
    ∀ y ∈ closedBall (0 : Vec n) ρ, ∀ e ∈ Icc (-ρ) ρ, φ (address D i x w y e) =
      ((D i).k x w y e,(D i).G x w y e,(D i).F x w y e)

theorem Chart.mono {r : ℝ} (h : P.Chart ρ) (hr : r ≤ ρ) : P.Chart r := by
  have hw := closedBall_subset_closedBall (x := P.w₀) hr
  have he : Icc 0 r ⊆ Icc 0 ρ := Icc_subset_Icc_right hr
  exact ⟨h.1.mono (fun _ hz => ⟨hz.1,hw hz.2.1,he hz.2.2⟩),
    fun w hm e hp => h.2 _ (hw hm) _ (he hp)⟩

namespace Package
variable (R : Package K D γ ρ)

theorem anchor_mem {z : Vec q × ℝ} (hz : z ∈ sites K D) :
    anchor D z ∈ R.toAtlas.zone := by
  have hh := R.ready hz.1 hz.2 (mem_closedBall_self R.radius.le) (left_mem_Icc.mpr R.radius.le)
  exact ⟨hh.region,hh.region⟩

include R in
theorem plant : ∃ r, Nonempty (Plant K D γ r) := by
  have hc := R.base.sites_compact.image_of_continuousOn R.base.anchor_cont
  obtain ⟨f,hd,hs,V,hV,hA,hU,hv⟩ := supported_extend hc R.toAtlas.zone_open
    (image_subset_iff.mpr (fun _ hz => R.anchor_mem hz)) R.toAtlas.system_smooth
  let A := fun z : (Vec q × ℝ) × Vec d × Vec n × ℝ =>
    address D z.1.1 z.1.2 ((D z.1.1).w₀+z.2.1) z.2.2.1 z.2.2.2
  have hi : MapsTo (fun z : (Vec q × ℝ) × Vec d × Vec n × ℝ => z.1.1)
      (sites K D ×ˢ univ) K := fun _ hz => hz.1.1
  have hd' : ContinuousOn A (sites K D ×ˢ univ) :=
    (continuousOn_fst.fst.prodMk (R.base.entry_cont.comp continuousOn_fst.fst hi)).prodMk
      (continuousOn_fst.snd.prodMk (((R.base.w₀.comp continuousOn_fst.fst hi).add
        continuousOn_snd.fst).prodMk continuousOn_snd.snd))
  have hj (z) (hz : z ∈ sites K D) : A (z,0) ∈ V := by
    simpa only [A,anchor,Prod.fst_zero,Prod.snd_zero,add_zero] using
      (show anchor D z ∈ V from hA ⟨z,hz,rfl⟩)
  obtain ⟨r,hr,ha⟩ := compact_radius (P := fun z p => A (z,p) ∈ V)
    R.base.sites_compact fun z hz =>
      (hd' (z,0) ⟨hz,mem_univ _⟩).eventually (hV.eventually_mem (hj z hz))
  let l := min r ρ
  have hl : l ≤ ρ := min_le_right _ _
  have hu (i) (hi : i ∈ K) (x) (hx : x ∈ Icc (D i).a (D i).v)
      (w) (hw : w ∈ closedBall (D i).w₀ l)
      (y) (hy : y ∈ closedBall (0 : Vec n) l) (e) (he : e ∈ Icc (-l) l) :
      R.toAtlas.ready i x w e ∧ address D i x w y e ∈ V := by
    constructor
    · exact (R.prepared i hi w (closedBall_subset_closedBall hl hw) e
        (Icc_subset_Icc (neg_le_neg hl) hl he)).mono (Icc_subset_uIcc hx)
    have hn : ‖(w-(D i).w₀,y,e)‖ ≤ r := by
      apply le_trans _ (min_le_left _ ρ)
      rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,← dist_eq_norm]
      exact max_le hw (max_le (by simpa only [mem_closedBall,dist_zero_right] using hy) (abs_le.mpr he))
    have ht := ha (i,x) ⟨hi,hx⟩ _ hn
    simpa only [A,add_sub_cancel] using ht
  refine ⟨l,⟨⟨R.base,lt_min hr R.radius,fun i hi => (R.chart hi).mono hl,f,hd,hs,?_,?_⟩⟩⟩
  · intro i hi x hx w hw y hy e he
    obtain ⟨hh,hz⟩ := hu i hi x hx w hw y hy e he
    exact hh.speed (hU hz)
  intro i hi x hx w hw y hy e he
  obtain ⟨hh,hz⟩ := hu i hi x hx w hw y hy e he
  exact (hv hz).trans (hh.system y)

end Package
end Passage
end ReturnLaws
