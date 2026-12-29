module

public import Statement
public import Proofs.EntryConstant
public import Proofs.AdjointTransport

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Stop independence of terminal and adjoint coefficients at all orders -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {B : ℝ → ℝ → Op n} {T : DualSeries n} {j k : ℕ}
open Layer
open Taylor
variable {Z : ℝ → ℝ} {U : DualSeries n} {u : ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r)) (G : H.Walk (Stop.reflect Z H.r))

theorem terminal_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : Stop Z H.r) (k : ℕ) : Same k (F.terminal i δ) (G.terminal i δ) := by
  obtain ⟨C,_,ξ,hξ,hh⟩ := F.independent hδ hx hz
  have he : 0 ∈ H.zone.params := ⟨neg_lt_zero.mpr H.radius,H.radius⟩
  have ho := H.zone.opened.mem_nhds he
  refine Same.of_exponential (C := C)
    ((F.terminal_cd hi hδ (Stop.reflect_jet H.radius hx)).contDiffAt ho)
    ((G.terminal_cd hi hδ (Stop.reflect_jet H.radius hz)).contDiffAt ho) hξ ?_ k
  filter_upwards [hh,Ioo_mem_nhdsGT H.radius] with e h he
  rw [← F.selected_star hi hδ hx (Ioo_subset_Icc_self he),
    ← G.selected_star hi hδ hz (Ioo_subset_Icc_self he)]
  exact h i hi

theorem model_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : Stop Z H.r) (x : ℝ) (k : ℕ) : Same k (F.model i δ x) (G.model i δ x) := by
  exact ((F.terminal_match G hi hδ hx hz k).pair (Same.self contDiffAt_id k)).map
    (φ := fun z => R.linear (address D i x z.1 0 z.2))
    (R.linear_cd.contDiffAt.comp _ (f := fun z : Vec d × ℝ => address D i x z.1 0 z.2)
      (by unfold address; fun_prop))

include F G in
theorem dual_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : Stop Z H.r) (hd : (D i).Dual X δ T) (hd' : (D i).Dual Z δ U) :
    ∃ u > 0, ∀ k, Adjoint.Match T U k ((D i).early u) := by
  obtain ⟨r,_,ha,hb⟩ := (F.germ hi hδ hx).common hd
  obtain ⟨s,_,hc,he⟩ := (G.germ hi hδ hz).common hd'
  have hr := lt_min ha.radius hc.radius
  have h₁ : (D i).early (min r s) ⊆ (D i).early r :=
    Icc_subset_Icc_right (add_le_add_right (min_le_left _ _) _)
  have h₂ : (D i).early (min r s) ⊆ (D i).early s :=
    Icc_subset_Icc_right (add_le_add_right (min_le_right _ _) _)
  have h₃ := (hb.restrict h₁).transport (he.restrict h₂).toChart
    (fun x _ => F.model_match G hi hδ hx hz x)
  exact ⟨_,hr,h₃.unique (he.restrict h₂)
    (uniqueDiffOn_Icc (lt_add_of_pos_right (D i).a hr))⟩

end Walk

theorem straight (ht : 0 ≤ t) (hu : 0 < u) (hx : Stop X r) :
    ∀ᶠ e in 𝓝[≥] (0:ℝ), EqOn X id (Icc 0 (e*t)) ∧ e*t ∈ Icc 0 u := by
  obtain ⟨s,hs,hs'⟩ := hx.2.2.1
  have hh := (continuousAt_id.mul_const t (x := (0:ℝ))).eventually
    (gt_mem_nhds (show id (0:ℝ)*t < min s u by simpa using lt_min hs hu))
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with e he h
  exact ⟨hs'.mono (Icc_subset_Icc_right (lt_min_iff.mp he).1.le),
    mul_nonneg h ht,(lt_min_iff.mp he).2.le⟩

namespace Walk
variable (F : H.Walk (Stop.reflect X H.r)) (G : H.Walk (Stop.reflect Z H.r))

theorem data_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : Stop Z H.r) (ht : 0 ≤ t) (k : ℕ) :
    Same k (F.data δ i t) (G.data δ i t) := by
  apply Same.of_equal
    ((F.args_cd i δ).contDiffAt.comp 0 (f := fun e : ℝ => (e,t)) (by fun_prop))
    ((G.args_cd i δ).contDiffAt.comp 0 (f := fun e : ℝ => (e,t)) (by fun_prop))
  filter_upwards [straight ht H.radius hx,straight ht H.radius hz,Icc_mem_nhdsGE H.radius]
    with e he he' he₀
  have hh := F.same_until G hi hδ hx hz he₀ ht he.1 he'.1 (right_mem_Icc.mpr ht)
  have hw : F.W i δ e t = G.W i δ e t := congrArg Prod.fst hh
  have hy : F.Y i δ e t = G.Y i δ e t := congrArg Prod.snd hh
  change F.data δ i t e = G.data δ i t e
  simp only [data,args,loc,hw,hy,Stop.pos_arg _ he.2.1,
    he.1 (right_mem_Icc.mpr he.2.1),he'.1 (right_mem_Icc.mpr he'.2.1)]

theorem correction_match (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (hz : Stop Z H.r) (ht : 0 ≤ t) (k : ℕ) :
    Same k (F.correction δ i t) (G.correction δ i t) := by
  have ha := F.data_match G hi hδ hx hz ht k
  have hh := F.terminal_match G hi hδ hx hz k
  have hb : Same k (F.endpoint δ i t) (G.endpoint δ i t) :=
    ((ha.map (φ := fun z => z.1.1) contDiffAt_fst.fst).pair hh).pair
      (Same.self (contDiffAt_const (c := (0:Vec n))) k)
  exact (ha.map R.pulse_cd.snd.contDiffAt).sub
    ((hb.map R.matrix_cd.contDiffAt).apply (ha.map contDiffAt_snd))

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
