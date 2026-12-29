module

public import Statement
public import Proofs.GraphRates
public import Proofs.ShotLaunch

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Simultaneous constants on the entire family of stopped shots -/

set_option synthInstance.maxHeartbeats 180000
namespace Graph
open Feedback Surface
variable {s j k p i : ℕ} {D : Feedback s} {fromU : Bool}
    {S : Shot s} {G : Graph s} {Y : Point s → Vec s}
    {a b e d m t x z C K L M r T δ ξ : ℝ} {y v w : Vec s}
variable {ρ J A B H η : ℝ}
variable {R Q W N α β : ℝ} {ω₀ : ℝ → ℝ}
open Shot Lyapunov
variable {P F : ℝ}

structure Prepared (G : Graph s) (S : Shot s) (r K L H R ρ B J : ℝ) : Prop where
  equipped : S.Equipped r K L H
  patch : G.Patch S R ρ B J
  small : K*S.δ < R
  gain : smallGain K L S.δ

theorem weaken_cone (h : S.Cone e d C ξ) (he : 0 < e) (hC : 0 ≤ C)
    (hA : C ≤ A) (hη : η ≤ ξ) : S.Cone e d A η := by
  have he' := h.1
  have h₀ : C * Real.exp (-ξ/e) ≤ A * Real.exp (-η/e) :=
    mul_le_mul hA (exp_mono he hη) (Real.exp_pos _).le (hC.trans hA)
  refine ⟨⟨he'.1,he'.2.1.trans h₀,he'.2.2.1,fun hu x hx =>
    (he'.2.2.2 hu x hx).trans h₀⟩,h.2.1,?_⟩
  intro t ht x hx
  obtain ⟨hm,hj,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.2.2 t ht x hx
  exact ⟨hm,hj,h₁.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity)) hj.le),
    h₃,h₄,h₅.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    h₆.trans (mul_le_mul_of_nonneg_right hA (by positivity))⟩

namespace Prepared
variable (h : G.Prepared S r K L H R ρ B J)
include h

theorem stage : S.Stage := h.equipped.stage
theorem metric : 0 < L := h.equipped.narrow.metric
theorem pos : 0 < K := zero_lt_one.trans_le h.equipped.narrow.large

theorem interval (hc : S.Core e r K L H) (he : e ≤ ρ) (hi : S.Sharp e d S.left H)
    (ht : S.StopAt e d t) :
    G.TrackingInterval S e d S.left (S.D.X t) r K L H J := by
  have hs := hc.segment ht hi
  refine ⟨hs,?_,h.patch.bound,h.gain,h.stage.admissible.order⟩
  intro x hx
  have hx' : x ∈ Icc S.left S.right := ⟨hx.1,hx.2.trans (h.stage.span (ht.mem h.stage)).2⟩
  have hm := hs.weight hx
  exact (h.patch.packet x hx' _ ⟨(neg_nonpos.mpr h.patch.radius.le).trans hm.1.le,
    hm.2.trans h.small.le⟩ _ ⟨hc.metric.2.1.le,he⟩).site

theorem tracks (hc : S.Core e r K L H) (he : e ≤ ρ) (hi : S.Sharp e d S.left H)
    (hd : 0 < d) (hl : 0 < S.dLin e) (h₀ : S.m e d S.left ≤ 2 * Real.exp (-η/e))
    (hA : 0 < A) (ha : absorbed L 0 ≤ A) (ha' : absorbed L (crossTerm K L J) ≤ A)
    (h₁ : A ≤ C) (h₂ : 4*K^2*A ≤ C) (h₃ : 2*logCost S.D.p K A ≤ C)
    (hξ : ξ ≤ Lyapunov.budget L S.D.p) (hη : ξ ≤ η) :
    G.Tracks S e d R C ξ := by
  intro t ht x hx
  have hs := h.interval hc he hi ht
  have hv := hs.meet hx
  have hm := hv.m
  have hj := hv.j
  have hp := M_pos hv.station.box.line hl hd
  have hw := hs.estimates ha ha' hx
  have hh := (hs.early hx).trans (h₀.trans (mul_le_mul_of_nonneg_left
    (exp_mono hv.pos hη) (by norm_num : (0:ℝ) ≤ 2)))
  have hd' := decay_mono hv.pos hξ hx.1
  have hC := hA.trans_le h₁
  refine ⟨⟨hm,hv.station.ceiling.trans_lt h.small⟩,hj,hv.quotient_pos hp,?_,?_,?_,?_⟩
  · apply hw.col.trans
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hm.le) hd'
      (decayFactor_pos _ _ _ _).le (by positivity)
  · apply hw.vari.trans
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hj.le) hd'
      (decayFactor_pos _ _ _ _).le (by positivity)
  · rw [hv.m_eq]
    exact (hv.projected hw hA.le hh).trans ((le_of_eq (by ring :
      _ = 4*K^2*A*S.m e d x*Real.exp (-ξ/e))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hm.le) (Real.exp_pos _).le))
  exact (hv.logarithm hw hA.le hh hp).trans ((le_of_eq (by ring :
    _ = 2*logCost S.D.p K A*Real.exp (-ξ/e))).trans
      (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le))


theorem local_graph : G.Local S R := by
  refine ⟨h.patch.radius,⟨ρ,h.patch.width,B,h.patch.pos,h.patch.valid⟩,?_⟩
  intro ω₀ hω
  obtain ⟨F,hF,u,hu,hf⟩ := h.equipped.cones ω₀ hω
  obtain ⟨P,_,v,_,hp⟩ := h.equipped.launch ω₀ hω
  obtain ⟨η,hη,he⟩ := entrance_size (C := F) h.stage hω hu
  let A := max (absorbed L 0) (absorbed L (crossTerm K L J))
  let C := max F (max A (max (4*K^2*A) (2*logCost S.D.p K A)))
  let ξ := min u (min (Lyapunov.budget L S.D.p) η)
  have hA : 0 < A := (absorbed_pos h.metric le_rfl).trans_le (le_max_left _ _)
  have hC : F ≤ C ∧ A ≤ C ∧ 4*K^2*A ≤ C ∧ 2*logCost S.D.p K A ≤ C := by
    unfold C; grind
  have hξ : 0 < ξ := lt_min hu (lt_min (budget_pos h.metric _) hη)
  refine ⟨C,hF.trans_le hC.1,ξ,hξ,?_⟩
  filter_upwards [hf,hp,he,h.equipped.core,ScaleLimit.id_zero.eventually (gt_mem_nhds h.patch.width)]
    with e hf' hp' he' hc hρ
  refine ⟨hf'.1.mono hC.1,?_⟩
  intro d hd
  have hg := hf'.2 _ hd
  exact ⟨weaken_cone hg hc.metric.2.1 hF.le hC.1 (min_le_left _ _),
    h.tracks hc hρ.le (hp' _ hd).sharp hd.1 hf'.1.2.2.1 (he' _ hd hg.1) hA
      (le_max_left _ _) (le_max_right _ _) hC.2.1 hC.2.2.1 hC.2.2.2
      ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))⟩

end Prepared

theorem prepared (hd : D.Admissible fromU) :
    Shot.Outer D fromU fun S => ∃ G : Graph s, ∃ r K L H R ρ B J,
      G.Prepared S r K L H R ρ B J := by
  obtain ⟨G,R,ρ,B,J,u,hu,hp⟩ := patches hd
  obtain ⟨w,r,K,L,C,hr⟩ := hd.region
  have hi := hd.near (Q := fun x => x ∈ Icc (D.P.b-u) (D.P.b+u))
    (eventually_mem_set.mpr (Icc_mem_nhds (by linarith) (by linarith)))
  filter_upwards [Shot.bases hr,hi] with T ht hi'
  refine ⟨ht.1,ht.2.1,?_⟩
  have hs : Icc (D.X (-T)) (D.X T) ⊆ Icc (D.P.b-u) (D.P.b+u) := fun _ hx => hi' _ hx
  have hR := (hp T 0 hs).radius
  have hu' : Tendsto (fun δ => K*δ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ScaleLimit.id_zero.const_mul K
  filter_upwards [ht.2.2,hu'.eventually (gt_mem_nhds hR),small_gain K hr.ctrl.pos]
    with δ hδ hδ' hg
  obtain ⟨Q,Z,hz⟩ := hδ
  exact ⟨G,r,K,L,_,R,ρ,B,J,hz.equipped,hp T δ hs,hδ',hg⟩

end Graph
end ReturnLaws

