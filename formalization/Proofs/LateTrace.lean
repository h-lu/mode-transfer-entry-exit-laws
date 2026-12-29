module

public import Statement
public import Proofs.LateData

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## Drift estimates on every stopped orbit with a common bound before choosing T -/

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

theorem member (hm : m ∈ Ioo 0 r) : m ∈ Icc (-r) r :=
  ⟨(neg_nonpos.mpr (hm.1.trans hm.2).le).trans hm.1.le,hm.2.le⟩

structure Trace (G : Graph s) (S : Shot s) (r H C ξ e d : ℝ) : Prop where
  stage : S.Stage
  pos : 0 < e
  small : e ≤ 1
  scale : 0 < H
  coeff : 0 < C
  decay : 0 < ξ
  negligible : C * Real.exp (-ξ/e) ≤ e^2
  input : 0 < d
  lines : S.Lines e
  ray : S.Ray e C
  cone : S.Cone e d C ξ
  tracks : G.Tracks S e d r C ξ
  error : ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t),
    |G.drift S e d x| ≤ H*S.m e d x
  linear : ∀ t, S.StopAt e d t → ∀ x ∈ Icc S.left (S.D.X t),
    |G.drift S e d x - first (G.f S) x (S.m e d x)| ≤ H*e

theorem drift_error (he : 0 < e) (hm : 0 < m) (ha : |e*a-b| ≤ C*m*Real.exp (-ξ/e))
    (hb : C*Real.exp (-ξ/e) ≤ e^2) :
    |a-u/e - (b-u)/e| ≤ m*e := by
  rw [sub_sub,← add_div,add_sub_cancel,← mul_div_cancel_left₀ a he.ne',← sub_div,
    abs_div,abs_of_pos he,div_le_iff₀ he]
  exact ha.trans (by simpa only [sq,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hb hm.le)

theorem Local.traces (h : G.Local S r) (hs : S.Stage) (hω : Allowance ω₀) :
    ∃ H > 0, ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ d, Wide ω₀ e d →
      G.Trace S r H C ξ e d := by
  obtain ⟨hr,⟨ρ,hρ,B,hB,hv⟩,ht⟩ := h
  obtain ⟨C,hC,ξ,hξ,hh⟩ := ht _ hω
  have hf := hv.2.2.1
  obtain ⟨K,hK,hk⟩ := hf.relative hB (by intros; simp [Graph.f])
  refine ⟨max (1+K) (r+B),lt_max_of_lt_left (by positivity),C,hC,ξ,hξ,?_⟩
  filter_upwards [ScaleLimit.pos,ScaleLimit.id_zero.eventually (gt_mem_nhds hρ),
    ScaleLimit.id_zero.eventually (gt_mem_nhds zero_lt_one),square_decay hξ C,
    hs.lines,hh] with e he he' hel hn hl hh'
  intro d hd
  obtain ⟨hc,ha⟩ := hh'.2 _ hd
  have hu : e ∈ Ioc 0 ρ := ⟨he,he'.le⟩
  have hd' : 0 < d := hd.1
  refine ⟨hs,he,hel.le,lt_max_of_lt_left (by positivity),hC,hξ,hn,hd',hl,hh'.1,hc,ha,?_,?_⟩
  · intro t ht x hx
    have hh := ha t ht x hx
    have hm := hh.1
    have hi := Icc_subset_Icc_right (hs.span (ht.mem hs)).2 hx
    have hw := hk _ (Ioc_subset_Icc_self hu) hel.le x hi _ (Ioo_subset_Icc_self hm)
    rw [Real.norm_eq_abs] at hw
    have ho := drift_error (u := G.f S 0 x (S.m e d x)) he hm.1 hh.2.2.2.2.2.1 hn
    have hj : |increment (G.f S) e x (S.m e d x)| ≤ K*S.m e d x := by
      rw [increment,abs_div,abs_of_pos he,div_le_iff₀ he]
      exact hw.trans_eq (by ring)
    have hp := norm_le_norm_sub_add (G.drift S e d x) (increment (G.f S) e x (S.m e d x))
    simp only [Real.norm_eq_abs] at hp
    refine hp.trans ((add_le_add ho hj).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hm.1.le)))
    rw [add_mul,one_mul]
    exact add_le_add_left (mul_le_of_le_one_right hm.1.le hel.le) _
  intro t ht x hx
  have hh := ha t ht x hx
  have hm := hh.1
  have hi := Icc_subset_Icc_right (hs.span (ht.mem hs)).2 hx
  have hw := hf.error hu hi (member hm)
  have ho := drift_error (u := G.f S 0 x (S.m e d x)) he hm.1 hh.2.2.2.2.2.1 hn
  refine (abs_sub_le _ (increment (G.f S) e x (S.m e d x)) _).trans ?_
  exact (add_le_add ho hw).trans ((le_of_eq (add_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (add_le_add_left hm.2.le _)) he.le))


namespace Trace
variable (h : G.Trace S r H C ξ e d)
include h

theorem regular (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    ContDiffAt ℝ 1 (S.m e d) x :=
  ht.lives.smooth_m h.stage (h.stage.span (ht.mem h.stage)).2 h.lines hx

theorem bounded (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    S.m e d x ∈ Ioo 0 r := (h.tracks _ ht x hx).1

theorem M_pos (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    0 < S.M e d x :=
  h.ray.positive h.stage h.input
    (Icc_subset_Icc_right (h.stage.span (ht.mem h.stage)).2 hx)

theorem diff_log (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    DifferentiableAt ℝ (fun u => Real.log (quotientJ S e d u)) x :=
  diff_quotient ht.lives h.stage (h.stage.span (ht.mem h.stage)).2 h.lines hx
    (h.bounded ht hx).1 (h.tracks _ ht _ hx).2.2.1

theorem log_error (ht : S.StopAt e d t) (hx : x ∈ Icc S.left (S.D.X t)) :
    |deriv (fun u => Real.log (quotientJ S e d u)) x - G.h S e x (S.m e d x)/e| ≤ e := by
  rw [← mul_div_cancel_left₀ (deriv _ _) h.pos.ne',← sub_div,abs_div,abs_of_pos h.pos,
    div_le_iff₀ h.pos,← sq]
  exact (h.tracks _ ht _ hx).2.2.2.2.2.2.trans h.negligible

theorem traverse (hc : G.Channel S r T H) (hu : t ∈ Icc 0 T) (ht : S.Hit e d t)
    (ha : G.branch S (S.D.X t) < S.m e d (S.D.X t)) :
    G.Traverse S r T H e d t :=
  ⟨hc,hu,h.pos,fun _ hx => h.regular (.inl ht) hx,fun _ hx => h.bounded (.inl ht) hx,
    ha,h.error _ (.inl ht),h.linear _ (.inl ht)⟩

end Trace
end Graph
end ReturnLaws
