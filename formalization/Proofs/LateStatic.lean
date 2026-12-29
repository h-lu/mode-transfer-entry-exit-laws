module

public import Statement
public import Proofs.LateLimits

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## From uniform orbit estimates to all height and inverse laws -/

set_option synthInstance.maxHeartbeats 180000
namespace Shot
variable {s : ℕ} {S : Shot s} {t u T e d a b x C K L r tol η : ℝ}
    {ω₀ : ℝ → ℝ}

theorem Tune.raise (h : S.Tune T e C) (hC : 0 < C) (hK : C ≤ K) : S.Tune T e K := by
  intro t ht
  obtain ⟨ha,hb,hu⟩ := h t ht
  exact ⟨ha,hb,hu.trans (mul_le_mul_of_nonneg_right hK
    (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hu) hC))⟩

theorem Thresholds.edge (h : S.Thresholds T ω₀ e) (hT : 0 < T) (he : 0 < e)
    (hd : Wide ω₀ e d) :
    (S.excess T e d = 0 → S.Hit e d T) ∧ (S.excess T e d < 0 → S.NoHit e d T) := by
  have hs : S.Shooting T e := ⟨he,hT,ω₀,h⟩
  have hh := (h.2.2 _ (right_mem_Icc.mpr hT.le)).2.2.2.2 d hd
  exact ⟨fun hv => hh.1.mpr ((div_eq_one_iff_eq hs.final_pos.ne').mp (sub_eq_zero.mp hv)),
    fun hv => hh.2.2.mpr ((div_lt_one hs.final_pos).mp (sub_neg.mp hv))⟩

end Shot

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

theorem Variation.raise (h : G.Variation S e t η) (ht : η ≤ tol) :
    G.Variation S e t tol :=
  ⟨h.1,h.2.1.trans ht,h.2.2.1,h.2.2.2.1,h.2.2.2.2.trans ht⟩

def Measured (G : Graph s) (S : Shot s) (T : ℝ) : Prop :=
  ∀ η > 0, Small fun e => ∀ t ∈ Icc (0:ℝ) T,
    G.Variation S e t η ∧ |G.scaledSlope S T e t - G.B S t| ≤ η

structure Static (G : Graph s) (S : Shot s) (r T : ℝ) : Prop where
  stage : S.Stage
  even : Even S.D.n
  pos : 0 < T
  mass : ∀ ω₀, Allowance ω₀ → S.MassLaw T ω₀
  branch : G.Branch S r T
  pref : G.Prefactor S T
  action : ∃ C, G.Action S T C

namespace Static
variable (h : G.Static S r T)
include h

theorem shots (hω : Allowance ω₀) :
    ∃ C > 0, Small fun e => S.Shooting T e ∧ S.Thresholds T ω₀ e ∧ S.Tune T e C := by
  obtain ⟨C,hC,hb⟩ := ((h.mass _ hω).2.2.2.2.2 h.even).2
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,ScaleLimit.pos] with e he hp
  exact ⟨⟨hp,h.pos,ω₀,he.1⟩,he⟩

theorem shooting : Small fun e => S.Shooting T e := by
  obtain ⟨_,_,ht⟩ := h.shots (ω₀ := fun _ => 0) ⟨Eventually.of_forall fun _ => le_rfl,
    tendsto_const_nhds⟩
  exact ht.mono fun _ he => he.1

theorem late (hv : G.Measured S T) : G.LateLaw S r T := by
  obtain ⟨C,hC⟩ := h.action
  obtain ⟨c₁,c₂,hw⟩ := weights hC h.even h.pref
  have hη : 0 < (1:ℝ)/2 := by norm_num
  have ha : G.Asymptotic S T C (comparison S c₁ c₂) := by
    refine ⟨hC,hw.comparison_pos,?_⟩
    filter_upwards [h.shooting,hv _ (mul_pos hη hw.pos)] with e hs he
    exact hw.coarse ⟨hs,hη.le,fun t ht => hw.compare hs hη.le (fun u hu => (he _ hu).2) ht⟩ le_rfl
  have hz : Allowance (fun _ => 0) := ⟨Eventually.of_forall fun _ => le_rfl,tendsto_const_nhds⟩
  refine ⟨(h.mass _ hz).1,h.branch,h.pref,ha.limits,?_⟩
  intro ω₀ hω
  obtain ⟨B,hB,ht⟩ := h.shots hω
  let K := max B (comparison S c₁ c₂)
  refine ⟨K,lt_max_of_lt_left hB,?_⟩
  intro tol htol
  obtain ⟨σ,hσ,hs⟩ := hw.separation (K := K) (le_max_right _ _) htol
  filter_upwards [ht,hv _ (lt_min htol hσ)] with e hh he
  obtain ⟨hb,hi⟩ := hs e hh.1 (fun _ hu =>
    ⟨(he _ hu).1.raise (min_le_left _ _),(he _ hu).2.trans (min_le_right _ _)⟩)
  exact ⟨hh.2.1,hh.2.2.raise hB (le_max_left _ _),hb,hi,
    fun _ hd => hh.2.1.edge h.pos hh.1.pos hd⟩

end Static
end Graph
end ReturnLaws
