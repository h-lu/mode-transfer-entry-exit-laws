module

public import Statement
public import Proofs.ClockAxis

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## One choice of graph and clock expansion before the height allowance -/

set_option synthInstance.maxHeartbeats 180000
namespace Timer
open Shot Feedback
variable {s p n j : ℕ} {S : Shot s} {D : Feedback s} {fromU : Bool} {P : Timer s} {G : Graph s}
    {a b t u x y e d r T C K L M B H A ξ ρ δ η R Q X Z J F N U V W θ σ κ τ ε tol : ℝ}
    {v w z : Vec s} {ω₀ : ℝ → ℝ}
open ReturnLaws.Graph Surface
variable {Y : Feedback.Point s → Vec s} {m : ℝ} {F₀ : Surface ℝ}

def Expands (V : Surface ℝ) (a b r : ℝ) :=
  ∃ ρ > 0, ∃ C > 0, Expansion V 2 a b r ρ C

theorem Expands.restrict (h : Expands F₀ a b r) (hi : Icc x y ⊆ Icc a b) :
    Expands F₀ x y r := by
  obtain ⟨ρ,hρ,C,hC,hh⟩ := h
  exact ⟨ρ,hρ,C,hC,fun z hz => hh z ⟨hi hz.1,hz.2⟩⟩

theorem expansion_on_interval (hd : D.Admissible fromU) (he : Expanded F₀ 2 (D.P.b,0)) :
    Small fun r => Small fun T => Expands F₀ (D.X (-T)) (D.X T) r := by
  obtain ⟨C,hC,hh⟩ := he
  obtain ⟨u,hu,b,hb,ρ,hρ,hv⟩ := slab_rectangle hh
  filter_upwards [ScaleLimit.id_zero.eventually (gt_mem_nhds hb)] with r hr
  filter_upwards [hd.inside hu] with T hT
  refine ⟨ρ,hρ,C,hC,?_⟩
  rintro ⟨x,m⟩ ⟨hx,hm⟩
  have hp := hv x (Ioo_subset_Icc_self (hT hx)) m
    (Icc_subset_Icc (neg_le_neg hr.le) hr.le hm)
  have h₀ := hp 0 (left_mem_Icc.mpr hρ.le)
  exact ⟨h₀.1,h₀.2.1,fun _ he => (hp _ he).2.2⟩

structure Setting (P : Timer s) (S : Shot s) (G : Graph s) (r R Q : ℝ) : Prop extends
    P.Zone S G r R Q where
  origin : P.Origin S G
  smallGraph : 2*r ≤ R
  packet : ∃ ρ C J, G.Patch S r ρ C J
  axis : ∀ x ∈ Icc S.left S.right, HasDerivAt (P.observable G 0 x) (P.slope S x) 0
  quotient : ∀ x ∈ Icc S.left S.right, ContDiffAt ℝ 2 (P.Q S G) x
  amplitude : Expands (P.observable G) S.left S.right r
  correction : Expands (P.g S G) S.left S.right r
  vanish : S.D.p = 1 → ∃ K, ∀ x ∈ Icc S.left S.right, Vanishing S (P.g S G) r K x

theorem Origin.window (h : P.Origin S G) :
    ∃ K, Small fun r => S.D.p = 1 →
      ∀ᶠ x in 𝓝 S.D.P.b, Vanishing S (P.g S G) r K x := by
  by_cases hp : S.D.p = 1
  · obtain ⟨K,_,hk⟩ := h.vanish_g hp
    exact ⟨K,hk.mono fun _ hr _ => hr⟩
  exact ⟨1,Eventually.of_forall fun _ he => (hp he).elim⟩

theorem settings (hp : P.Regular D fromU) (hd : D.Admissible fromU) (hc : 0 < D.c) :
    ∃ G r R Q, Outer D fromU fun S => P.Setting S G r R Q := by
  obtain ⟨G,ho⟩ := origins hp hd
  obtain ⟨R,hR,Q,_,hz⟩ := zones hp ho.germ hc
  obtain ⟨K,hk⟩ := ho.window
  obtain ⟨ρ,C,J,U,hU,hh⟩ := ho.germ.patches
  obtain ⟨r,hz',hsmall,hp',ha,hg,hk'⟩ :=
    (hz.and ((ScaleLimit.mul_small 2 hR).and (hh.and
      ((expansion_on_interval hd ho.observable).and
        ((expansion_on_interval hd ho.expansion).and hk))))).exists
  have hv : Small fun T => D.p = 1 → ∀ x ∈ Icc (D.X (-T)) (D.X T),
      Vanishing (⟨D,fromU,0,0⟩ : Shot s) (P.g ⟨D,fromU,0,0⟩ G) r K x := by
    by_cases ha : D.p = 1
    · exact (hd.near (hk' ha)).mono fun _ hw _ => hw
    exact Eventually.of_forall fun _ he => (ha he).elim
  have hq := (ho.quotient.of_le (m := 2) (by norm_num)).eventually (by simp)
  refine ⟨G,r,R,Q,?_⟩
  filter_upwards [hz',ha,hg,hv,hd.inside hU,hd.near ho.axis,hd.near hq]
    with T ht hu hG hw hi hj hQ
  refine ⟨ht.1,ht.2.1,?_⟩
  filter_upwards [ht.2.2] with δ hy
  exact ⟨hy,ho.recast T δ,hsmall.le,⟨ρ,C,J,hp' T δ (hi.trans Ioo_subset_Icc_self)⟩,
    hj,hQ,hu,hG,fun h₁ => ⟨K,fun _ hx => (hw h₁ _ hx).recast T δ⟩⟩

end Timer
end ReturnLaws
