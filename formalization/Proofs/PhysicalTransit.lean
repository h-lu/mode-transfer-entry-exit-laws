module

public import Statement
public import Proofs.PhysicalCost
public import Proofs.ExteriorReading
public import Proofs.ExteriorTest
public import Proofs.WindowCompose
public import Proofs.GradeRenormalize

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Simultaneous scaled estimates for arbitrary section distances -/

set_option synthInstance.maxHeartbeats 180000
namespace Graded
open Metric Reduction
variable {n g k m J j i : ℕ} {G : Graded n g 0} {W : Window g} {ws : List (Window g)}
  {S : Scale 0} {F : ℝ → Op g} {p : ℝ → Line g}
  {a b x y u v s t ζ L M C B A γ η α e r δ σ z ρ tol w h D R₀ C₀ R K β l : ℝ}

open Window

theorem Short.star_cont (hs : G.Short k a b) (J : ℕ) (e : ℝ) :
    ContinuousOn (G.star J 0 e) (Icc a b) := by
  intro x hx
  exact ((hs.reduced_near hx J e).self_of_nhds.continuousAt.comp (x := x)
    (f := fun y => (0,e,y)) (by fun_prop)).continuousWithinAt

structure Transit (G : Graded n g 0) (k J : ℕ) (ws : List (Window g)) (a b u v C : ℝ)
    (S : Scale 0) : Prop where
  short : G.Short k a b
  tiny : Tiny S
  covered : Icc u v ⊆ Icc a b
  ordered : u < v
  large : 1 ≤ C
  route : Route (G.F J S S.e) S.η C (S.t G.c u) (S.t G.c v) ws
  cont : ContinuousOn (G.F J S S.e) (Icc (S.t G.c u) (S.t G.c v))
  left : Mark G.lo (G.F J S S.e (S.t G.c u))
  right : Mark G.hi (G.F J S S.e (S.t G.c v))

theorem Powers.tiny (hp : G.Powers k m J a b) :
    Small fun r => Tiny (powered k m r) := by
  have hu : Small fun e => e ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  filter_upwards [ScaleLimit.pos,hu,hp.eta_limit.eventually hu] with r hr hu ht
  exact ⟨pow_pos hr _,pow_pos hr _,pow_le_one₀ hr.le hu,ht⟩

theorem Powers.transit (hp : G.Powers k m J a b)
    (hw : Arrangement (G.modelLimit k m J) ws) (hh : 0 < h) :
    ∀ᶠ C : ℝ in atTop, Small fun e => ∀ u v, G.Ends a b h u v →
      G.Transit k J ws a b u v C (chainScale k m e) := by
  filter_upwards [hp.routes hw hh,eventually_ge_atTop (1:ℝ)] with C hc hC
  apply powered_small hp.short.order (P := fun S => ∀ u v, G.Ends a b h u v →
    G.Transit k J ws a b u v C S)
  filter_upwards [ScaleLimit.pos,hp.tiny,hp.marks hh,hc] with r hr ht hm hw' u v he
  obtain ⟨hv,hu⟩ := hw' u v he
  obtain ⟨hl,hg⟩ := hm u v he
  rw [current_pos _ _ _ _ hr] at hv hu hl hg
  exact ⟨hp.short,ht,he.sub,he.lt hh,hC,hv,hu,hl,hg⟩

namespace Transit
variable (H : G.Transit k J ws a b u v C S)
include H

theorem star : ContinuousOn (G.star J S.ξ S.e) (Icc u v) := by
  rw [show S.ξ = 0 from Subsingleton.elim _ _]
  exact (H.short.star_cont J _).mono H.covered

theorem choice : ∃ p, G.Pieces J S ws u v p := by
  obtain ⟨p,hp⟩ := H.route.choice
  exact ⟨p,H.route.ready hp⟩

theorem factor (hp : G.Pieces J S ws u v p) :
    Factor (G.multiplier J S ws u v p) (productCap C ws * (2*2)) :=
  H.route.readout hp.1 H.left H.right

theorem cap : Cap (flow (G.F J S S.e) S.η) S.η (S.t G.c u) (S.t G.c v) (productCap C ws) :=
  H.route.cap G.dim_pos H.cont H.tiny.eta_pos H.tiny.fast H.large

theorem pairs : OnPairs u v fun s t =>
    ‖G.groupFlow J S t s‖ ≤ (‖array g‖^2 * productCap C ws) * windowCost k S := by
  intro s hs t ht
  have hm := (t_mono H.tiny.pos G.c).monotone
  have hh := H.cap.uniform (zero_le_one.trans (productCap_large H.large ws))
    H.tiny.eta_pos H.tiny.fast _ ⟨hm hs.1,hm hs.2⟩ _ ⟨hm ht.1,hm ht.2⟩
  rw [G.dilation_flow H.tiny.eps H.tiny.pos H.star H.cont hs ⟨hs.1.trans ht.1,ht.2⟩]
  apply (Window.triple (G.weights_norm H.tiny.pos H.tiny.alpha) hh
    (H.short.weights_sharp H.tiny)).trans_eq
  unfold windowCost
  ring

end Transit

end Graded
end ReturnLaws
