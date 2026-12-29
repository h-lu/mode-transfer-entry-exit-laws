module

public import Statement
public import Proofs.PhysicalWindowMap
public import Proofs.DuoCuts
public import Proofs.GradePrecision
public import Proofs.ChainPencil

@[expose] public section
noncomputable section

open Set Filter
namespace ReturnLaws

/-- Corollary 7.6. The same constants cover all admissible sections and
all tolerances. The augmented precision statement retains the capped case. -/
theorem windows : WindowsSpec := by
  intro n g k hk G a b hs
  refine ⟨Duo.lift (by unfold Graded.pencil; fun_prop),?_⟩
  intro ws hw h hh
  refine ⟨?_,fun _ hR _ hC _ ht => hs.window_change hk hh hR hC ht,?_⟩
  · obtain ⟨hi,M,hM,hm⟩ := hs.window_growth hk hh
    rw [← hs.window_pencil hk] at hw
    have hp := hs.powers hk (gradeOrder k)
    obtain ⟨L,hL,U,hU,hu⟩ := hp.window_map hw (by unfold gradeOrder; omega) hh False
      (Eventually.of_forall fun _ _ _ _ _ _ h => h.elim)
    obtain ⟨C,hc,hb⟩ := ((eventually_ge_atTop M).and hu).exists
    refine ⟨hi,L,hL,U,hU,C,hM.trans_le hc,?_⟩
    intro tol ht
    filter_upwards [hm tol ht,hb] with e ha hb S u v he
    obtain ⟨hr,hs',hg⟩ := ha u v he
    refine ⟨⟨hr,hs',hg.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))⟩,?_⟩
    simpa only [exponent,Nat.cast_one] using hb u v he
  obtain ⟨L,hL,hl⟩ := hs.window_scale
  refine ⟨L,hL,hl,?_⟩
  filter_upwards [hs.precision hh (Graded.window_range hk hL)] with R hR
  exact hR.2.2.mono fun _ hC => hC.2

end ReturnLaws
