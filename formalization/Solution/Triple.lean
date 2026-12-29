module

public import Statement
public import Proofs.TripleLimits
public import Proofs.TripleUnique

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


open Triple

/-- Proposition 4.4. All terms retain their coupling signs. Uniqueness
uses the convex two-jump integral and the duration bound for the tail. -/
theorem tripleTransfer : Triple.TransferSpec := by
  intro B v hB hv hv'
  exact ⟨transition B,coarse_expansion hB hv hv',fun Q _ => fine_expansion hB hv hv' Q,
    zero_location hB hv hv'⟩

/-- Corollary 4.5. The terminal amplitude is defined by the test at v.
The first hit uses the original sphere and the entrance at −2. -/
theorem tripleHit : Triple.HitSpec := by
  intro B v hB hv hv' δ hδ
  refine ⟨actual_test hB hv hv' hδ,fun M _ => power_test hB hv hv' hδ M,?_⟩
  intro h
  have hl : q₀ B - 1 < q₀ B := sub_lt_self _ one_pos
  have hm : q₀ B < q₀ B + 1 := lt_add_one _
  constructor
  · obtain ⟨f,hf⟩ := choose_small (exists_zero hB hv hv' h hl hm)
    refine ⟨f,tuning_between (hl.trans hm).le (hf.mono fun _ he => he.1),?_⟩
    filter_upwards [hf,regime B] with e he r
    have hz := he.2.2.2
    exact ⟨hz,r.cancel hB hδ (d_small he.2.1) hv' hz⟩
  intro t ht
  rcases ht.1.eq_or_lt with h₀|h₀
  · subst t
    have hf := tuning (q₀ B + 1)
    have hg : Small fun e => 1 ≤ Real.exp (S (tune (q₀ B + 1) e) v/e) *
        |D B v e (tune (q₀ B + 1) e)| := by
      filter_upwards [power_growth B hv 2 1,D_power hB hv hv' h hm,hf.2] with e he hD hd
      exact he _ (d_small hd) hD
    obtain ⟨x,hx,hx'⟩ := limit_hit hB hv hv' hδ u_b.le hf hg (residual_b hB hv hv' h hm)
    refine ⟨_,x,hf,hx,?_⟩
    filter_upwards [hx'] with e he
    exact ⟨he.1,he.2.1,he.2.2.1,fun hlt => False.elim (lt_irrefl _ hlt)⟩
  · obtain ⟨f,hf,hlv⟩ := level_exists hB hv hv' hδ h₀ h
    have hg : Small fun e => 1 ≤ Real.exp (S (f e) v/e) * |D B v e (f e)| := by
      filter_upwards [level_growth hB hv hv' hδ h₀ ht.2,hf.2,hlv] with e he hd hc
      exact he _ (d_small hd) hc
    obtain ⟨x,hx,hx'⟩ := limit_hit hB hv hv' hδ (terminal_lt h₀).le hf hg
      (residual_level hB hv hv' hδ hf hlv)
    refine ⟨f,x,hf,hx,?_⟩
    filter_upwards [hx',hlv] with e he hc
    exact ⟨he.1,he.2.1,he.2.2.1,fun _ => hc⟩

end ReturnLaws
