module

public import Statement
public import Proofs.StableInterior

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Derivative induction for a scalar coupled to a stable subsystem -/

theorem tube_near {x : ℝ} {P : ℝ × ℝ → Prop} (h : ∀ᶠ z in tube x, P z) :
    ∀ᶠ z in tube x, ∀ᶠ t in 𝓝 z.2, P (z.1,t) :=
  tube_local (P := fun e y => P (e,y)) h

theorem cd_from_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {x : ℝ} {u v : ℝ → E}
    (h : ∀ᶠ t in 𝓝 x, HasDerivAt u (v t) t) (hv : ContDiffAt ℝ j v x) :
    ContDiffAt ℝ (j+1:ℕ) u x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (h.and (hv.eventually (by simp)))
  suffices ContDiffOn ℝ ((j:ℕ∞ω)+1) u s by
    simpa using this.contDiffAt (ho.mem_nhds hx)
  refine (contDiffOn_succ_iff_deriv_of_isOpen ho).mpr
    ⟨fun y hy => (hs hy).1.differentiableAt.differentiableWithinAt,by simp,?_⟩
  exact (show ContDiffOn ℝ j v s from fun y hy =>
    (hs hy).2.contDiffWithinAt).congr fun _ hy => (hs hy).1.deriv

open Asymptotics
set_option synthInstance.maxHeartbeats 160000
namespace Lyapunov
variable {n j i : ℕ} {B : ℝ → Op n} {p : ℝ → ℝ → ℝ} {q : ℝ → ℝ → Vec n}
  {P : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] ℝ}
  {Q : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] Vec n} {a b x d e K : ℝ}

/-- Local equations in a smooth transported frame. The complementary block
is kept on the full space, with its artificial scalar direction damped. -/
structure JetSystem (B : ℝ → Op n) (P : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] ℝ)
    (Q : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] Vec n)
    (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ → Vec n) (x d : ℝ) : Prop where
  stable : ContDiffAt ℝ ∞ B x
  scalar : ContDiffAt ℝ ∞ (Function.uncurry P) (0,x)
  fast : ContDiffAt ℝ ∞ (Function.uncurry Q) (0,x)
  vanish : ∀ᶠ t in 𝓝 x, P 0 t (1,0) = 0
  dp : ∀ᶠ z in tube x, HasDerivAt (p z.1) (P z.1 z.2 (p z.1 z.2,q z.1 z.2)) z.2
  dq : ∀ᶠ z in tube x, HasDerivAt (q z.1) ((d/z.1) • B z.2 (q z.1 z.2) +
    Q z.1 z.2 (p z.1 z.2,q z.1 z.2)) z.2

def rhs (P : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] ℝ)
    (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ → Vec n) (e t : ℝ) := P e t (p e t,q e t)
def source (Q : ℝ → ℝ → (ℝ × Vec n) →L[ℝ] Vec n)
    (p : ℝ → ℝ → ℝ) (q : ℝ → ℝ → Vec n) (e t : ℝ) := Q e t (p e t,q e t)
def stiff (B : ℝ → Op n) (q : ℝ → ℝ → Vec n) (e t : ℝ) := B t (q e t)

namespace JetSystem
variable (h : JetSystem B P Q p q x d)
include h

theorem regular (j : ℕ) : ∀ᶠ z in tube x,
    ContDiffAt ℝ j (p z.1) z.2 ∧ ContDiffAt ℝ j (q z.1) z.2 := by
  induction j with
  | zero =>
    filter_upwards [tube_near h.dp,tube_near h.dq] with z hp hq
    simp only [Nat.cast_zero,contDiffAt_zero]
    constructor
    · exact ⟨_,hp,fun t ht => ht.continuousAt.continuousWithinAt⟩
    · exact ⟨_,hq,fun t ht => ht.continuousAt.continuousWithinAt⟩
  | succ j ih =>
    filter_upwards [tube_near h.dp,tube_near h.dq,ih,
      (JetClose.smooth h.scalar j).regular,(JetClose.smooth h.fast j).regular,
      ((h.stable.of_le (m := j) (by simp)).eventually (by simp)).prod_inr
        (𝓝[>] (0:ℝ))] with z hp hq hr hP hQ hB
    have ht := hr.1.prodMk hr.2
    exact ⟨cd_from_deriv hp (hP.clm_apply ht),cd_from_deriv hq
      (((hB.clm_apply hr.2).const_smul _).add (hQ.clm_apply ht))⟩


theorem scalar_step (hp : JetClose j p (fun _ => 1) x)
    (hq : JetClose j q (fun _ => 0) x) : JetClose (j+1) p (fun _ => 1) x := by
  refine JetClose.step contDiffAt_const ((h.regular _).mono fun _ hz => hz.1) hp.value ?_
  refine ((JetClose.smooth h.scalar _).clm (hp.pair hq)).congr ?_ ?_
  · exact h.dp.mono fun _ hz => hz.deriv.symm
  · filter_upwards [h.vanish] with t ht
    simp [ht]

theorem q_formula (j : ℕ) :
    ∀ᶠ z in tube x, iteratedDeriv (j+1) (q z.1) z.2 =
      (d/z.1) • iteratedDeriv j (stiff B q z.1) z.2 +
        iteratedDeriv j (source Q p q z.1) z.2 := by
  filter_upwards [tube_near h.dq,h.regular j,(JetClose.smooth h.fast j).regular,
    ((h.stable.of_le (m := j) (by simp)).eventually (by simp)).prod_inr
      (𝓝[>] (0:ℝ))] with z hz hr hQ hB
  have hv : ContDiffAt ℝ j (stiff B q z.1) z.2 := hB.clm_apply hr.2
  have hw : ContDiffAt ℝ j (source Q p q z.1) z.2 := hQ.clm_apply (hr.1.prodMk hr.2)
  have hh : deriv (q z.1) =ᶠ[𝓝 z.2] (d/z.1) • stiff B q z.1 + source Q p q z.1 :=
    hz.mono fun _ ht => ht.deriv
  rw [iteratedDeriv_succ',hh.iteratedDeriv_eq,iteratedDeriv_add (f := (d/z.1) • stiff B q z.1) (hv.const_smul (d/z.1)) hw,
    iteratedDeriv_const_smul hv]

theorem bound_top (hp : JetClose j p (fun _ => 1) x)
    (hq : JetClose j q (fun _ => 0) x) :
    (fun z => iteratedDeriv (j+1) (q z.1) z.2) =O[tube x] (fun _ => (1:ℝ)) := by
  have hs : JetClose j (stiff B q) (fun _ => 0) x := by
    simpa only [map_zero] using!
      (JetClose.fixed (h.stable.of_le (m := j) (by simp))).clm hq
  have ht := jet_div (hs.zero le_rfl) d
  have hu := ((JetClose.smooth h.fast _).clm (hp.pair hq)).bounded le_rfl
  exact (ht.add hu).congr' (EventuallyEq.symm (h.q_formula j)) .rfl


theorem source_top (hp : JetClose j p (fun _ => 1) x)
    (hq : JetClose j q (fun _ => 0) x) :
    (fun z => iteratedDeriv (j+1) (source Q p q z.1) z.2) =O[tube x] (fun _ => (1:ℝ)) := by
  have hh := h.regular (j+1)
  apply (JetClose.smooth h.fast (j+1)).clm_top (hp.pair hq) contDiffAt_const
    (hh.mono fun _ hz => hz.1.prodMk hz.2)
  refine (((h.scalar_step hp hq).bounded le_rfl).prod_left (h.bound_top hp hq)).congr' ?_ .rfl
  filter_upwards [hh] with z hz
  exact (iterated_pair hz.1 hz.2).symm

theorem fast_step (hc : Control B a b K) (hx : x ∈ Ioo a b) (hd : |d| = 1)
    (hp : JetClose j p (fun _ => 1) x) (hq : JetClose j q (fun _ => 0) x) :
    (fun z => iteratedDeriv (j+1) (q z.1) z.2) =O[tube x] (fun z => z.1) := by
  have hr := (JetClose.fixed (h.stable.of_le (m := (j+1:ℕ)) (by simp))).comm_zero
    hq ((h.regular _).mono fun _ hz => hz.2)
  let w := fun e t => (d/e) • jetRem (j+1) B (q e) t + iteratedDeriv (j+1) (source Q p q e) t
  apply interior (u := fun e => iteratedDeriv (j+1) (q e)) (w := w) hc hx hd
    (h.bound_top hp hq) ((jet_div hr d).add (h.source_top hp hq))
  filter_upwards [h.q_formula (j+1),h.regular (j+1+1)] with z hz hy
  have ht : ContDiffAt ℝ 1 (iteratedDeriv (j+1) (q z.1)) z.2 :=
    cd_iterated (hy.2.of_le (by simp [add_comm]))
  apply (ht.differentiableAt one_ne_zero).hasDerivAt.congr_deriv
  rw [← iteratedDeriv_succ,hz]
  unfold w jetRem stiff
  rw [smul_sub]
  abel

theorem close (hc : Control B a b K) (hx : x ∈ Ioo a b) (hd : |d| = 1)
    (hp : (fun z => p z.1 z.2 - 1) =O[tube x] (fun z => z.1))
    (hq : (fun z => q z.1 z.2) =O[tube x] (fun z => z.1)) (j : ℕ) :
    JetClose j p (fun _ => 1) x ∧ JetClose j q (fun _ => 0) x := by
  induction j with
  | zero =>
    have hr := h.regular 0
    simp only [Nat.cast_zero] at hr
    exact ⟨JetClose.of_zero contDiffAt_const (hr.mono fun _ h' => h'.1) hp,
      JetClose.of_zero contDiffAt_const (hr.mono fun _ h' => h'.2) (by simpa using hq)⟩
  | succ j ih =>
    refine ⟨h.scalar_step ih.1 ih.2,contDiffAt_const,(h.regular _).mono fun _ hz => hz.2,?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl|hi'
    · simpa using h.fast_step hc hx hd ih.1 ih.2
    · exact ih.2.error i (Nat.le_of_lt_succ hi')

end JetSystem
end Lyapunov
end ReturnLaws
