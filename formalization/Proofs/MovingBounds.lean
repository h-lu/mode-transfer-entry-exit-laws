module

public import Statement
public import Proofs.MovingFrame

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform bounds in a moving frame -/

set_option synthInstance.maxHeartbeats 160000
open Asymptotics Lyapunov
namespace Moving
variable {n : ℕ} {a b d e t s x C K M : ℝ}

def Coeff (F : Frame n) (e x K : ℝ) :=
  ‖F.P e x‖ ≤ K ∧ ‖F.Q e x‖ ≤ K ∧ ‖F.P e x - F.P 0 x‖ ≤ K*e

namespace Frame
variable {F : Frame n} {y : ℝ → Vec n} {Y : ℝ → ℝ → Vec n} {D : ℝ → ℝ}

theorem slow_est (P P₀ : (ℝ × Vec n) →L[ℝ] ℝ) (hp : ‖P‖ ≤ K) (hd : ‖P-P₀‖ ≤ K*e)
    (hz : P₀ (1,0) = 0) (u : ℝ) (v : Vec n) :
    |P (u,v)| ≤ K*(e*|u| + ‖v‖) := by
  have h₀ : P₀ (u,0) = 0 := by
    simpa [hz] using P₀.map_smul u (1,(0:Vec n))
  have he : P (u,v) = (P-P₀) (u,0) + P (0,v) := by
    rw [sub_apply,h₀,sub_zero,← map_add]
    simp
  rw [he,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  have h₁ := ((P-P₀).le_opNorm (u,0)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have h₂ := (P.le_opNorm (0,v)).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  rw [mul_add,← mul_assoc]
  simpa [Prod.norm_def] using add_le_add h₁ h₂

theorem fast_est (Q : (ℝ × Vec n) →L[ℝ] Vec n) (hQ : ‖Q‖ ≤ K)
    (u : ℝ) (v : Vec n) : ‖Q (u,v)‖ ≤ K*‖v‖ + K*|u| := by
  rw [← mul_add,← Real.norm_eq_abs]
  exact (Q.le_opNorm _).trans (mul_le_mul hQ (by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (norm_nonneg _))) (norm_nonneg _) ((norm_nonneg _).trans hQ))

namespace Regular
variable (h : F.Regular a b d)
include h

theorem local_coeff (hx : x ∈ Icc a b) :
    ∃ K, ∀ᶠ z in tube x, Coeff F z.1 z.2 K := by
  have hp := JetClose.smooth (h.scalar_smooth hx) 0
  have hq := JetClose.smooth (h.fast_smooth hx) 0
  obtain ⟨k,_,hk⟩ := tube_bound hp.value
  let M := ‖F.P 0 x‖ + 1
  let N := ‖F.Q 0 x‖ + 1
  refine ⟨max k (max M N),?_⟩
  filter_upwards [hk,tube_pos x,hp.limit.norm.eventually
    (gt_mem_nhds (show ‖F.P 0 x‖ < M by unfold M; linarith)),
    hq.limit.norm.eventually (gt_mem_nhds (show ‖F.Q 0 x‖ < N by unfold N; linarith))]
    with z hz he h₁ h₂
  exact ⟨h₁.le.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h₂.le.trans ((le_max_right _ _).trans (le_max_right _ _)),
    hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)⟩


theorem channel :
    ∃ K, Control F.B a b K ∧ Small fun e =>
      e ≤ 1 ∧ Lyapunov.cost a b K*e ≤ 1/2 ∧
      ∀ y, F.Flow y a b d e → Channel F.B (F.amp y) (F.perp y) a b e K d := by
  obtain ⟨k,hk⟩ := control h.stable (fun x hx => (h.block x hx).of_le (by simp))
  obtain ⟨M,_,hm⟩ := compact_bound (s := Icc a b) isCompact_Icc
    (P := fun K e x => Coeff F e x K)
    (fun _ _ _ _ hle he h' =>
      ⟨h'.1.trans hle,h'.2.1.trans hle,h'.2.2.trans (mul_le_mul_of_nonneg_right hle he.le)⟩)
    (fun _ hx => h.local_coeff hx)
  let K := max k M
  have hc : Control F.B a b K := hk.mono (le_max_left _ _)
  have hM : M ≤ K := le_max_right _ _
  refine ⟨K,hc,?_⟩
  filter_upwards [hc.ready,hm,ScaleLimit.id_zero.eventually (gt_mem_nhds zero_lt_one),
    ScaleLimit.mul_small (Lyapunov.cost a b K) (show (0:ℝ) < 1/2 by norm_num)] with e he hm' he' hcost
  refine ⟨he'.le,hcost.le,fun y hy => ⟨h.span.le,he,h.dir,?_,?_⟩⟩
  · intro t ht
    obtain ⟨hp,_,hd⟩ := hm' t ht
    exact ⟨_,h.dp hy ht,slow_est _ _ (hp.trans hM)
      (hd.trans (mul_le_mul_of_nonneg_right hM he.2.1.le)) (h.vanish ht) _ _⟩
  · intro t ht
    exact ⟨_,h.dq hy ht,fast_est _ ((hm' _ ht).2.1.trans hM) _ _⟩

theorem vector_bound : ∃ M > 0, ∀ x ∈ Icc a b, ‖F.V x‖ ≤ M := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn F.V (Icc a b) from
      fun _ hx => (h.v _ hx).continuousAt.continuousWithinAt)
  exact ⟨max 1 M,one_pos.trans_le (le_max_left _ _),
    fun x hx => (hM x hx).trans (le_max_right _ _)⟩

end Regular

theorem norm_est (y : ℝ → Vec n) (hx : ‖F.V x‖ ≤ M) :
    ‖y x‖ ≤ |F.amp y x| * M + ‖F.perp y x‖ := by
  calc
    _ = ‖F.amp y x • F.V x + F.perp y x‖ := by
      unfold perp; rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left
      (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)) _)

theorem perp_bound (F : Frame n) (y : ℝ → Vec n) (x : ℝ) :
    ‖F.perp y x‖ ≤ (1+‖F.L x‖*‖F.V x‖)*‖y x‖ := by
  unfold perp amp
  apply (norm_sub_le _ _).trans
  rw [norm_smul,add_mul,one_mul,mul_right_comm ‖F.L x‖]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((F.L x).le_opNorm _) (norm_nonneg _))


theorem Regular.weighted (h : F.Regular a b d)
    (hy : Small fun e => F.Flow (Y e) a b d e) {A : ℝ → ℝ}
    (ha : Small fun e => 0 < A e ∧ |F.amp (Y e) b| ≤ A e)
    (hs : Small fun e => Source (F.perp (Y e)) a b d (D e)) :
    ∃ K C, Control F.B a b K ∧ 0 < C ∧ Small fun e => ∀ t ∈ Icc a b,
      ‖Y e t‖ ≤ C*weight K e a (A e) (D e) t := by
  obtain ⟨K,hK,hc⟩ := h.channel
  obtain ⟨M,hM,hv⟩ := h.vector_bound
  have hk := hK.pos
  have hg := gain_pos hk
  refine ⟨K,3*M+K+gain K*(K*3),hK,by positivity,?_⟩
  filter_upwards [hy,ha,hs,hc] with e he ha' hs' hb
  have hh := hb.2.2 _ he
  have hp := hh.majorize hb.1 hb.2.1 ha'.1 ha'.2 hs'
  intro t ht
  have ht' := weight_pos ha'.1 hs'.1 K e a t
  have hn : D e*tail K e a t ≤ weight K e a (A e) (D e) t :=
    le_add_of_nonneg_left ha'.1.le
  have hq := hh.fast_bound ha'.1.le hs' (by norm_num : (0:ℝ) ≤ 3) hp ht
  apply (norm_est _ (hv t ht)).trans
  linarith only [mul_le_mul_of_nonneg_right (hp t ht) hM.le,hq,
    mul_le_mul_of_nonneg_left hn hk.le,
    mul_le_mul_of_nonneg_right hb.1
      (show 0 ≤ gain K*(K*3)*weight K e a (A e) (D e) t by positivity)]

end Frame
end Moving
end ReturnLaws
