module

public import Statement
public import Proofs.EntryDisplacement

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## The full stopped entrance assertion, uniformly in the compact family -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν h ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}


theorem right_zone (H : R.Gauge) : Icc 0 (H.r/2) ⊆ H.zone.params :=
  fun _ he => ⟨(neg_lt_zero.mpr H.radius).trans_le he.1,he.2.trans_lt (half_lt_self H.radius)⟩

theorem in_right (H : R.Gauge) : Icc 0 (H.r/2) ⊆ Icc 0 H.r :=
  Icc_subset_Icc_right (half_lt_self H.radius).le

namespace Walk
variable {Z : ℝ → ℝ} (F : H.Walk (Stop.reflect X H.r))

theorem selected_star (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    EqOn ((D i).star X δ) (F.terminal i δ) (Icc 0 H.r) :=
  fun _ he => F.star_eq hi hδ he (actual_stop hx he.1)

include F in
theorem entry_data (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) :
    (D i).EntryData X δ (H.r/2) := by
  have hb := Stop.reflect_jet H.radius hx
  have hx₀ : Stop.reflect X H.r 0 = 0 := (Stop.pos_arg X le_rfl).trans hx.zero
  have hs := F.selected_star hi hδ hx
  have he := hs (left_mem_Icc.mpr H.radius.le)
  refine ⟨fun e he => F.continued hi hδ (H.in_right he) (actual_stop hx he.1),
    ((F.terminal_cd hi hδ hb).mono H.right_zone).congr (hs.mono H.in_right),
    he.trans (F.zero_terminal hi hδ),?_⟩
  apply (F.terminal_deriv hi hδ hb hx₀).hasDerivWithinAt.congr_of_eventuallyEq _ he
  exact (eventually_mem_set.mpr (Icc_mem_nhdsGE H.radius)).mono fun _ hh => hs hh

theorem on_stop (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t) :
    ‖F.W i δ e t - (D i).star X δ e‖ ≤ e*H.r * Real.exp (-H.μ*t) := by
  have hs : |e| ≤ H.r := by rw [abs_of_nonneg he.1]; exact he.2
  rw [F.selected_star hi hδ hx he]
  apply (F.w_tail hi hδ hs ht).trans
  rw [abs_of_nonneg he.1,mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hδ.2.2.2.le he.1)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [H.start hi,H.damping]) ht)) (Real.exp_pos _).le
    (mul_nonneg he.1 H.radius.le)

theorem straight_start (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r)
    (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t) (hxe : X (e*t) = e*t) :
    HasDerivAt (fun s => (F.W i δ e s,F.Y i δ e s))
      ((D i).dynamics e 1 e ((D i).a + e*t) (F.W i δ e t,F.Y i δ e t)) t := by
  have hh := (F.physical hi hδ he (actual_stop hx he.1)).2.2 t ht
  simpa only [dynamics,one_smul,hxe] using hh.1.prodMk hh.2

theorem same_until (G : H.Walk (Stop.reflect Z H.r)) (hi : i ∈ K) (hδ : H.Tiny δ)
    (hx : Stop X H.r) (hz : Stop Z H.r) (he : e ∈ Icc 0 H.r) (ht : 0 ≤ t)
    (hx' : EqOn X id (Icc 0 (e*t))) (hz' : EqOn Z id (Icc 0 (e*t))) :
    EqOn (fun s => (F.W i δ e s,F.Y i δ e s)) (fun s => (G.W i δ e s,G.Y i δ e s)) (Icc 0 t) := by
  have hh (s) (hs : s ∈ Icc 0 t) : e*s ∈ Icc 0 (e*t) :=
    ⟨mul_nonneg he.1 hs.1,mul_le_mul_of_nonneg_left hs.2 he.1⟩
  have ha (s) (hs : s ∈ Icc 0 t) : (D i).a+e*s ∈ Icc (D i).a (D i).v := by
    have h := G.loc_actual hi (actual_stop hz he.1) hs.1
    simpa only [loc,hz' (hh s hs),id_eq] using h
  apply R.unique (a := e) (b := 1) (X := fun s => (D i).a+e*s) hi
    ⟨he.1,he.2.trans H.sub⟩ (fun _ hs => ha _ hs) ordConnected_Icc (left_mem_Icc.mpr ht)
  · simp only [F.start_w,F.start_y,G.start_w,G.start_y]
  · exact fun _ hs => F.straight_start hi hδ hx he hs.1 (hx' (hh _ hs))
  · exact fun _ hs => G.straight_start hi hδ hz he hs.1 (hz' (hh _ hs))
  exact fun _ hs => G.tube hi hδ (by rw [abs_of_nonneg he.1]; exact he.2) hs.1

include F in
theorem independent (hδ : H.Tiny δ) (hx : Stop X H.r) (hz : Stop Z H.r) :
    ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K,
      ‖(D i).star X δ e - (D i).star Z δ e‖ ≤ C*Real.exp (-ξ/e) := by
  obtain ⟨G⟩ := H.walk hz
  obtain ⟨r,hr,hx'⟩ := hx.2.2.1
  obtain ⟨s,hs,hz'⟩ := hz.2.2.1
  have hm := lt_min hr hs
  have hμ := H.damping
  have hu := H.radius
  refine ⟨H.r+H.r,by positivity,H.μ * min r s,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hu] with e he i hi
  let t := min r s / e
  have ht : 0 ≤ t := (div_pos hm he.1).le
  have h₀ : e*t = min r s := mul_div_cancel₀ _ he.1.ne'
  have he' := Ioo_subset_Icc_self he
  have h := F.same_until G hi hδ hx hz he' ht
    (hx'.mono (Icc_subset_Icc_right (h₀.le.trans (min_le_left _ _))))
    (hz'.mono (Icc_subset_Icc_right (h₀.le.trans (min_le_right _ _))))
  have h₁ := F.on_stop hi hδ hx he' ht
  have h₂ := G.on_stop hi hδ hz he' ht
  rw [norm_sub_rev,show F.W i δ e t = G.W i δ e t from congrArg Prod.fst
    (h (right_mem_Icc.mpr ht))] at h₁
  apply ((norm_sub_le_norm_sub_add_norm_sub _ (G.W i δ e t) _).trans (add_le_add h₁ h₂)).trans
  rw [add_mul,neg_mul,← mul_div_assoc,neg_div]
  have h₃ := mul_le_of_le_one_left hu.le (he'.2.trans H.small)
  exact add_le_add (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le)

end Walk

theorem uniform_entry (H : R.Gauge) (hx : Stop X H.r) :
    Small fun δ =>
      (∃ r > 0, ∀ i ∈ K, (D i).EntryData X δ r) ∧
      (∀ Z, Stop Z H.r → ∃ C > 0, ∃ ξ > 0, Small fun e => ∀ i ∈ K,
        ‖(D i).star X δ e - (D i).star Z δ e‖ ≤ C*Real.exp (-ξ/e)) := by
  obtain ⟨F⟩ := H.walk hx
  filter_upwards [H.tiny] with δ hδ
  exact ⟨⟨H.r/2,half_pos H.radius,fun _ hi => F.entry_data hi hδ hx⟩,
    fun _ hz => F.independent hδ hx hz⟩

end Gauge
end Plant
end Passage
end ReturnLaws
