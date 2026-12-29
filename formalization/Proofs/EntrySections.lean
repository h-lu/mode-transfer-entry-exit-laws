module

public import Statement
public import Proofs.EntryClock
public import Proofs.EntryInward
public import Proofs.PassageMotion
public import Proofs.PassageStop

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Short entry sections and identification with the trajectory in fast time -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
variable {l : ℝ} {W : ℝ → Vec d} {Y : ℝ → Vec n}

namespace Short
variable (h : P.Short X l)
include h

theorem pos : 0 < l := h.1
theorem section_lt : P.a + l < P.u := h.2.1
theorem next (j) : P.a+l < P.left j := h.2.2.1 j
theorem start_mem : P.a+l ∈ Ico P.a P.u := ⟨le_add_of_nonneg_right h.pos.le,h.section_lt⟩

theorem regular (hp : P.EntrySide γ) : Icc P.a (P.a+l) ⊆ P.regularSet := by
  intro t ht
  exact ⟨⟨ht.1,ht.2.trans (h.section_lt.le.trans hp.uv)⟩,
    fun j hj => (ht.2.trans_lt (h.next j)).not_ge hj.1.le⟩

theorem identity (ht : t ∈ Icc 0 l) : X t = t := h.2.2.2.1 ht

theorem length (hx : Stop X r) : l ≤ r := by
  have hv := (hx.2.1 (show l ∈ Ici 0 from h.pos.le)).2
  rwa [h.identity (right_mem_Icc.mpr h.pos.le)] at hv

omit h in
theorem scale (he : 0 < e) (ht : t ∈ Icc 0 (l/e)) : e*t ∈ Icc 0 l :=
  ⟨mul_nonneg he.le ht.1,by rw [mul_comm]; exact (le_div_iff₀ he).mp ht.2⟩

omit h in
theorem invert (he : 0 < e) (hx : x ∈ Icc a (a+l)) : (x-a)/e ∈ Icc 0 (l/e) :=
  ⟨div_nonneg (sub_nonneg.mpr hx.1) he.le,
    div_le_div_of_nonneg_right (by linarith [hx.2]) he.le⟩

theorem at_time (he : 0 < e) (ht : t ∈ Icc 0 (l/e)) : X (e*t) = e*t :=
  h.identity (scale he ht)
end Short

namespace Plant
variable {R : Plant K D γ ρ}
namespace Gauge
variable {H : R.Gauge}
open Layer
variable {j k : ℕ}
namespace Walk
variable (F : H.Walk (Stop.reflect X H.r))

def Agrees (i : Vec q) (δ e l : ℝ) (W : ℝ → Vec d) (Y : ℝ → Vec n) :=
  ∀ t ∈ Icc 0 (l/e),
    W ((D i).a+e*t) = F.W i δ e t ∧ Y ((D i).a+e*t) = F.Y i δ e t

theorem Agrees.read {F : H.Walk (Stop.reflect X H.r)} (ha : F.Agrees i δ e l W Y)
    (he : 0 < e) (hx : x ∈ Icc (D i).a ((D i).a+l)) :
    W x = F.W i δ e ((x-(D i).a)/e) ∧ Y x = F.Y i δ e ((x-(D i).a)/e) := by
  have hh := ha _ (Short.invert he hx)
  rwa [mul_div_cancel₀ _ he.ne',add_sub_cancel] at hh

theorem Agrees.entrance {F : H.Walk (Stop.reflect X H.r)} (ha : F.Agrees i δ e l W Y)
    (he : 0 < e) (hl : 0 < l) (hy : Enters (F.Y i δ e) 0 δ)
    (hh : ∀ t > 0, ‖F.Y i δ e t‖ < δ) :
    Enters Y (D i).a δ ∧ Inside Y δ (D i).a ((D i).a+l) := by
  obtain ⟨hy,z,hz,hm⟩ := hy
  have hw := (ha _ (left_mem_Icc.mpr (div_pos hl he).le)).2
  rw [mul_zero,add_zero] at hw
  refine ⟨⟨by rw [hw,hy],(D i).a + min l (e*z),
    lt_add_of_pos_right _ (lt_min hl (mul_pos he hz)),?_⟩,?_⟩
  · have hs (x) (hx : x ∈ Icc (D i).a ((D i).a + min l (e*z))) :
        x ∈ Icc (D i).a ((D i).a + l) ∧ (x-(D i).a)/e ∈ Icc 0 z := by
      refine ⟨⟨hx.1,hx.2.trans (add_le_add le_rfl (min_le_left _ _))⟩,
        div_nonneg (sub_nonneg.mpr hx.1) he.le,(div_le_iff₀ he).mpr ?_⟩
      linarith only [hx.2,min_le_right l (e*z)]
    intro x hx t ht hxt
    dsimp only
    rw [(ha.read he (hs x hx).1).2,(ha.read he (hs t ht).1).2]
    exact hm (hs x hx).2 (hs t ht).2 (div_lt_div_of_pos_right (by linarith) he)
  intro x hx
  rw [(ha.read he (Ioc_subset_Icc_self hx)).2]
  exact hh _ (div_pos (sub_pos.mpr hx.1) he)

theorem Agrees.tracking {F : H.Walk (Stop.reflect X H.r)} (ha : F.Agrees i δ e l W Y)
    (hi : i ∈ K) (hδ : H.Tiny δ) (hx : Stop X H.r) (he : e ∈ Icc 0 H.r)
    (ht : t ∈ Icc 0 (l/e)) :
    ‖W ((D i).a+e*t) - (D i).star X δ e‖ ≤ e*H.r * Real.exp (-H.μ*t) := by
  rw [(ha _ ht).1]
  exact F.on_stop hi hδ hx he ht.1

end Walk
end Gauge
end Plant
end Passage
end ReturnLaws
