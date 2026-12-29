module

public import Statement
public import Proofs.PassageSites

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws


/-! ## A common region of positive physical speed -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t a b e δ ρ γ C L : ℝ} {w : Vec d} {y : Vec n}

abbrev Domain (q n d : ℕ) := Vec q × ℝ × Vec d × Vec n × ℝ
def joint (D : Vec q → Passage n d m) (z : Domain q n d) :=
  ((D z.1).g z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
   (D z.1).H z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2,
   (D z.1).Q z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

structure Region (K : Set (Vec q)) (D : Vec q → Passage n d m) where
  U : Set (Domain q n d)
  opened : IsOpen U
  covers : ∀ i ∈ K, ∀ x ∈ Icc (D i).a (D i).v, (i,x,(D i).z₀ x,0,0) ∈ U
  cd : ContDiffOn ℝ ∞ (joint D) U
  speed : ∀ z ∈ U, 0 < (joint D z).1
  zero : ∀ i ∈ K, ∀ x w e, 0 ≤ e → (i,x,w,0,e) ∈ U → (D i).Q x w 0 e = 0

theorem Fields.region (h : Fields K D) : Nonempty (Region K D) := by
  obtain ⟨U,ho,hk,hf,hz⟩ := h
  change ContDiffOn ℝ ∞ (joint D) U at hf
  exact ⟨⟨U ∩ (fun z => (joint D z).1) ⁻¹' Ioi 0,
    hf.continuousOn.fst.isOpen_inter_preimage ho isOpen_Ioi,
    fun i hi x hx => ⟨hk _ hi _ hx,(hz i hi x _ _ _ le_rfl (hk _ hi _ hx)).1⟩,
    hf.mono inter_subset_left,fun _ hu => hu.2,
    fun _ hi _ _ _ he hu => (hz _ hi _ _ _ _ he hu.1).2 rfl⟩⟩

abbrev SlowPoint (q d : ℕ) := (Vec q × ℝ) × ℝ × Vec d
def slow (D : Vec q → Passage n d m) (p : Vec q × ℝ) (t : ℝ) (z : Vec d) :=
  (D p.1).reduced t z p.2
def foot (n : ℕ) (z : SlowPoint q d) : Domain q n d :=
  (z.1.1,z.2.1,z.2.2,0,z.1.2)
def onAxis (D : Vec q → Passage n d m) (z : Vec q × ℝ) : SlowPoint q d :=
  ((z.1,0),z.2,(D z.1).z₀ z.2)

structure Atlas (K : Set (Vec q)) (D : Vec q → Passage n d m) extends Region K D where
  flow : Flow.Solver (slow D)
  good : ∀ z ∈ flow.U, foot n z ∈ U

theorem Region.atlas (R : Region K D) {V : Set (SlowPoint q d)} (hk : IsCompact V)
    (hs : MapsTo (foot n) V R.U) :
    ∃ F : Atlas K D, V ⊆ F.flow.U := by
  have hf : ContDiff ℝ ∞ (foot (q := q) (d := d) n) := by unfold foot; fun_prop
  have ho := R.opened.preimage hf.continuous
  have hd := R.cd.comp hf.contDiffOn (mapsTo_preimage (foot n) R.U)
  have h₁ : SmoothNear (fun z : SlowPoint q d => slow D z.1 z.2.1 z.2.2) V := by
    refine ⟨_,ho,hs,?_⟩
    exact (hd.fst.inv (fun z hz => (R.speed _ hz).ne')).smul hd.snd.fst
  obtain ⟨S,hS⟩ := Flow.solver hk h₁
  obtain ⟨T,hT⟩ := S.restrict _ ho
  refine ⟨⟨R,T,fun z hz => ?_⟩,?_⟩
  · rw [hT] at hz
    exact hz.2
  rw [hT]
  exact subset_inter hS hs

namespace Atlas
variable (F : Atlas K D)

def ready (i : Vec q) (x : ℝ) (w : Vec d) (e : ℝ) : Prop :=
  F.flow.Valid (i,e) (D i).a w x

def path (i : Vec q) (w : Vec d) (e : ℝ) :=
  F.flow.run (i,e) (D i).a w

theorem follows (h : Base K D γ) (hi : i ∈ K)
    (hf : ∀ t ∈ Icc (D i).a (D i).v, onAxis D (i,t) ∈ F.flow.U) :
    F.ready i (D i).v (D i).w₀ 0 := by
  have ha := h.entry _ hi
  apply F.flow.valid_of_solution ha.init
  · intro t ht
    rw [uIcc_of_le ha.order.le] at ht
    exact ha.orbit ht
  intro t ht
  rw [uIcc_of_le ha.order.le] at ht
  exact hf _ ht

variable {F}

theorem ready.mono (h : F.ready i x w e) (ht : t ∈ uIcc (D i).a x) :
    F.ready i t w e := Flow.Solver.Valid.mono h ht

theorem ready.region (h : F.ready i x w e) :
    (i,x,F.path i w e x,0,e) ∈ F.U := F.good _ (h x right_mem_uIcc)

theorem ready.match_axis (h : F.ready i (D i).v (D i).w₀ 0) (ha : (D i).EntrySide γ)
    (hx : x ∈ Icc (D i).a (D i).v) : (D i).z₀ x = F.path i (D i).w₀ 0 x :=
  Flow.Solver.Valid.identify h ha.init (fun t ht => ha.orbit (by rwa [uIcc_of_le ha.order.le] at ht))
    (Icc_subset_uIcc hx)

end Atlas
end Passage
end ReturnLaws
