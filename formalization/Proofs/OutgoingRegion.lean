module

public import Statement
public import Proofs.OutgoingQuadratic
public import Proofs.OutgoingSmooth

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ReturnLaws

/-! ## Uniform neighborhoods of incoming terminal lines with both orientations -/

set_option synthInstance.maxHeartbeats 180000
namespace Passage
open Metric Lyapunov
variable {q n d m : ℕ} {P : Passage n d m} {K : Set (Vec q)} {D : Vec q → Passage n d m}
    {i : Vec q} {x t s a b e δ ρ γ C L r η σ M β ν ξ : ℝ} {w : Vec d} {y : Vec n}
    {X : ℝ → ℝ}
namespace Plant
variable (R : Plant K D γ ρ)
open Outgoing
variable {p : Site q d} {v w' : Vec n} {z : ℝ}

def terminalSites (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  strip K (fun i => (D i).u) (fun i => (D i).v)

theorem terminal_compact (h : Base K D γ) : IsCompact (terminalSites K D) :=
  strip_compact h.compact h.u h.v (fun i hi => (h.entry i hi).uv)

def pins (K : Set (Vec q)) (D : Vec q → Passage n d m) :=
  (fun z : (Vec q × ℝ) × Vec n => pin D z.1.1 z.1.2 z.2) ''
    (terminalSites K D ×ˢ sphere 0 1)

def axis (D : Vec q → Passage n d m) (i : Vec q) (x : ℝ) := pin D i x ((D i).r x)

theorem axis_mem (hi : i ∈ K) (ha : (D i).Admissible γ)
    (hx : x ∈ Icc (D i).u (D i).v) : axis D i x ∈ pins K D :=
  ⟨((i,x),(D i).r x),⟨⟨hi,hx⟩,mem_sphere_zero_iff_norm.mpr (ha.spectral hx).2.2⟩,rfl⟩

theorem pins_compact (h : Base K D γ) (ha : ∀ i ∈ K, (D i).Admissible γ) :
    IsCompact (pins K D) := by
  let S := terminalSites K D ×ˢ sphere (0:Vec n) 1
  have hi : MapsTo (fun z : (Vec q × ℝ) × Vec n => z.1.1) S K := fun _ hz => hz.1.1
  have hj : MapsTo Prod.fst S (sites K D) :=
    fun _ hz => ⟨hz.1.1,((h.entry _ hz.1.1).finish hz.1.2).1⟩
  have hl := (h.lam_cont.comp continuousOn_fst hj).inv₀
    (fun _ hz => ((ha _ hz.1.1).lam_pos hz.1.2).ne')
  have hw := h.w₀.comp continuousOn_fst.fst hi
  have he := h.entry_cont.comp continuousOn_fst.fst hi
  apply ((terminal_compact h).prod (isCompact_sphere (0:Vec n) 1)).image_of_continuousOn
  exact (((continuousOn_fst.fst.prodMk he).prodMk (continuousOn_fst.snd.prodMk
    continuousOn_const)).prodMk hw).prodMk (hl.prodMk continuousOn_snd)

theorem pin_unit {a : Launch q n d} (h : a ∈ pins K D) : ‖a.2.2‖ = 1 := by
  obtain ⟨⟨⟨i,x⟩,v⟩,⟨_,hv⟩,rfl⟩ := h
  exact mem_sphere_zero_iff_norm.mp hv

theorem pin_stable (ha : ∀ i ∈ K, (D i).Admissible γ) {a : Launch q n d}
    (h : a ∈ pins K D) : Below (R.mechanism.B a) 0 := by
  obtain ⟨⟨⟨i,x⟩,v⟩,⟨⟨hi,hx⟩,_⟩,rfl⟩ := h
  exact R.mechanism_stable hi (ha _ hi) hx v

variable {a : Launch q n d} {u : Launch q n d × ℝ}

def direction (u : Launch q n d × ℝ) := u.1.2.2 + u.2 • R.mechanism.b u

def beam (u : Launch q n d × ℝ) := u.2 • R.direction u

def radial (u : Launch q n d × ℝ) := u.2 * ‖R.direction u‖

theorem direction_zero (a : Launch q n d) : R.direction (a,0) = a.2.2 := by simp [direction]

theorem radial_zero (a : Launch q n d) : R.radial (a,0) = 0 := by simp [radial]

theorem beam_zero (a : Launch q n d) : R.beam (a,0) = 0 := by simp [beam]

theorem beam_norm (u : Launch q n d × ℝ) : ‖R.beam u‖ = |R.radial u| := by
  simp [beam,radial,norm_smul,abs_mul]

theorem direction_cd (h : R.mechanism.Valid u) : ContDiffAt ℝ ∞ R.direction u :=
  contDiffAt_fst.snd.snd.add (contDiffAt_snd.smul h.1)

theorem beam_cd (h : R.mechanism.Valid u) : ContDiffAt ℝ ∞ R.beam u :=
  contDiffAt_snd.smul (R.direction_cd h)

theorem radial_cd (h : R.mechanism.Valid u) (hu : 0 < ‖R.direction u‖) :
    ContDiffAt ℝ ∞ R.radial u :=
  contDiffAt_snd.mul ((R.direction_cd h).norm ℝ (norm_pos_iff.mp hu))

def slope (u : Launch q n d × ℝ) := deriv (fun t => R.radial (u.1,t)) u.2

theorem slope_cd (h : ContDiffAt ℝ ∞ R.radial u) : ContDiffAt ℝ ∞ R.slope u := by
  apply partial_smooth (f := fun x : Launch q n d × ℝ => fun t => R.radial (x.1,t))
    (g := Prod.snd) _ contDiffAt_snd
  exact h.comp (u,u.2) (f := fun q : (Launch q n d × ℝ) × ℝ => (q.1.1,q.2)) (by fun_prop)

theorem slope_zero (h : R.mechanism.Valid (a,0)) (hu : ‖a.2.2‖ = 1) : R.slope (a,0) = 1 := by
  have hh := ((R.direction_cd h).norm ℝ (norm_pos_iff.mp
    (by rw [R.direction_zero,hu]; norm_num))).comp 0 (f := fun t => (a,t)) (by fun_prop)
  have hd := (hasDerivAt_id' (0:ℝ)).mul (hh.differentiableAt (by simp)).hasDerivAt
  simpa only [slope,radial,Function.comp_def,one_mul,zero_mul,add_zero,R.direction_zero,hu]
    using! hd.deriv

structure Regular (R : Plant K D γ ρ) (u : Launch q n d × ℝ) : Prop where
  valid : R.mechanism.Valid u
  low : 1/2 < ‖R.direction u‖
  high : ‖R.direction u‖ < 2
  rising : 1/2 < R.slope u
  small : ‖R.beam u‖ < ρ

theorem regular_near (ha : ∀ i ∈ K, (D i).Admissible γ) (h : a ∈ pins K D) :
    ∀ᶠ u in 𝓝 (a,(0:ℝ)), R.Regular u := by
  have hm := R.mechanism.near (R.pin_stable ha h)
  have hv := hm.self_of_nhds
  have hu := pin_unit h
  have he : ‖R.direction (a,0)‖ = 1 := by rw [R.direction_zero,hu]
  have hc := (R.direction_cd hv).continuousAt.norm
  have hd := (R.slope_cd (R.radial_cd hv (by rw [he]; norm_num))).continuousAt
  have hb := (R.beam_cd hv).continuousAt.norm
  filter_upwards [hm,hc.eventually (lt_mem_nhds
      (by rw [he]; norm_num : 1/2 < ‖R.direction (a,0)‖)),
    hc.eventually (gt_mem_nhds (by rw [he]; norm_num : ‖R.direction (a,0)‖ < 2)),
    hd.eventually (lt_mem_nhds (by rw [R.slope_zero hv hu]; norm_num : 1/2 < R.slope (a,0))),
    hb.eventually (gt_mem_nhds (by rw [R.beam_zero,norm_zero]; exact R.radius :
      ‖R.beam (a,0)‖ < ρ))] with u h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

structure Region (R : Plant K D γ ρ) (r : ℝ) : Prop where
  pos : 0 < r
  width : r ≤ 1
  side : ∀ i ∈ K, (D i).Admissible γ
  good : ∀ a ∈ pins K D, ∀ t : ℝ, |t| ≤ r → R.Regular (a,t)

theorem region (ha : ∀ i ∈ K, (D i).Admissible γ) : ∃ r, R.Region r := by
  obtain ⟨r,hr,hh⟩ := compact_radius (E := ℝ) (P := fun a t => R.Regular (a,t))
    (pins_compact R.base ha) (fun a h => (R.regular_near ha h).filter_mono nhdsWithin_le_nhds)
  exact ⟨min r 1,lt_min hr one_pos,min_le_right _ _,ha,fun a h t ht =>
    hh _ h _ ((Real.norm_eq_abs _).trans_le (ht.trans (min_le_left _ _)))⟩

end Plant
end Passage
end ReturnLaws
