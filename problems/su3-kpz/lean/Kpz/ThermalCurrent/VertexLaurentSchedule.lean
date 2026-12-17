import Kpz.ThermalCurrent.VertexLaurentRaw
import Kpz.ThermalCurrent.VertexLaurentLag

/-!
# A finite schedule of geometrically separated blocks
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


def Ratio (R : ℕ) (A B : List (Slot T α)) :=
  ∀ i ∈ A, ∀ j ∈ B, R*i.level ≤ j.level

variable {L : List (List (Slot T α))} {K R : ℕ}

structure Schedule (R K : ℕ) (L : List (List (Slot T α))) : Prop where
  separated : Separated L.flatten
  width : ∀ B ∈ L, B.length = K
  single : ∀ B ∈ L, ∃ t, 1 ≤ t ∧ AtLevel B t
  growth : L.Pairwise (Ratio R)

namespace Schedule

lemma last (h : Schedule R K (L++[B])) :
    Schedule R K L ∧ Separated (L.flatten++B) ∧ Ratio R L.flatten B := by
  have hs := h.separated
  rw [List.flatten_append,List.flatten_singleton] at hs
  obtain ⟨ha,_,hc⟩ := List.pairwise_append.mp h.growth
  refine ⟨⟨(separated_iff.mp hs).1,fun b hb => h.width b (List.mem_append_left _ hb),
    fun b hb => h.single b (List.mem_append_left _ hb),ha⟩,hs,?_⟩
  intro i hi j hj
  obtain ⟨D,hD,hi⟩ := List.mem_flatten.mp hi
  exact hc D hD B (by simp) i hi j hj

lemma positive (h : Schedule R K L) : Higher L.flatten 0 := by
  intro i hi
  obtain ⟨B,hB,hi⟩ := List.mem_flatten.mp hi
  obtain ⟨t,ht,hb⟩ := h.single B hB
  rw [hb i hi]
  exact ht

lemma size (h : Schedule R K L) : L.flatten.length = L.length * K := by
  have hh := h.width
  clear h
  induction L with
  | nil => simp
  | cons B L ih =>
    rw [List.flatten_cons,List.length_append,hh B (by simp),
      ih (fun b hb => hh b (List.mem_cons_of_mem _ hb)),List.length_cons,add_mul,one_mul,add_comm]

lemma below (h : Schedule R K L) (hR : 1 < R) (hr : Ratio R L.flatten B) :
    Below L.flatten B := by
  intro i hi j hj
  have hp := h.positive i hi
  exact lt_of_lt_of_le ((one_mul i.level).symm.trans_lt
    (Nat.mul_lt_mul_of_pos_right hR hp)) (hr i hi j hj)

lemma ordered (h : Schedule R K L) (hR : 1 < R) : Ordered L := by
  induction L using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton L B ih =>
    obtain ⟨h',_,hr⟩ := h.last
    exact ordered_last.mpr ⟨ih h',h'.below hR hr⟩

lemma ratio_mass (h : Schedule R K L) (hR : 0 < R)
    (ht : 1 ≤ t) (hs : ∀ i ∈ L.flatten, R*i.level ≤ t) :
    mass (labels L.flatten) t ≤ L.length * (K:ℝ) / (R:ℝ)^2 := by
  let Z := labels L.flatten
  have hh : ∀ s ∈ Z, ((s:ℝ)/t)^2 ≤ ((R:ℝ)⁻¹)^2 := by
    intro s hZ
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hZ
    have hg : (R:ℝ)*i.level ≤ t := by exact_mod_cast hs i hi
    have ht' : 0 < (t:ℝ) := by positivity
    apply pow_le_pow_left₀ (by positivity)
    rw [←one_div,div_le_div_iff₀ ht' (by positivity),one_mul,mul_comm]
    exact hg
  have hs' : Z.length = L.length*K := by rw [show Z = labels L.flatten from rfl,
    labels,List.length_map,h.size]
  rw [Network.mass_map]
  calc
    _ ≤ ((Z.map fun _ => ((R:ℝ)⁻¹)^2)).sum := List.sum_le_sum hh
    _ = _ := by rw [List.map_const',List.sum_replicate,nsmul_eq_mul,hs',Nat.cast_mul,
      inv_pow,div_eq_mul_inv]

lemma mixture (h : Schedule R K L) (hR : 1 < R) (hK : 0 < K) (W : Network T)
    (X : Mat (Cfg d m)) : W.Mixture L.flatten X (W.raw X L) := by
  induction L using List.reverseRecOn with
  | nil => exact Network.Mixture.empty
  | append_singleton L B ih =>
    obtain ⟨h',hs,hr⟩ := h.last
    have hb := h'.below hR hr
    rw [List.flatten_append,List.flatten_singleton,W.raw_last _ hs (h'.ordered hR) hb]
    exact (ih h').layer hs (fun j hj i hi => hb i hi j hj)
      (by rw [h.width B (by simp)]; exact hK)

lemma lag [Nonempty α] {W : Network T} {X : Mat (Cfg d m)}
    {p : ℕ} {C q e : ℝ} (h : Schedule R K (L++[B])) (hR : 1 < R) (hK : 0 < K)
    (hd : W.ReadBound X p C q) (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (he : 0 < e) (he' : e ≤ 1) (hm : L.length * (K:ℝ) / (R:ℝ)^2 ≤ e^2)
    (l : ℕ) :
    normalizedHS (W.raw X (L++[B])) ^ 2 ≤
      ((2*l+1:ℕ):ℝ)/K * normalizedHS (W.raw X L)^2 +
        normalizedHS X * (C * (q^l + e^p)) := by
  obtain ⟨h',hs,hr⟩ := h.last
  have hb := h'.below hR hr
  obtain ⟨t,ht,hb'⟩ := h.single B (by simp)
  have hk := h.width B (by simp)
  have h₀ : 0 < B.length := by omega
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil B (List.ne_nil_of_length_pos h₀)
  have h₁ : Lower L.flatten t := fun i hi => (hb i hi j hj).trans_eq (hb' j hj)
  have h₂ := h'.ratio_mass (by omega) ht
    (fun i hi => (hr i hi j hj).trans_eq (hb' j hj))
  have hv := (h'.mixture hR hK W X).variance hd hC hq hq' hs h'.positive h₁ hb' h₀ ht
    he he' (h₂.trans hm) l
  rw [W.raw_last _ hs (h'.ordered hR) hb]
  rwa [hk] at hv

end Schedule
end Laurent
end Kpz.ThermalCurrent
