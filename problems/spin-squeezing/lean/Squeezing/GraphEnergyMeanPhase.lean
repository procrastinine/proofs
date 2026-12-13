module

public import Squeezing.GraphEnergyMeanEntropy
public import Squeezing.AuxiliaryBlockWindow

@[expose] public section

/-!
# The scalar variational problem and its response to quadratic perturbations

The spin length m is measured in spin-half units, so the polarization
of the product is 2m. The reduced coupling is u=βJ/2. A strict maximum
on the full interval gives a uniform first-order bound, including at
the transition u=2.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open Layer.Thermal
variable {u m s t L q ε : ℝ}

def Phase (u m : ℝ) := Ordered u m ∨ (0 < u ∧ u ≤ 2 ∧ m=0)

theorem phase_exists (hu : 0 < u) : ∃ m, Phase u m := by
  rcases le_or_gt u 2 with h|h
  · exact ⟨0,Or.inr ⟨hu,h,rfl⟩⟩
  obtain ⟨m,hm⟩ := ordered_exists h
  exact ⟨m,Or.inl hm⟩

theorem zero_strict (hu : 0 < u) (h : u ≤ 2) (hs : 0 < s) :
    pressure u s < pressure u 0 := by
  have hc : Continuous (pressure u) :=
    continuous_iff_continuousAt.mpr fun x => (pressure_derivative u x).continuousAt
  have ha : StrictAntiOn (pressure u) (Set.Ici 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn
    intro x hx
    rw [interior_Ici,Set.mem_Ioi] at hx
    rw [(pressure_derivative u x).deriv]
    exact mul_neg_of_pos_of_neg hu (sub_neg.mpr
      ((AuxiliaryBlock.tanh_lt (mul_pos hu hx)).trans_le (mul_le_mul_of_nonneg_right h hx.le)))
  exact ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs

def Support (u L q : ℝ) :=
  ∀ s ∈ Set.Icc (0:ℝ) (1/2), pressure u s + (L-u)*s^2 ≤ q

namespace Phase
variable (h : Phase u m)
include h

theorem positive : 0 < u := h.elim (fun hu => hu.positive) (fun hu => hu.1)

theorem bounds : 0 ≤ m ∧ m < 1/2 := by
  rcases h with h|⟨_,_,rfl⟩
  · exact ⟨h.radius.le,h.bound⟩
  norm_num

theorem fixed : Real.tanh (u*m) = 2*m := by
  rcases h with h|⟨_,_,rfl⟩
  · exact h.stationary
  simp

theorem ordered_iff : 0 < m ↔ 2 < u := by
  rcases h with h|⟨_,hu,rfl⟩
  · constructor
    · intro hm
      by_contra! hu
      have ht := zero_strict h.positive hu hm
      exact (h.strict le_rfl hm.ne).not_ge ht.le
    exact fun _ => h.radius
  exact iff_of_false (lt_irrefl _) (not_lt.mpr hu)

theorem strict (hs : 0 ≤ s) (he : s ≠ m) : pressure u s < pressure u m := by
  rcases h with h|⟨hp,hu,rfl⟩
  · exact h.strict hs he
  exact zero_strict hp hu (lt_of_le_of_ne hs (Ne.symm he))

theorem maximal (hs : 0 ≤ s) : pressure u s ≤ pressure u m := by
  by_cases he : s=m
  · rw [he]
  exact (h.strict hs he).le

theorem unique (h' : Phase u s) : s=m := by
  by_contra he
  exact (h.strict h'.bounds.1 he).not_ge (h'.maximal h.bounds.1)

theorem supports : Support u u (pressure u m) := by
  intro s hs
  rw [sub_self,zero_mul,add_zero]
  exact h.maximal hs.1

theorem gap (he : 0 < ε) : ∃ δ > 0, ∀ s ∈ Set.Icc (0:ℝ) (1/2),
    ε ≤ |s^2-m^2| → pressure u s + δ ≤ pressure u m := by
  let R := Set.Icc (0:ℝ) (1/2) ∩ {s | ε ≤ |s^2-m^2|}
  have hc : IsCompact R :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  by_cases hr : R.Nonempty
  · have hp : Continuous (pressure u) :=
      continuous_iff_continuousAt.mpr fun x => (pressure_derivative u x).continuousAt
    obtain ⟨s,hs,hm⟩ := hc.exists_isMaxOn hr hp.continuousOn
    have ht : s ≠ m := by
      intro hs'
      have hh : ε ≤ |s^2-m^2| := hs.2
      rw [hs',sub_self,abs_zero] at hh
      exact he.not_ge hh
    refine ⟨_,sub_pos.mpr (h.strict hs.1.1 ht),fun x hx hδ => ?_⟩
    linarith only [show pressure u x ≤ pressure u s from hm ⟨hx,hδ⟩]
  exact ⟨1,one_pos,fun s hs hh => False.elim (hr ⟨s,hs,hh⟩)⟩

theorem perturb (he : 0 < ε) :
    ∃ δ > 0, ∀ t, |t| ≤ δ →
      Support u (u+t) (pressure u m+t*m^2+|t| * ε) := by
  obtain ⟨δ,hδ,hg⟩ := h.gap he
  refine ⟨δ,hδ,fun t ht s hs => ?_⟩
  have hx : t*(s^2-m^2) ≤ |t| * |s^2-m^2| := by rw [←abs_mul]; exact le_abs_self _
  rcases le_total |s^2-m^2| ε with hl|hl
  · linarith only [h.maximal hs.1,hx,mul_le_mul_of_nonneg_left hl (abs_nonneg t)]
  have hu : |s^2-m^2| ≤ 1 := by
    apply abs_le.mpr
    have hm := h.bounds
    constructor <;> nlinarith only [hs.1,hs.2,hm.1,hm.2,sq_nonneg m,sq_nonneg s]
  linarith only [hg s hs hl,hx,ht,mul_le_of_le_one_right (abs_nonneg t) hu,
    mul_nonneg (abs_nonneg t) he.le]

end Phase

variable {N : ℕ} {σ : Op N} {x y z : Mat N}

theorem radii_bound (h : Support u L q) (d : Density σ) :
    (∑ i, sitePressure (u/2) (radius σ i)) - u/2*intensity σ + L/4*intensity σ ≤
      (N:ℝ)*q := by
  have hi (i) :
      sitePressure (u/2) (radius σ i) + (L/4-u/2)*magSq σ i ≤ q := by
    have hx := radius_bounds d i
    have hb := h (radius σ i/2) ⟨by linarith,by linarith⟩
    rw [pressure,show u*(radius σ i/2) = u/2*radius σ i by ring] at hb
    rw [sitePressure,←radius_sq]
    linarith only [hb]
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,←intensity] at hs
  linarith only [hs]

theorem scalar_bound (h : Support u L q) (d : Density σ) :
    d.entropy + L/4*intensity σ ≤ (N:ℝ)*q := by
  linarith only [radii_bound h d,entropy_radii d (u/2)]

theorem classical_bound (h : Support u L q) (d : Density σ)
    (hx : Top x L) (hy : Top y L) (hz : Top z L) :
    d.entropy + classicalValue σ x y z ≤ N*q :=
  (add_le_add_right (classical_le σ hx hy hz) _).trans (scalar_bound h d)

theorem upper_bound {M δ : ℝ} (h : Support u L q) (hM : 0 ≤ M)
    (hx : Local x M) (hy : Local y M) (hz : Local z M)
    (tx : Top x L) (ty : Top y L) (tz : Top z L) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Capped (V x y z) (N*q + error N (3*M/2) δ (sizeSq x y z)) :=
  local_reduction hx hy hz hM hδ hδ' fun _ d => classical_bound h d tx ty tz

end Squeezing.GraphEnergy.MeanField
