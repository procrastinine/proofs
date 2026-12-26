import Kpz.ThermalCorrected.LastField

/-!
# Boundary terms in a Gibbs correlation

A perturbation of the energy that defines the Gibbs state need not be the
same as the perturbation that generates the time evolution. Both disappear
from a pair of bulk observables as the right endpoint recedes.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {p q : One d} {k : ℝ} {H D W : M ι}


theorem separate_bound (θ η : Bond d) {a b : One d} (ha : aᴴ = a) (hb : bᴴ = b)
    (J : Two d) (ht : 0 ≤ t) :
    ∃ (C ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ r : ℕ in atTop, ∀ n (i j : Fin (edges n)),
      Inside n r i → Inside n r j →
      let H := chainH η n + loc (Fin.last (edges n)) a
      let K := chainH θ n + loc (Fin.last (edges n)) b
      ‖gibbs K 1 (place i J*evo H t (place j J)) -
          gibbs (chainH θ n) 1 (place i J*evo (chainH η n) t (place j J))‖ ≤ C*ρ^r := by
  obtain ⟨L⟩ := buffer_exists (one_le_correctionBound θ (1/2))
  let v := 1 + 4*‖η.h‖ + 2*‖a‖
  have hv : 0 < v := by unfold v; positivity
  let ρ := max (3/4:ℝ) L.q⁻¹
  refine ⟨(3 + boundaryPrice L ‖b‖)*‖toCfg J‖^2,ρ,lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (inv_lt_one_of_one_lt₀ L.rate),?_⟩
  filter_upwards [eventually_ge_atTop ⌈speedFor v*t⌉₊] with r hr n i j hi hj
  have he := pair_separate (η:=η) L (lastField_perturbation hb (edges n))
    (lastField_perturbation ha (edges n)) J hi hj hv
    (by unfold v; linarith [norm_nonneg a]) (by unfold v; linarith [norm_nonneg η.h]) ht
    (le_max_left _ _) (le_max_right _ _) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hr))
  rw [free,free,lastField,lastField,← map_add,← map_add,← evo_hom,← map_mul,gibbs_hom] at he
  exact he

omit [Nonempty ι] in
lemma real_reverse {X Y : M ι} (hH : Hᴴ = H) (hD : Dᴴ = D) (hc : Commute D H)
    (hX : Xᴴ = X) (hY : Yᴴ = Y) (t : ℝ) :
    (gibbs D 1 (X * evo H t Y)).re = (gibbs D 1 (Y * evo H (-t) X)).re := by
  have he := gibbs_star D (evo H (-t) X * Y) 1 hD
  rw [conjTranspose_mul,hY,evo_conjTranspose hH,hX] at he
  rw [← gibbs_evo H (X*evo H t Y) 1 hc (-t),evo_mul,evo_evo,neg_add_cancel,evo_zero_time,
    ← he,Complex.conj_re]

def endSignal (θ η : Bond d) (a b : One d) (J : Two d) (t : ℝ)
    (i j : ∀ n, Fin (edges n)) (n : ℕ) : ℝ :=
  let H := chainH η n + loc (Fin.last (edges n)) a
  let K := chainH θ n + loc (Fin.last (edges n)) b
  (gibbs K 1 (place (i n) J * evo H t (place (j n) J))).re

def deep (i : ∀ n, Fin (edges n)) : Prop := ∀ r, ∀ᶠ n in atTop, Inside n r (i n)

theorem deep_middle : deep middle := by
  intro r
  filter_upwards [eventually_ge_atTop (4*r+4)] with n hn
  unfold Inside middle edges
  simp only
  omega

theorem endSignal_limit (θ η : Bond d) {a b : One d} (ha : aᴴ = a) (hb : bᴴ = b)
    (J : Two d) (ht : 0 ≤ t) {i j : ∀ n, Fin (edges n)} (hi : deep i) (hj : deep j) :
    Tendsto (fun n => endSignal θ η a b J t i j n -
      endSignal θ η 0 0 J t i j n) atTop (𝓝 0) := by
  obtain ⟨C,ρ,hρ,h₁,h⟩ := separate_bound θ η ha hb J ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h₁).const_mul C
  rw [mul_zero] at hl
  obtain ⟨r,hr,hεr⟩ := (h.and (hl.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hi r,hj r] with n h₁ h₂
  simp only [dist_zero_right,endSignal,loc_zero,add_zero,← Complex.sub_re,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_lt ((hr n _ _ h₁ h₂).trans_lt hεr)

theorem endSignal_reverse {θ : Bond d} {a b : One d} (ha : aᴴ = a) (hb : bᴴ = b)
    (hc : ∀ n, Commute (chainH θ n + loc (Fin.last (edges n)) b)
        (chainH η n + loc (Fin.last (edges n)) a))
    {J : Two d} (hJ : Jᴴ = J) (t : ℝ) (i j : ∀ n, Fin (edges n)) (n : ℕ) :
    endSignal θ η a b J t i j n = endSignal θ η a b J (-t) j i n := by
  refine real_reverse ?_ ?_ (hc n) ?_ ?_ t
  all_goals simp only [conjTranspose_add,chain_Hermitian,conjTranspose_loc,ha,hb,place_star,hJ]

theorem endSignal_difference {θ : Bond d} {a b a' b' : One d}
    (ha : aᴴ = a) (hb : bᴴ = b) (ha' : a'ᴴ = a') (hb' : b'ᴴ = b')
    (hc : ∀ n, Commute (chainH θ n + loc (Fin.last (edges n)) b)
        (chainH η n + loc (Fin.last (edges n)) a))
    (hc' : ∀ n, Commute (chainH θ n + loc (Fin.last (edges n)) b')
        (chainH η n + loc (Fin.last (edges n)) a'))
    {J : Two d} (hJ : Jᴴ = J) (t : ℝ)
    {i j : ∀ n, Fin (edges n)} (hi : deep i) (hj : deep j) :
    Tendsto (fun n => endSignal θ η a b J t i j n - endSignal θ η a' b' J t i j n)
      atTop (𝓝 0) := by
  have aux {s : ℝ} (hs : 0 ≤ s) {k l : ∀ n, Fin (edges n)} (hk : deep k) (hl : deep l) :
      Tendsto (fun n => endSignal θ η a b J s k l n - endSignal θ η a' b' J s k l n)
        atTop (𝓝 0) := by
    simpa only [sub_zero,sub_sub_sub_cancel_right] using
      (endSignal_limit θ η ha hb J hs hk hl).sub (endSignal_limit θ η ha' hb' J hs hk hl)
  rcases le_total 0 t with h|h
  · exact aux h hi hj
  · simp only [endSignal_reverse ha hb hc hJ t,endSignal_reverse ha' hb' hc' hJ t]
    exact aux (neg_nonneg.mpr h) hj hi

def bulkSite (x : ℤ) (n : ℕ) : Fin (edges n) :=
  ⟨min ((n+1:ℤ)+x).toNat (edges n-1),by unfold edges; omega⟩

theorem deep_bulkSite (x : ℤ) : deep (bulkSite x) := by
  intro r
  filter_upwards [eventually_ge_atTop (4*r+4+x.natAbs)] with n hn
  unfold Inside bulkSite edges
  simp only
  omega

theorem inBox_bulkSite (q : One d) (x : ℤ) :
    ∀ᶠ n in atTop, inBox n 0 (translate x (spinDensity q)) = loc (bulkSite x n).castSucc q := by
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  obtain ⟨j,hj,hX⟩ := inBox_spin_at q x n hn
  simp only [offset,middle,Fin.val_castSucc] at hj
  have he : j = (bulkSite x n).castSucc := by
    apply Fin.ext
    simp only [bulkSite,Fin.val_castSucc,edges]
    omega
  exact he ▸ hX

end Kpz.ThermalTransport.FiniteRow
