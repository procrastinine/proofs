module

public import Squeezing.MixedClock

@[expose] public section

/-!
# Sharp squeezing on growing cubic samples

The same limit holds along every sequence of cubic side lengths on
which the cyclic return moves the observed displacement coordinate.
The exchange and the physical velocity can vary from sample to sample.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Filter
open scoped Topology

def Asymptotics {N : ℕ → ℕ} (ρ : (k : ℕ) → Op (N k)) (p a : ℝ) : Prop :=
  Tendsto (fun k => 2*mean (ρ k) (jx (N k))/(N k:ℝ)) atTop (𝓝 p) ∧
  Tendsto (fun k => (N k:ℝ)^(2/3:ℝ)*cost (ρ k)) atTop (𝓝 (coefficient p a)) ∧
  ∀ᶠ k in atTop,
    p*(N k:ℝ)/4 ≤ mean (ρ k) (jx (N k)) ∧
    Witness (ρ k) (2*coefficient p a/(N k:ℝ)^(2/3:ℝ)) ∧
    ∀ q, Witness (ρ k) q → (coefficient p a/2)/(N k:ℝ)^(2/3:ℝ) < q

theorem iid {a p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) :
    Asymptotics (N:=id) (fun n => state n p (a/(n:ℝ)^(2/3:ℝ))) p a := by
  refine ⟨?_,?_,?_⟩
  · apply (tendsto_add_atTop_iff_nat 2).mp
    simpa only [Nat.cast_add,Nat.cast_ofNat,id_eq,twistAngle,OAT.particles] using!
      polarization_limit hp hp' a
  · apply (tendsto_add_atTop_iff_nat 2).mp
    simpa only [Nat.cast_add,Nat.cast_ofNat,id_eq,twistAngle,OAT.particles] using! sharp hp hp' ha
  · rw [←map_add_atTop_eq_nat 2,eventually_map]
    simpa only [Nat.cast_add,Nat.cast_ofNat,id_eq,twistAngle,OAT.particles] using!
      scalable hp hp' ha

theorem of_iid {N : ℕ → ℕ} {ρ : (k : ℕ) → Op (N k)} {a p : ℝ}
    (hn : Tendsto N atTop atTop) (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a)
    (he : ∀ᶠ k in atTop, ρ k = state (N k) p (a/(N k:ℝ)^(2/3:ℝ))) :
    Asymptotics ρ p a := by
  obtain ⟨hx,hq,hw⟩ := iid hp hp' ha
  refine ⟨(hx.comp hn).congr' ?_,(hq.comp hn).congr' ?_,?_⟩
  · filter_upwards [he] with k hk
    rw [hk]
    rfl
  · filter_upwards [he] with k hk
    rw [hk]
    rfl
  · filter_upwards [he,hn.eventually hw] with k hk hkw
    rw [hk]
    exact hkw

namespace Clock

variable {L : ℕ → ℕ} {h : ℕ} {v : ℕ → ℝ} {g : ℝ} {K : (k : ℕ) → Op (L k^3)}

theorem volumes (hL : Tendsto L atTop atTop) :
    Tendsto (fun k => L k^3) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_self_pow (by norm_num) _) hL

theorem sharp (hL : Tendsto L atTop atTop) (hv : ∀ k, 0 < v k)
    (hm : ∀ᶠ k in atTop, ¬3∣h*L k) (hh : 0 < h) (hg : g ≠ 0)
    (hK : ∀ k, (K k).toLinearMap.IsSymmetric)
    (hx : ∀ k, Commute (K k) (jx (L k^3))) (hz : ∀ k, Commute (K k) (jz (L k^3))) :
    Asymptotics (N:=fun k => L k^3)
      (fun k => density h (L k) g (physical (K k) h (v k) g))
      (Real.exp (-g^2/2)) (prefactor h g) := by
  apply of_iid (volumes hL) (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (by linarith only [sq_nonneg g])) (by unfold prefactor; positivity)
  exact hm.mono fun k hk => spin (hv k) hk (hK k) (hx k) (hz k) g

theorem sharp_signs (hL : Tendsto L atTop atTop) (hv : ∀ k, 0 < v k)
    (hm : ∀ᶠ k in atTop, ¬3∣h*L k) (hh : 0 < h) (hg : g ≠ 0)
    (hK : ∀ k, (K k).toLinearMap.IsSymmetric)
    (hx : ∀ k, Commute (K k) (jx (L k^3))) (hz : ∀ k, Commute (K k) (jz (L k^3)))
    {θ : ℝ} (hθ : Real.cos θ ≠ 0) :
    Asymptotics (N:=fun k => L k^3)
      (fun k => withSigns (density h (L k) g) (physical (K k) h (v k) g) θ (-θ))
      (Real.exp (-g^2/2)*Real.cos θ^2) (prefactor h g) := by
  have hp : Real.exp (-g^2/2) * Real.cos θ^2 ≤ 1 := by
    have h := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ) (n:=2)
    rw [sq_abs] at h
    exact (mul_le_of_le_one_right (Real.exp_pos _).le h).trans
      (Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg g]))
  apply of_iid (volumes hL) (by positivity) hp (by unfold prefactor; positivity)
  exact hm.mono fun k hk => spin_signs (hv k) hk (hK k) (hx k) (hz k) g θ

end Clock
end Squeezing.Mixed
