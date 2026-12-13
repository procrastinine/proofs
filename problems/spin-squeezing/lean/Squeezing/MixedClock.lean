module

public import Squeezing.MixedFieldPermutation
public import Squeezing.MixedSignsChannel

@[expose] public section

/-!
# A cyclic return at the traversal time of a cube

For $N=L^3$ spins, a clock making $hL$ cycles at speed $v$ takes
time $2\pi hL/v$. A permutation of the three displacement coordinates
by $hL$ positions then changes the observed row whenever $3\nmid hL$.
At this return, the twist angle is independent of $v$.
-/

noncomputable section
namespace Squeezing.Mixed.Clock

open ChainOperators

def time (h L : ℕ) (v : ℝ) := 2*Real.pi*h*L/v

def strength (N : ℕ) (v g : ℝ) := v*g^2/(6*N)

def prefactor (h : ℕ) (g : ℝ) := Real.pi*h*g^2/3

def cycle (m : ℕ) : Equiv.Perm (Fin 3) := Equiv.addRight (⟨m%3,by omega⟩ : Fin 3)

theorem moved {m : ℕ} (hm : ¬3∣m) : (0 : Fin 3) ≠ cycle m 0 := by
  change (0 : Fin 3) ≠ 0 + ⟨m%3,by omega⟩
  rw [zero_add]
  intro he
  exact hm (Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val he.symm))

theorem angle {v : ℝ} (hv : 0 < v) (h L : ℕ) (g : ℝ) :
    time h L v * strength (L^3) v g = prefactor h g / ((L^3:ℕ):ℝ)^(2/3:ℝ) := by
  rw [time,strength,prefactor,Nat.cast_pow,←Real.rpow_natCast_mul (Nat.cast_nonneg L)]
  norm_num
  by_cases hl : L = 0
  · simp [hl]
  · field_simp
    ring

variable {L h : ℕ} {v : ℝ} {K : Op (L^3)}

def physical (K : Op (L^3)) (h : ℕ) (v g : ℝ) :=
  propagator (K + (strength (L^3) v g : ℂ) • (jz (L^3))^2) (time h L v)

def density (h L : ℕ) (g : ℝ) (V : Op (L^3)) : Op (L^3) :=
  partialTrace (dressed (fieldGauge (0 : Fin 3) g)
    (fieldPermutation (cycle (h*L)) (L^3)) (fieldVacuum 3 (L^3)) V)

theorem spin (hv : 0 < v) (hm : ¬3∣h*L) (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx (L^3))) (hz : Commute K (jz (L^3))) (g : ℝ) :
    density h L g (physical K h v g) =
      state (L^3) (Real.exp (-g^2/2)) (prefactor h g / ((L^3:ℕ):ℝ)^(2/3:ℝ)) := by
  exact ((permutation_return (cycle (h*L)) (L^3) 0 g).spin (moved hm)
    hK hx hz _ _).trans (congrArg (state (L^3) _) (angle hv h L g))

theorem spin_signs (hv : 0 < v) (hm : ¬3∣h*L) (hK : K.toLinearMap.IsSymmetric)
    (hx : Commute K (jx (L^3))) (hz : Commute K (jz (L^3))) (g θ : ℝ) :
    withSigns (density h L g) (physical K h v g) θ (-θ) =
      state (L^3) (Real.exp (-g^2/2)*Real.cos θ^2)
        (prefactor h g / ((L^3:ℕ):ℝ)^(2/3:ℝ)) := by
  exact ((permutation_return (cycle (h*L)) (L^3) 0 g).signs (moved hm)
    hK hx hz _ _ θ).trans (congrArg (state (L^3) _) (angle hv h L g))

end Squeezing.Mixed.Clock
