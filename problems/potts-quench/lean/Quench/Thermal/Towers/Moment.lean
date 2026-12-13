module

public import Quench.Thermal.Towers.Offsets

/-!
# Exact moments for the positive transition matrices

Ratios of gamma functions replace bare powers. This makes the moment
of each column an explicit expression, with a common limit for the
two families. In the upper family the coefficients increase to that
limit over the range needed for the moment estimates.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable (o : Offsets) {t r s : ℝ}

def moment (t r : ℝ) (i : ℕ) :=
  o.Λ r * (R (1+t-o.B) (t+1-(o.c+r)) i * R o.B (o.c+r) i)

def q (r : ℝ) := o.moment (2*o.β) r

theorem betaTerm_v (r a : ℝ) (j : ℕ) :
    betaTerm o.c a j * o.v r j = betaTerm (o.c+r) a j := by
  have h := G_pos o.c_pos j
  unfold betaTerm v R
  field_simp

private theorem moment_eq (ht : 0 < t) (hr : o.Strip r) (i : ℕ) :
    o.amp t i * (π / sin (π*(o.c+r)) * Gamma (i+t) / Gamma (i+t+1-(o.c+r))) =
    o.moment t r i * o.v r i := by
  have hp := pi_pos
  have hm := G_pos ht i
  have hn := G_pos (o.strip_iff.mp hr).1 i
  rw [show (i:ℝ)+t+1-(o.c+r) = i+(t+1-(o.c+r)) by ring]
  change o.amp t i * (π / sin (π*(o.c+r)) * G t i / G (t+1-(o.c+r)) i) = _
  unfold amp k moment Λ R v
  unfold R
  field_simp

theorem D_hasSum (ht : 0 < t) (hr : o.Strip r) (i : ℕ) :
    HasSum (fun j => o.D t j i * o.v r j) (o.moment t r i * o.v r i) := by
  rw [← o.moment_eq ht hr i]
  refine ((beta_hasSum (o.strip_iff.mp hr) (nonPole_pos (by positivity : 0 < (i:ℝ)+t))).mul_left
    (o.amp t i)).congr_fun fun j => ?_
  rw [D,mul_assoc,o.betaTerm_v]

theorem Q_hasSum (hr : o.Strip r) (i : ℕ) :
    HasSum (fun j => o.Q j i * o.v r j) (o.q r i * o.v r i) :=
  o.D_hasSum (by linarith [o.β_pos]) hr i

theorem moment_limit (ht : 0 < t) (hr : o.Strip r) :
    Tendsto (o.moment t r) atTop (𝓝 (o.Λ r)) := by
  have hm := (R_power (by linarith [o.B_mem.2] : 0 < 1+t-o.B)
    (by linarith [(o.strip_iff.mp hr).2] : 0 < t+1-(o.c+r))).mul
      (R_power o.B_mem.1 (o.strip_iff.mp hr).1)
  rw [show (1+t-o.B)-(t+1-(o.c+r))+(o.B-(o.c+r)) = 0 by ring] at hm
  have hu := hm.limit.const_mul (o.Λ r)
  rw [mul_one] at hu
  exact hu

theorem q_limit (hr : o.Strip r) : Tendsto (o.q r) atTop (𝓝 (o.Λ r)) :=
  o.moment_limit (by linarith [o.β_pos]) hr

theorem moment_pos (ht : 0 < t) (hr : o.Strip r) (i : ℕ) :
    0 < o.moment t r i :=
  mul_pos (o.Λ_pos hr) (mul_pos
    (R_pos (by linarith [o.B_mem.2]) (by linarith [(o.strip_iff.mp hr).2]) i)
    (R_pos o.B_mem.1 (o.strip_iff.mp hr).1 i))

theorem q_pos (hr : o.Strip r) (i : ℕ) : 0 < o.q r i :=
  o.moment_pos (by linarith [o.β_pos]) hr i

theorem α_shift : 1+2*o.α-o.B = o.c := by unfold c δ B;ring
theorem β_shift : 1+2*o.β-o.B = 1+o.δ := by unfold δ B;ring

theorem P_hasSum (i : ℕ) : HasSum (fun j => o.P j i) 1 := by
  have hh := o.D_hasSum (show 0 < 2*o.α by linarith [o.positive]) o.strip_zero i
  have he : 2*o.α+1-o.c = o.B := by linarith [o.α_shift]
  simp only [v_zero,mul_one,moment,Λ_zero,o.α_shift,add_zero,he,R,
    div_mul_div_cancel₀ (G_pos o.B_mem.1 i).ne',div_self (G_pos o.c_pos i).ne'] at hh
  exact hh

theorem moment_succ (ht : 0 < t) (hr : o.Strip r) (i : ℕ) :
    o.moment t r (i+1) =
      (((i:ℝ)+(1+t-o.B))*(i+o.B) / ((i+(t+1-(o.c+r)))*(i+(o.c+r)))) *
        o.moment t r i := by
  rw [moment,moment,R_succ (by linarith [o.B_mem.2] : 0 < 1+t-o.B)
    (by linarith [(o.strip_iff.mp hr).2] : 0 < t+1-(o.c+r)),
    R_succ o.B_mem.1 (o.strip_iff.mp hr).1,mul_div_mul_comm]
  ring

theorem q_increasing (hr : o.Strip r) (hp : r < o.p) : StrictMono (o.q r) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  unfold q
  rw [o.moment_succ (by linarith [o.β_pos]) hr]
  refine lt_mul_of_one_lt_left (o.q_pos hr i) ((one_lt_div ?_).mpr ?_)
  · have h1 : 0 < 2*o.β+1-(o.c+r) := by linarith [o.β_pos,(o.strip_iff.mp hr).2]
    have h2 := (o.strip_iff.mp hr).1
    positivity
  have h1 : 0 < 1+2*o.β-o.B-(o.c+r) :=
    by linarith [o.β_shift,o.δ_mem.1,(o.strip_iff.mp hr).2]
  have h2 : 0 < o.B-(o.c+r) := by linarith [o.B_eq]
  nlinarith only [mul_pos h1 h2]

theorem q_lt (hr : o.Strip r) (hp : r < o.p) (i : ℕ) : o.q r i < o.Λ r :=
  ((o.q_increasing hr hp) (Nat.lt_succ_self i)).trans_le
    (ge_of_tendsto (o.q_limit hr) ((eventually_ge_atTop _).mono fun _ hi =>
      (o.q_increasing hr hp).monotone hi))

private theorem q_ratio (hr : o.Strip r) (hs : o.Strip s) (hrs : r < s)
    (hpair : r+s = o.γ) : StrictAnti (fun i => o.q s i / o.q r i) := by
  refine strictAnti_nat_of_succ_lt fun i => ?_
  have ht : 0 < 2*o.β := by linarith [o.β_pos]
  have hi := o.q_pos hr i
  have hj := o.q_pos hs i
  rw [div_lt_div_iff₀ (o.q_pos hr (i+1)) hi]
  change o.moment (2*o.β) s (i+1) * _ < _ * o.moment (2*o.β) r (i+1)
  rw [o.moment_succ ht hs,o.moment_succ ht hr]
  have h1 := (o.strip_iff.mp hr).1
  have h2 := (o.strip_iff.mp hs).1
  have hu : 0 < 2*o.β+1-(o.c+s) := by linarith [(o.strip_iff.mp hs).2]
  have hv : 0 < 2*o.β+1-(o.c+r) := by linarith
  have hw : 0 < 1+2*o.β-o.B := by linarith [o.B_mem.2]
  have hb := o.B_mem.1
  unfold q at *
  field_simp
  unfold γ at hpair
  nlinarith only [mul_pos (sub_pos.mpr hrs) ht,mul_eq_mul_left_iff.mpr
    (Or.inl hpair : r+s = 1-2*o.c ∨ s-r=0)]

theorem q_compare (hr : o.Strip r) (hs : o.Strip s) (hrs : r < s)
    (hpair : r+s = o.γ) (i : ℕ) : o.q r i < o.q s i := by
  have he : o.Λ s = o.Λ r := by
    rw [show s = o.γ-r by linarith,o.Λ_reflect]
  have ht := (o.q_limit hs).div (o.q_limit hr) (o.Λ_pos hr).ne'
  rw [he,div_self (o.Λ_pos hr).ne'] at ht
  have hh := o.q_ratio hr hs hrs hpair
  refine (one_lt_div (o.q_pos hr i)).mp (lt_of_le_of_lt ?_ (hh (Nat.lt_succ_self i)))
  exact le_of_tendsto ht ((eventually_ge_atTop _).mono fun _ h => hh.antitone h)

end Offsets

end Quench.Tower
end
