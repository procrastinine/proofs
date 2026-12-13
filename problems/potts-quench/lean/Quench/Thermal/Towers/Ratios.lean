module

public import Quench.Thermal.Towers.Recovery

/-!
# Comparing three chiral moment ratios

For a transition from i to j, write the weight ratio at order r as
vᵣ(j)/vᵣ(i). Increasing the order from s to t loses at most a fixed
small multiple of the ratio at a lower order b. The proof uses only
the gamma recurrence. In particular the bound is uniform at the
lowest levels.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def rel (f : ℕ → ℝ) (j i : ℕ) := f j / f i

namespace Offsets

variable (o : Offsets) {b s t κ : ℝ} {i j : ℕ}

theorem rel_le (hs : o.Strip s) (ht : o.Strip t) (hst : s ≤ t) (hji : j ≤ i) :
    rel (o.v t) j i ≤ rel (o.v s) j i := by
  rw [rel,rel,div_le_div_iff₀ (o.v_pos ht _) (o.v_pos hs _)]
  exact (mul_comm _ _).trans_le ((o.v_cross hs hst hji).trans_eq (mul_comm _ _))

theorem rel_ge (hs : o.Strip s) (ht : o.Strip t) (hst : s ≤ t) (hij : i ≤ j) :
    rel (o.v s) j i ≤ rel (o.v t) j i := by
  rw [rel,rel,div_le_div_iff₀ (o.v_pos hs _) (o.v_pos ht _)]
  exact o.v_cross hs hst hij

def factor (r : ℝ) (i : ℕ) := ((i:ℝ)+o.c) / (i+(o.c+r))

theorem factor_pos (hs : o.Strip s) (i : ℕ) : 0 < o.factor s i :=
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) o.c_pos)
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (o.strip_iff.mp hs).1)

theorem factor_le (hs : o.Strip s) (hst : s ≤ t) (i : ℕ) : o.factor t i ≤ o.factor s i := by
  have hc := o.c_pos
  have hu := (o.strip_iff.mp hs).1
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)

theorem rel_succ (hs : o.Strip s) (j i : ℕ) :
    rel (o.v s) j (i+1) = o.factor s i * rel (o.v s) j i := by
  rw [rel,rel,v,R_succ (o.strip_iff.mp hs).1 o.c_pos,factor]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private theorem factor_loss (hb : o.Strip b) (hs : o.Strip s) (ht : o.Strip t)
    (hbs : b ≤ s) (hst : s ≤ t) (hstep : t-s ≤ κ*(s-b)) (i : ℕ) :
    o.factor s i - o.factor t i ≤ κ * (o.factor b i - o.factor s i) := by
  have hc := o.c_pos
  have ub := (o.strip_iff.mp hb).1
  have us := (o.strip_iff.mp hs).1
  have ut := (o.strip_iff.mp ht).1
  have hh : (t-s)*(i+(o.c+b)) ≤ κ*(s-b)*(i+(o.c+t)) :=
    mul_le_mul hstep (by linarith) (by positivity) ((sub_nonneg.mpr hst).trans hstep)
  unfold factor
  field_simp
  linarith

private theorem rel_loss_left (hb : o.Strip b) (hs : o.Strip s) (ht : o.Strip t)
    (hbs : b ≤ s) (hst : s ≤ t) (hk : 0 ≤ κ) (hstep : t-s ≤ κ*(s-b))
    (hji : j ≤ i) :
    rel (o.v s) j i - rel (o.v t) j i ≤ κ * rel (o.v b) j i := by
  induction i, hji using Nat.le_induction with
  | base =>
    rw [rel,rel,rel,div_self (o.v_pos hb _).ne',div_self (o.v_pos hs _).ne',
      div_self (o.v_pos ht _).ne',sub_self,mul_one]
    exact hk
  | succ i hji ih =>
    have hm := mul_le_mul_of_nonneg_left ih (o.factor_pos hs i).le
    have hn := mul_le_mul (o.factor_loss hb hs ht hbs hst hstep i)
      (o.rel_le hb ht (hbs.trans hst) hji)
      (div_pos (o.v_pos ht j) (o.v_pos ht i)).le
      (mul_nonneg hk (sub_nonneg.mpr (o.factor_le hb hbs i)))
    rw [o.rel_succ hs,o.rel_succ ht,o.rel_succ hb]
    linarith

theorem rel_loss (hb : o.Strip b) (hs : o.Strip s) (ht : o.Strip t)
    (hbs : b ≤ s) (hst : s ≤ t) (hk : 0 ≤ κ) (hstep : t-s ≤ κ*(s-b))
    (j i : ℕ) : rel (o.v s) j i - κ * rel (o.v b) j i ≤ rel (o.v t) j i := by
  rcases le_total i j with hij|hji
  · exact (sub_le_self _ (mul_nonneg hk (div_pos (o.v_pos hb j) (o.v_pos hb i)).le)).trans
      (o.rel_ge hs ht hst hij)
  linarith [o.rel_loss_left hb hs ht hbs hst hk hstep hji]

end Offsets

end Quench.Tower
end
