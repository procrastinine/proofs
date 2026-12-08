import Kpz.Setting.Swap
/-! The left half of the open interval and its boundary continuity equation. -/
noncomputable section
open Matrix Finset
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d L : ℕ} [NeZero d]

def prefixCharge (q : Matrix (Fin d) (Fin d) ℂ) (L m : ℕ) : Matrix (Cfg d L) (Cfg d L) ℂ :=
  ∑ i ∈ range m, if hi : i < L then loc ⟨i,hi⟩ q else 0

def leftCharge (q : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) := prefixCharge q (2*N) N

lemma leftCharge_hermitian {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ=q) (N : ℕ) :
    (leftCharge q N).IsHermitian := by
  unfold Matrix.IsHermitian leftCharge prefixCharge
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp [conjTranspose_loc,hH]

private lemma continuity_first (q : Matrix (Fin d) (Fin d) ℂ) (hL : 1 < L) :
    Complex.I • (HI d L * loc (⟨0,by omega⟩ : Fin L) q-loc (⟨0,by omega⟩ : Fin L) q * HI d L) =
      -jcur q (⟨0,by omega⟩ : Fin L) ⟨1,hL⟩ := by
  let z : Fin L := ⟨0,by omega⟩
  let u : Fin L := ⟨1,hL⟩
  have hzu : z ≠ u := by intro e; simpa [z,u] using congrArg Fin.val e
  unfold HI
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.sum_eq_single z]
  · simp only [z,zero_add,dif_pos hL]
    change Complex.I • (Psw z u * loc z q-loc z q*Psw z u) = -jcur q z u
    rw [← loc'_mul_Psw hzu q, jcur,Matrix.sub_mul]
    module
  · intro y _ hne
    split_ifs with hy
    · have c := swap_comm_of (comm_loc_of_ne hne.symm q)
        (comm_loc_of_ne (j := ⟨y.val+1,hy⟩) (by intro e; have := congrArg Fin.val e; simp [z] at this) q)
      rw [Psw,c.eq,sub_self,smul_zero]
    · simp
  · simp

theorem prefix_continuity (q : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) (hn : n+1 < L) :
    Complex.I • (HI d L * prefixCharge q L (n+1) - prefixCharge q L (n+1) * HI d L) =
      - jcur q (⟨n,by omega⟩ : Fin L) ⟨n+1,hn⟩ := by
  induction n with
  | zero =>
    simpa [prefixCharge,show 0<L by omega] using continuity_first q hn
  | succ n ih =>
    have h1 : n+1 < L := by omega
    have e : prefixCharge q L (n+1+1) = prefixCharge q L (n+1) + loc (⟨n+1,h1⟩ : Fin L) q := by
      simp [prefixCharge,Finset.sum_range_succ _ (n+1), h1]
    have hc := continuity q (⟨n+1,h1⟩ : Fin L) (by simp) hn
    rw [e,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,smul_add,ih h1,hc]
    simp
    abel

end Kpz.Experiment
