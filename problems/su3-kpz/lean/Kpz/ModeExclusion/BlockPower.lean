import Kpz.ModeExclusion.SpinSixth
import Kpz.Setting.OpenChain
import Kpz.Fibre.Dynamics

/-!
# Powers of a normalized block spin as trace vectors

The same finite interval supplies its first three powers. Their
inner products are static trace moments. After subtracting the
constant vectors, different blocks are orthogonal.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

open Kpz.Yangian Kpz.Yangian.Periodic Kpz.LaxFamily Kpz.ThermalState
variable {n k : ℕ}

variable {N i j t M : ℕ}
open Kpz.ModeExclusion.Microscopic.Interval

def blockPower (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) : Hs d :=
  ((N:ℂ)⁻¹)^k • emb (↑(i*N^2):ℤ) (N^2) ((charge q)^k)

def blockMoment (q : Matrix (Fin d) (Fin d) ℂ) (N k : ℕ) : ℂ :=
  ((N:ℂ)⁻¹)^k * moment q (N^2) k

def blockCenter (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) : Hs d :=
  blockPower q N i k - blockMoment q N k • Setting.one

lemma block_pair (hh : qᴴ = q) (N i k l : ℕ) :
    ⟪blockPower q N i k,blockPower q N i l⟫_ℂ = blockMoment q N (k+l) := by
  rw [blockPower,blockPower,inner_smul_left,inner_smul_right,inner_emb,blockMoment,moment,
    conjTranspose_pow,star_charge hh,map_pow,map_inv₀,map_natCast,pow_add,pow_add]
  simp only [ntr,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  ring

lemma block_mean (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) :
    ⟪Setting.one,blockPower q N i k⟫_ℂ = blockMoment q N k := by
  rw [blockPower,inner_smul_right,one_eq_emb (↑(i*N^2):ℤ) (N^2),inner_emb,
    conjTranspose_one,one_mul,blockMoment,moment,ntr,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]

lemma unit_inner : ⟪(Setting.one : Hs d),Setting.one⟫_ℂ = 1 := by
  rw [one_eq_emb 0 0,inner_emb,conjTranspose_one,one_mul,trace_one,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,pow_zero,pow_zero,Nat.cast_one,inv_one,one_mul]

lemma center_mean (q : Matrix (Fin d) (Fin d) ℂ) (N i k : ℕ) :
    ⟪Setting.one,blockCenter q N i k⟫_ℂ = 0 := by
  rw [blockCenter,inner_sub_right,inner_smul_right,block_mean,unit_inner,mul_one,sub_self]

lemma block_first (q : Matrix (Fin d) (Fin d) ℂ) (N i : ℕ) :
    blockPower q N i 1 = blockSpin q N i := by
  simp only [blockPower,pow_one,charge,emb_total]
  rfl

lemma center_first (ht : trace q = 0) (N i : ℕ) :
    blockCenter q N i 1 = blockSpin q N i := by
  rw [blockCenter,block_first,blockMoment,degree_one ht,mul_zero,zero_smul,sub_zero]

lemma center_second (hh : qᴴ = q) (ht : trace q = 0) (hn : chi q = 1) (N i : ℕ) :
    blockCenter q N i 2 = wick q (↑(i*N^2):ℤ) (N^2) := by
  rw [blockCenter,blockPower,blockMoment,degree_two hh ht hn,wick,emb_sub,emb_smul,
    hn,Complex.ofReal_one,mul_one,smul_sub,smul_smul,one_eq_emb (↑(i*N^2):ℤ) (N^2),
    Nat.cast_pow,inv_pow]
  rfl

end Kpz.ModeExclusion.Microscopic
