import Kpz.ModeExclusion.SiteProducts

/-! # Exact decomposition of a centered block square into one- and two-site terms -/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}


def centerSquare (q : Matrix (Fin d) (Fin d) ℂ) := q*q - (chi q:ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

lemma trace_centerSquare (hh : qᴴ = q) : trace (centerSquare q) = 0 := by
  have h := site_chi hh 0
  rw [Kpz.LaxFamily.ntr,Fintype.card_fin] at h
  rw [centerSquare,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,←h]
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp
  ring

/-- The centered square of a charge sum divided by the segment length.
When the one-site variance is one this has the usual Wick normalization. -/
def wick (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (m : ℕ) : Hs d :=
  (m:ℂ)⁻¹ • emb b m ((∑ i : Fin m, loc i q)^2 - ((m:ℂ) * chi q) • 1)

def pairs (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (j : ℕ) : Hs d :=
  ∑ i ∈ range j, fresh q (b+j) (qv q (b+i))

private def siteAt (q : Matrix (Fin d) (Fin d) ℂ) (m i : ℕ) : Matrix (Cfg d m) (Cfg d m) ℂ :=
  if hi : i < m then loc ⟨i,hi⟩ q else 0

omit [NeZero d] in
private lemma siteAt_eq {m i : ℕ} (hi : i < m) : siteAt q m i = loc ⟨i,hi⟩ q := by
  rw [siteAt,dite_eq_left hi]

private lemma add_square_aux {A : Type} [AddCommGroup A] (a b c d e : A) :
    a + b + (b+c) - (d+e) = a - d + (c-e+(b+b)) := by abel

omit [NeZero d] in
private lemma expand {m r : ℕ} (hr : r ≤ m) (q : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i ∈ range r,siteAt q m i)^2 - ((r:ℂ)*chi q) • 1 =
      ∑ j ∈ range r, (siteAt (centerSquare q) m j +
        (2:ℂ) • ∑ i ∈ range j, siteAt q m i * siteAt q m j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r < m := hr
    have e : siteAt q m r * (∑ i ∈ range r,siteAt q m i) =
        ∑ i ∈ range r, siteAt q m i * siteAt q m r := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hir := mem_range.mp hi
      rw [siteAt_eq hr',siteAt_eq (hir.trans hr')]
      exact loc_comm (fun h => hir.ne' (congrArg Fin.val h)) _ _
    rw [sum_range_succ,sum_range_succ,←ih (by omega),pow_two,Matrix.add_mul,Matrix.mul_add,
      Matrix.mul_add,e,←Finset.sum_mul,←pow_two,siteAt_eq (q := centerSquare q) hr',centerSquare,
      loc_sub,loc_smul,loc_one,←loc_mul_loc,←siteAt_eq hr',Nat.cast_succ,add_mul,one_mul,add_smul,
      two_smul]
    exact add_square_aux _ _ _ _ _

theorem wick_expand (q : Matrix (Fin d) (Fin d) ℂ) (b : ℤ) (m : ℕ) :
    wick q b m = (m:ℂ)⁻¹ • ∑ j ∈ range m, (qv (centerSquare q) (b+j) + (2:ℂ) • pairs q b j) := by
  have h : (∑ i : Fin m, loc i q) = ∑ i ∈ range m, siteAt q m i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => (siteAt_eq i.isLt).symm
  rw [wick,h,expand le_rfl,emb_sum]
  refine congrArg _ (sum_congr rfl fun j hj => ?_)
  rw [emb_add,emb_smul,emb_sum,siteAt_eq (mem_range.mp hj),emb_loc,pairs]
  refine congrArg (_ + ·) (congrArg _ (sum_congr rfl fun i hi => ?_))
  have h' := mem_range.mp hi
  rw [siteAt_eq (h'.trans (mem_range.mp hj)),siteAt_eq (mem_range.mp hj)]
  exact (fresh_product b h' q q).symm

end Kpz.ModeExclusion.Microscopic
