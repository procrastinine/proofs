import Kpz.ThermalRegister.PhysicalCovariance

/-!
# Commutators between physical entries

For distinct sites the register commutator appears before averaging.
At one site the same commutator appears after using the tracial
marginal to move a physical factor past the state.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}


namespace ResponsePair

def unit (p : Fin d × Fin d) : One d := eu p.1 p.2

def entryBracket (U D : PairM α (Fin d)) (p : Index d) : Mat α :=
  adM (entry p.1.1 p.1.2 U) (entry p.2.1 p.2.2 D)

def both (i j : Fin n) (F : Index d → Mat α) : Joint α d n :=
  ∑ p, auxHom α _ (F p) * siteHom α _ (loc i (unit p.1) * loc j (unit p.2))

def diagonal (W : Obs d n) (q : One d) (i : Fin n) (F : Index d → Mat α) : Mat α :=
  ∑ p, ntr (W * loc i (unit p.1 * q * unit p.2)) • F p

def mixed (W : Obs d n) (q : One d) (i j : Fin n) (F : Index d → Mat α) : Mat α :=
  ∑ p, ntr (W * (loc i (adM (unit p.1) q) * loc j (unit p.2))) • F p

lemma separate (X Y : Mat α) (B D : Obs d n) :
    auxHom α _ X * siteHom α _ B * (auxHom α _ Y * siteHom α _ D) =
    auxHom α _ (X*Y) * siteHom α _ (B*D) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (siteHom α _ B),← aux_site_comm,
    Matrix.mul_assoc,map_mul,map_mul,Matrix.mul_assoc]

lemma contract_separate (X : Mat α) (W B : Obs d n) :
    contract W (auxHom α _ X * siteHom α _ B) = ntr (W*B) • X := by
  rw [contract_eq,← Matrix.mul_assoc,← aux_site_comm,Matrix.mul_assoc,← map_mul,
    auxHom_apply,siteHom_apply,trR_kron_mul_kron,Matrix.one_mul,Matrix.mul_one]

lemma separate_ad (X Y : Mat α) (B D : Obs d n) (hc : D*B=B*D) :
    adM (auxHom α _ X * siteHom α _ B) (auxHom α _ Y * siteHom α _ D) =
    auxHom α _ (adM X Y) * siteHom α _ (B*D) := by
  rw [ad_apply,separate,separate,hc,ad_apply,map_sub,Matrix.sub_mul]

lemma both_eq (U D : PairM α (Fin d)) (h : i ≠ j) :
    adM (thA i U) (thA j D) = both i j (entryBracket U D) := by
  rw [place_entries,place_entries,ad_sum_left,both]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [map_sum]
  exact sum_congr rfl fun q _ => separate_ad _ _ _ _ (loc_comm h.symm _ _)

lemma mixed_eq (W : Obs d n) (q : One d) (h : i ≠ j) (F : Index d → Mat α) :
    contract W (adM (both i j F) (siteHom α _ (loc i q))) = mixed W q i j F := by
  rw [both,ad_sum_left,map_sum,mixed]
  refine sum_congr rfl fun p _ => ?_
  have ha (X : Mat α) (B D : Obs d n) :
      adM (auxHom α _ X * siteHom α _ B) (siteHom α _ D) =
        auxHom α _ X * siteHom α _ (adM B D) := by
    rw [ad_apply,← Matrix.mul_assoc (siteHom α _ D),← aux_site_comm,
      Matrix.mul_assoc,Matrix.mul_assoc,ad_apply,map_sub,map_mul,map_mul,Matrix.mul_sub]
  have hb (X Y : One d) : adM (loc i X * loc j Y) (loc i q) =
      loc i (adM X q) * loc j Y := by
    rw [ad_apply,Matrix.mul_assoc,loc_comm h.symm,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.sub_mul,← ad_apply,ad_loc]
  rw [ha,hb,contract_separate]

lemma diagonal_one (hw : SpinInvariant V W) (q : One d) (i : Fin n)
    (X Y : Mat α) (B D : One d) :
    contract W (auxHom α _ X * siteHom α _ (loc i B) * siteHom α _ (loc i q) *
      (auxHom α _ Y * siteHom α _ (loc i D))) -
    contract W (auxHom α _ Y * siteHom α _ (loc i D) *
      (auxHom α _ X * siteHom α _ (loc i B)) * siteHom α _ (loc i q)) =
      ntr (W * loc i (B * q * D)) • adM X Y := by
  rw [Matrix.mul_assoc (auxHom α _ X),← map_mul,separate,separate,Matrix.mul_assoc (auxHom α _ (Y*X)),
    ← map_mul,contract_separate,contract_separate,loc_mul_loc,loc_mul_loc,loc_mul_loc,loc_mul_loc,
    Matrix.mul_assoc D,tracial_marginal hw i D,ad_apply,smul_sub]

lemma diagonal_eq (hw : SpinInvariant V W) (q : One d) (i : Fin n)
    (U D : PairM α (Fin d)) :
    contract W (thA i U * siteHom α _ (loc i q) * thA i D) -
      contract W (thA i D * thA i U * siteHom α _ (loc i q)) =
    diagonal W q i (entryBracket U D) := by
  rw [place_entries,place_entries,diagonal]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun q' _ => diagonal_one hw q i _ _ _ _

lemma mixed_self (hw : SpinInvariant V W) (q : One d) (i : Fin n) (U : PairM α (Fin d)) :
    mixed W q i i (entryBracket U U) = (2:ℂ) • diagonal W q i (entryBracket U U) := by
  have ht (p : Index d) :
      ntr (W * (loc i (adM (unit p.1) q) * loc i (unit p.2))) • entryBracket U U p =
      ntr (W * loc i (unit p.1 * q * unit p.2)) • entryBracket U U p +
      ntr (W * loc i (unit p.2 * q * unit p.1)) • entryBracket U U p.swap := by
    have hs : entryBracket U U p.swap = -entryBracket U U p := ad_skew _ _
    rw [loc_mul_loc,ad_apply,Matrix.sub_mul,loc_sub,Matrix.mul_sub,ntr_sub,sub_smul,
      tracial_marginal hw i (q * unit p.1),← Matrix.mul_assoc,hs,smul_neg,sub_eq_add_neg]
  rw [mixed,diagonal,two_smul]
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  refine congrArg (fun Z => diagonal W q i (entryBracket U U) + Z) ?_
  exact Equiv.sum_comp (Equiv.prodComm (Fin d × Fin d) (Fin d × Fin d))
    (fun p : Index d => ntr (W * loc i (unit p.1 * q * unit p.2)) • entryBracket U U p)

lemma comm_shift (U D : PairM α (Fin d)) : entryBracket (U-1) (D-1) = entryBracket U D := by
  funext p
  simp only [entryBracket,map_sub,entry_one,ad_apply,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_sub]
  rw [smul_comm ((1:One d) p.2.1 p.2.2) ((1:One d) p.1.1 p.1.2)]
  abel

lemma delta_charge (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q))
    (i : Fin n) :
    vertexDelta R i (auxHom α _ X) = -vertexDelta R i (siteHom α _ (loc i q)) := by
  have hm := (hr.map (thA i)).eq
  rw [map_add,thA_aux,thA_site] at hm
  change R.Rg i * _ = _ * R.Rg i at hm
  rw [← add_eq_zero_iff_eq_neg,← map_add,vertexDelta_apply,Matrix.mul_assoc,← hm,
    ← Matrix.mul_assoc,(R.Rg_unitary i).1,Matrix.one_mul,sub_self]

lemma delta_average (hw : SpinInvariant V W)
    (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q)) (i : Fin n) :
    contract W (vertexDelta R i (auxHom α _ X)) =
      -diagonal W q i (entryBracket (R.Rᴴ-1) (R.R-1)) := by
  rw [delta_charge hr,map_neg,comm_shift,← diagonal_eq hw q i R.Rᴴ R.R,thA_conjTranspose]
  change -contract W (vertexDelta R i (siteHom α _ (loc i q))) =
      -(contract W ((R.Rg i)ᴴ * siteHom α _ (loc i q) * R.Rg i) -
        contract W (R.Rg i * (R.Rg i)ᴴ * siteHom α _ (loc i q)))
  rw [(R.Rg_unitary i).2,Matrix.one_mul,vertexDelta_apply,map_sub]

end ResponsePair
end Kpz.ThermalRegister.Response

