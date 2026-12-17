import Kpz.YangianBoundary.Row

/-!
# Propagation of an insertion through an open row

Conjugating by a row moves an insertion toward the probe end.
At an ordinary site, freezing the spectral variable at zero swaps
the probe into that site. Any previous dependence on the probe
then disappears.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L} {f g : ℝ → ChainOp d L} {n : ℕ}

def nodes (l : Word p) := l.map Letter.site

def ordinary : Word p → ℕ
  | [] => 0
  | a::l => (if a.shift = 0 then 1 else 0) + ordinary l

lemma ordinary_append (l k : Word p) : ordinary (l++k) = ordinary l + ordinary k := by
  induction l with
  | nil => simp [ordinary]
  | cons a l ih => simp only [List.cons_append, ordinary, ih, add_assoc]

def avoids (d : ℕ) {L : ℕ} (i : Fin L) (f : ℝ → ChainOp d L) : Prop :=
  ∀ t A, Commute (f t) (loc i A)

def carry (l : Word p) (f : ℝ → ChainOp d L) (t : ℝ) :=
  row Q l t * f t * (row Q l t)ᴴ

lemma carry_nil : carry Q ([] : Word p) f = f := by
  ext t
  simp [carry,row_nil]

lemma carry_cons (a : Letter p) (l : Word p) (t : ℝ) :
    carry Q (a::l) f t = gate Q a t * carry Q l f t * (gate Q a t)ᴴ := by
  simp only [carry,row_cons,conjTranspose_mul,mul_assoc]

lemma carry_append (l k : Word p) : carry Q (l++k) f = carry Q l (carry Q k f) := by
  funext t
  simp only [carry,row_append,conjTranspose_mul,mul_assoc]

lemma smooth_carry (l : Word p) (hf : Smooth f) : Smooth (carry Q l f) :=
  ((smooth_row Q l).mul hf).mul (smooth_star (smooth_row Q l))

lemma carry_same (l : Word p) (hs : Same n f g) (hf : Smooth f) (hg : Smooth g) :
    Same n (carry Q l f) (carry Q l g) :=
  (hs.left hf hg (smooth_row Q l)).right ((smooth_row Q l).mul hf)
    ((smooth_row Q l).mul hg) (smooth_star (smooth_row Q l))

lemma away_row {l : Word p} {M : ChainOp d L}
    (hp : ∀ A, Commute M (loc p A))
    (hl : ∀ i ∈ nodes l, ∀ A, Commute M (loc i A)) (t : ℝ) :
    Commute M (row Q l t) := by
  apply Commute.list_prod_right
  intro X hX
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hX
  exact commute_pair a.fresh hp (hl _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) _

lemma away_site {l : Word p} {i : Fin L} (hp : i ≠ p) (hi : i ∉ nodes l) (A : One d) (t : ℝ) :
    Commute (loc i A) (row Q l t) :=
  away_row Q (loc_comm hp A)
    (fun j hj => loc_comm (show i ≠ j from fun e => hi (e.symm ▸ hj)) A) t

variable [NeZero d]

lemma carry_trivial {l : Word p} (hp : avoids d p f)
    (hl : ∀ i ∈ nodes l, avoids d i f) :
    carry Q l f = f := by
  funext t
  have h := away_row Q (l := l) (hp t) (fun i hi => hl i hi t) t
  rw [carry,← h.eq,mul_assoc, (row_unitary Q l t).2, mul_one]

lemma carry_away {l : Word p} {i : Fin L} (hp : i ≠ p) (hi : i ∉ nodes l)
    (h : avoids d i f) : avoids d i (carry Q l f) := by
  intro t A
  have e := away_site Q hp hi A t
  exact (e.symm.mul_left (h t A)).mul_left
    (comm_conjTranspose_of_unitary (row_unitary Q l t).2 e.symm)

omit [NeZero d] in
lemma swap_forward {a : Letter p} (ha : a.shift = 0) (A : One d) :
    loc p A * gate Q a 0 = gate Q a 0 * loc a.site A := by
  have e : (A ⊗ₖ 1) * swapM = (swapM : Two d) * (1 ⊗ₖ A) := by
    ext ⟨x,y⟩ ⟨x',y'⟩
    rw [swapM_mul_apply, mul_swapM_apply, kronecker_apply, kronecker_apply, mul_comm]
  have he := congrArg (pair a.fresh) e
  rw [map_mul,map_mul,pair_kron,pair_kron,loc_one,loc_one,mul_one,one_mul] at he
  rw [gate, ha, sub_zero, Q.regular]
  exact he

omit [NeZero d] in
lemma erase {a : Letter p} (ha : a.shift = 0) (hf : avoids d a.site f) :
    avoids d p (fun t => gate Q a 0 * f t * (gate Q a 0)ᴴ) := by
  intro t A
  have h : (gate Q a 0)ᴴ * loc p A = loc a.site A * (gate Q a 0)ᴴ := by
    have e := congrArg Matrix.conjTranspose (swap_forward Q ha Aᴴ)
    simpa only [conjTranspose_mul,conjTranspose_loc,conjTranspose_conjTranspose] using e
  show _ * _ = _ * _
  rw [mul_assoc _ (gate Q a 0)ᴴ,h,← mul_assoc, mul_assoc _ (f t),
    (hf t A).eq, ← mul_assoc, ← swap_forward Q ha]
  simp only [mul_assoc]

end Kpz.Yangian.BoundaryRow
