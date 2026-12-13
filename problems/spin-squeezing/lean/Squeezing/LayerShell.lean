module

public import Squeezing.LayerSpectrum
public import Squeezing.QuarticThermalRank
public import Squeezing.FieldGroundCentral
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Exact spin sectors of an even number of measured spins

In a joint eigenbasis of the Casimir and the charge, normalization
of the raising intensity gives a unit flow between consecutive charge
levels. It proves equal multiplicity at all the charges in a spin
sector without any choice of phases or copies of a representation.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open ChainOperators Exchange HybridCasimir HybridGibbs GuardHilbert

abbrev Index (n : ℕ) := Fin (2^(2*n))

def volume (n : ℕ) : ℝ := 2*(n:ℝ)

theorem volume_cast (n : ℕ) : ((2*n:ℕ):ℝ) = volume n := by simp [volume]

theorem volume_pos {n : ℕ} (hn : 0 < n) : 0 < volume n := by unfold volume; positivity

def levels (n : ℕ) :=
  (QuarticThermal.levels (Rotational.total_spin (2*n))
    (Rotational.total_spin (2*n)) (Commute.refl _)).some

variable {n : ℕ}

def radial (i : Index n) := (levels n).E i

def axial (i : Index n) := (levels n).m i

def intensity (i : Index n) := (levels n).r i

def spin (j : ℕ) : ℝ := (j:ℝ)*(j+1)

def charges (j : ℕ) := Finset.Icc (-(j:ℤ)) (j:ℤ)

def shell (n j : ℕ) := Finset.univ.filter (fun i : Index n => radial i = spin j)

def row (n j : ℕ) (k : ℤ) :=
  (shell n j).filter (fun i => axial i = k)

def copies (n j : ℕ) : ℝ := (row n j 0).card

theorem copies_nonneg (n j : ℕ) : 0 ≤ copies n j := by unfold copies; positivity

theorem charge_count (j : ℕ) : (charges j).card = 2*j+1 := by
  rw [charges,Int.card_Icc]
  omega

theorem zero_charge (j : ℕ) : (0:ℤ) ∈ charges j := by
  rw [charges,Finset.mem_Icc]
  omega

theorem radial_eq (i : Index n) :
    radial i = intensity i + axial i + axial i^2 := by
  have ht := level_expval _ _ _ ((levels n).B.norm_eq_one i) ((levels n).hE i)
  exact ht.symm.trans ((levels n).casimir i)

theorem radial_ge (i : Index n) : |axial i| + axial i^2 ≤ radial i := by
  have hr : 0 ≤ intensity i := (levels n).d.row_nonneg i
  have hc : 0 ≤ intensity i + 2*axial i := (levels n).d.col_nonneg i
  rw [radial_eq,←le_sub_iff_add_le,abs_le]
  constructor <;> linarith

theorem axial_bound (i : Index n) : |axial i| ≤ n := by
  have h : |axial i| ≤ ((2*n:ℕ):ℝ)/2 := (levels n).charge_cap i
  rw [volume_cast,volume] at h
  linarith

theorem axial_int (i : Index n) : ∃ k : ℤ, axial i = k := by
  obtain ⟨x,hx⟩ := FieldGround.actual_charge ((levels n).hm i) ((levels n).B.norm_eq_one i)
  obtain ⟨k,hk⟩ := FieldGround.charge_difference x (fun _ => true)
  have hy : SpinBath.bathCharge (n:=2*n) (fun _ => true) = 2*(n:ℝ) := by
    simp [SpinBath.bathCharge]
  rw [hx,hy] at hk
  refine ⟨k+(n:ℤ),?_⟩
  push_cast
  unfold axial
  linarith

theorem top (i : Index n) : ∃ j ≤ n, radial i = spin j := by
  let s := Finset.univ.filter (fun k : Index n => radial k = radial i)
  have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s axial ⟨i,hi⟩
  have hr : intensity a = 0 := by
    rw [intensity,←(levels n).d.row]
    apply Finset.sum_eq_zero
    intro k _
    by_contra hk
    obtain ⟨he,hm,_⟩ := (levels n).d.jump a k hk
    have hk' : k ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he.trans (Finset.mem_filter.mp ha).2⟩
    have hm' : axial k = axial a + 1 := hm
    linarith [hmax k hk']
  have h0 : 0 ≤ axial a := by
    have h : 0 ≤ intensity a + 2*axial a := (levels n).d.col_nonneg a
    linarith
  obtain ⟨k,hk⟩ := axial_int a
  have hpos : 0 ≤ k := by exact_mod_cast (show (0:ℝ) ≤ k by linarith)
  have hcast : (k.toNat:ℝ) = axial a := by rw [hk]; exact_mod_cast Int.toNat_of_nonneg hpos
  refine ⟨k.toNat,?_,?_⟩
  · exact_mod_cast (show (k.toNat:ℝ) ≤ n by rw [hcast]; exact (le_abs_self _).trans (axial_bound a))
  · rw [←(Finset.mem_filter.mp ha).2,radial_eq,hr,spin,hcast]
    ring

theorem shell_bound {j : ℕ} {i : Index n} (hi : i ∈ shell n j) : |axial i| ≤ j := by
  have h := radial_ge i
  rw [(Finset.mem_filter.mp hi).2,spin] at h
  by_contra! hh
  have hh' := pow_le_pow_left₀ (by positivity) hh.le 2
  rw [sq_abs] at hh'
  nlinarith

theorem row_mem {j : ℕ} {k : ℤ} {i : Index n} :
    i ∈ row n j k ↔ radial i = spin j ∧ axial i = (k:ℝ) := by
  simp [row,shell]


theorem adjacent (n j : ℕ) {k : ℤ} (hk : -(j:ℤ) ≤ k) (hk' : k < j) :
    ((row n j k).card:ℝ) = (row n j (k+1)).card := by
  let d := (levels n).d
  let w := spin j - k*((k:ℝ)+1)
  have hw : 0 < w := by
    have ha : -(j:ℝ) ≤ k := by exact_mod_cast hk
    have hb : (k:ℝ) < j := by exact_mod_cast hk'
    have he : w = (j-(k:ℝ))*(j+(k:ℝ)+1) := by unfold w spin; ring
    rw [he]
    exact mul_pos (by linarith) (by linarith)
  have hout (i : Index n) (hi : i ∈ row n j k) :
      ∑ l ∈ row n j (k+1), d.a i l = w := by
    obtain ⟨hC,hm⟩ := row_mem.mp hi
    have he : ∑ l ∈ row n j (k+1), d.a i l = ∑ l, d.a i l := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      by_contra ha
      obtain ⟨he,hq,_⟩ := d.jump i l ha
      apply hl
      rw [row_mem,Int.cast_add,Int.cast_one]
      exact ⟨he.trans hC,hq.trans (by rw [←hm]; rfl)⟩
    rw [he,d.row]
    change intensity i = _
    rw [radial_eq,hm] at hC
    unfold w
    linarith only [hC]
  have hin (l : Index n) (hl : l ∈ row n j (k+1)) :
      ∑ i ∈ row n j k, d.a i l = w := by
    obtain ⟨hC,hm⟩ := row_mem.mp hl
    rw [Int.cast_add,Int.cast_one] at hm
    have he : ∑ i ∈ row n j k, d.a i l = ∑ i, d.a i l := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      by_contra ha
      obtain ⟨he,hq,_⟩ := d.jump i l ha
      have hq' : axial l = axial i + 1 := hq
      exact hi (row_mem.mpr ⟨he.symm.trans hC,by linarith only [hm,hq']⟩)
    rw [he,d.col]
    change intensity l + 2*axial l = _
    rw [radial_eq,hm] at hC
    unfold w
    rw [hm]
    linarith only [hC]
  have hu := Finset.sum_congr rfl hout
  rw [Finset.sum_comm,Finset.sum_congr rfl hin] at hu
  simp only [Finset.sum_const,nsmul_eq_mul] at hu
  exact mul_right_cancel₀ hw.ne' hu.symm

theorem row_count (n j : ℕ) (k : ℤ) (hk : k ∈ charges j) :
    ((row n j k).card:ℝ) = copies n j := by
  rw [charges,Finset.mem_Icc] at hk
  induction k using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (adjacent n j (k:=k) (by omega) (by omega)).symm.trans (ih (by omega))
  | pred k ih =>
    rw [adjacent n j (k:=-(k:ℤ)-1) (by omega) (by omega),sub_add_cancel]
    exact ih (by omega)

theorem spin_injective : Function.Injective spin := by
  have hm : StrictMono spin := by
    intro i j h
    have ht : (i:ℝ) < j := by exact_mod_cast h
    unfold spin
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  exact hm.injective

theorem sum_shells (f : Index n → ℝ) :
    (∑ i, f i) = ∑ j ∈ Finset.range (n+1), ∑ i ∈ shell n j, f i := by
  let u (i : Index n) := (top i).choose
  have hu (i : Index n) : radial i = spin (u i) := (top i).choose_spec.2
  have ht (i : Index n) (_ : i ∈ Finset.univ) : u i ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (top i).choose_spec.1)
  rw [←Finset.sum_fiberwise_of_maps_to ht f]
  apply Finset.sum_congr rfl
  intro j _
  have he : Finset.univ.filter (fun i => u i = j) = shell n j := by
    ext i
    simp only [shell,Finset.mem_filter,hu,spin_injective.eq_iff]
  rw [he]

theorem sum_rows (j : ℕ) (f : Index n → ℝ) :
    (∑ i ∈ shell n j, f i) = ∑ k ∈ charges j, ∑ i ∈ row n j k, f i := by
  let u (i : Index n) := (axial_int i).choose
  have hu (i : Index n) : axial i = (u i:ℝ) := (axial_int i).choose_spec
  have ht (i : Index n) (hi : i ∈ shell n j) : u i ∈ charges j := by
    have h := shell_bound hi
    rw [hu,abs_le] at h
    rw [charges,Finset.mem_Icc]
    exact_mod_cast h
  rw [←Finset.sum_fiberwise_of_maps_to ht f]
  apply Finset.sum_congr rfl
  intro k _
  have he : (shell n j).filter (fun i => u i = k) = row n j k := by
    ext i
    simp only [row,Finset.mem_filter,hu,Int.cast_inj]
  rw [he]

theorem decompose (n : ℕ) (F : ℝ → ℝ → ℝ) :
    (∑ i : Index n, F (radial i) (axial i)) =
      ∑ j ∈ Finset.range (n+1), copies n j * ∑ k ∈ charges j, F (spin j) k := by
  rw [sum_shells]
  apply Finset.sum_congr rfl
  intro j _
  rw [sum_rows,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have h (i : Index n) (hi : i ∈ row n j k) : F (radial i) (axial i) = F (spin j) k := by
    rw [(row_mem.mp hi).1,(row_mem.mp hi).2]
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,row_count n j k hk]

end Squeezing.Layer.Thermal
