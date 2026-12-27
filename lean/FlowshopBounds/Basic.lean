/-
  FlowshopBounds/Basic.lean
  Core two-machine permutation flow shop F2 || Lex(C_max, Σ C_j) definitions:
  - Bijections (permutations) on `Fin n`
  - Single-insertion neighborhood `insertPerm` and `insertNeighbor`
  - Machine-1 / Machine-2 completion recurrences, makespan M, total flow time F
  - Makespan optimality and makespan-preserving insertion-local minima
-/
import FlowshopBounds.OrderedRing

namespace FlowshopBounds

/-- A permutation of `Fin n`, representing a schedule `π : position → job`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

namespace Perm

instance {n : Nat} : CoeFun (Perm n) (fun _ => Fin n → Fin n) := ⟨Perm.toFun⟩

def refl (n : Nat) : Perm n where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

def comp {n : Nat} (π σ : Perm n) : Perm n where
  toFun k := π (σ k)
  invFun k := σ.invFun (π.invFun k)
  left_inv k := by simp [π.left_inv, σ.left_inv]
  right_inv k := by simp [π.right_inv, σ.right_inv]

def symm {n : Nat} (π : Perm n) : Perm n where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv

theorem injective {n : Nat} (π : Perm n) {i j : Fin n} (h : π i = π j) : i = j := by
  have := congrArg π.invFun h
  simpa [π.left_inv] using this

/-- Position remapping on `Nat` for removing position `i` and reinserting at position `j`. -/
def insertPosVal (i j k : Nat) : Nat :=
  if i < j then
    if k < i then k
    else if k < j then k + 1
    else if k = j then i
    else k
  else if j < i then
    if k < j then k
    else if k = j then i
    else if k ≤ i then k - 1
    else k
  else k

theorem insertPosVal_lt {n i j k : Nat} (hi : i < n) (hj : j < n) (hk : k < n) :
    insertPosVal i j k < n := by
  unfold insertPosVal
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem insertPosVal_inv (i j k : Nat) :
    insertPosVal j i (insertPosVal i j k) = k := by
  unfold insertPosVal
  by_cases h1 : i < j
  · have h2 : ¬(j < i) := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hk1 : k < i
    · simp only [hk1, ↓reduceIte]
    · by_cases hk2 : k < j
      · simp only [hk1, hk2, ↓reduceIte]
        have a : ¬(k + 1 < i) := by omega
        have b : ¬(k + 1 = i) := by omega
        have c : k + 1 ≤ j := by omega
        simp only [a, b, c, ↓reduceIte]; omega
      · by_cases hk3 : k = j
        · rw [if_neg hk1, if_neg hk2, if_pos hk3, if_neg (by omega), if_pos rfl, hk3]
        · simp only [hk1, hk2, hk3, ↓reduceIte]
          have a : ¬(k < i) := by omega
          have b : ¬(k = i) := by omega
          have c : ¬(k ≤ j) := by omega
          simp only [a, b, c, ↓reduceIte]
  · by_cases h2 : j < i
    · simp only [h1, h2, ↓reduceIte]
      by_cases hk1 : k < j
      · simp only [hk1, ↓reduceIte]
      · by_cases hk2 : k = j
        · rw [if_neg hk1, if_pos hk2, if_neg (by omega), if_neg (by omega), if_pos rfl, hk2]
        · by_cases hk3 : k ≤ i
          · simp only [hk1, hk2, hk3, ↓reduceIte]
            have a : ¬(k - 1 < j) := by omega
            have b : k - 1 < i := by omega
            simp only [a, b, ↓reduceIte]; omega
          · simp only [hk1, hk2, hk3, ↓reduceIte]
            have a : ¬(k < j) := by omega
            have b : ¬(k < i) := by omega
            have c : ¬(k = i) := by omega
            simp only [a, b, c, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte]

def insertPos {n : Nat} (i j k : Fin n) : Fin n :=
  ⟨insertPosVal i.val j.val k.val, insertPosVal_lt i.isLt j.isLt k.isLt⟩

theorem insertPos_inv {n : Nat} (i j k : Fin n) :
    insertPos j i (insertPos i j k) = k := by
  apply Fin.ext
  exact insertPosVal_inv i.val j.val k.val

def insertEquiv {n : Nat} (i j : Fin n) : Perm n where
  toFun := insertPos i j
  invFun := insertPos j i
  left_inv := insertPos_inv i j
  right_inv := insertPos_inv j i

/-- Remove job at position `i` and reinsert it at position `j`. -/
def insertNeighbor {n : Nat} (π : Perm n) (i j : Fin n) : Perm n :=
  π.comp (insertEquiv i j)

/-- Adjacent swap of positions `i` and `i + 1` (which is an insertion move). -/
theorem insertPos_adj {n : Nat} (i : Fin n) (hi : i.val + 1 < n) (k : Fin n) :
    insertPos i ⟨i.val + 1, hi⟩ k =
      if k.val = i.val then ⟨i.val + 1, hi⟩
      else if k.val = i.val + 1 then i
      else k := by
  apply Fin.ext
  change insertPosVal i.val (i.val + 1) k.val = _
  unfold insertPosVal
  by_cases h1 : k.val = i.val
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos h1]
    dsimp; omega
  · by_cases h2 : k.val = i.val + 1
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h2, if_neg h1, if_pos h2]
    · rw [if_pos (by omega), if_neg h1]
      by_cases h3 : k.val < i.val
      · rw [if_pos h3, if_neg h2]
      · rw [if_neg h3, if_neg (by omega), if_neg h2, if_neg h2]

end Perm

/-! ### Two-Machine Permutation Flow Shop Instance and Objective Functions -/

structure FlowShop (R : Type) (n : Nat) where
  a : Fin n → R
  b : Fin n → R

section Schedule

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

noncomputable def rmax (x y : R) : R :=
  @ite R (x ≤ y) (Classical.propDecidable _) y x

theorem le_rmax_left (x y : R) : x ≤ rmax x y := by
  unfold rmax
  split
  · assumption
  · exact le_refl x

theorem le_rmax_right (x y : R) : y ≤ rmax x y := by
  unfold rmax
  split
  · exact le_refl y
  · rename_i h
    rcases le_total x y with hxy | hyx
    · exact absurd hxy h
    · exact hyx

theorem rmax_eq_left {x y : R} (h : y ≤ x) : rmax x y = x := by
  unfold rmax
  split
  · rename_i hxy
    exact le_antisymm h hxy
  · rfl

theorem rmax_eq_right {x y : R} (h : x ≤ y) : rmax x y = y := by
  unfold rmax
  split
  · rfl
  · rename_i h'
    exact absurd h h'

/-- Machine-1 completion time of position `k` (0-indexed). -/
def m1Comp {n : Nat} (inst : FlowShop R n) (π : Perm n) : Fin n → R :=
  fun k => sumFin (fun i : Fin (k.val + 1) => inst.a (π ⟨i.val, by omega⟩))

/-- Machine-2 completion time of position `k` (0-indexed), defined by recursion on `k.val`. -/
noncomputable def m2CompAux {n : Nat} (inst : FlowShop R n) (π : Perm n) :
    (k : Nat) → (hk : k < n) → R
  | 0, hk => inst.a (π ⟨0, hk⟩) + inst.b (π ⟨0, hk⟩)
  | k + 1, hk =>
    rmax (m1Comp inst π ⟨k + 1, hk⟩) (m2CompAux inst π k (by omega)) + inst.b (π ⟨k + 1, hk⟩)

noncomputable def m2Comp {n : Nat} (inst : FlowShop R n) (π : Perm n) (k : Fin n) : R :=
  m2CompAux inst π k.val k.isLt

/-- Makespan M(π) = C_{n-1}(π) (0 for n = 0). -/
noncomputable def makespan {n : Nat} (inst : FlowShop R n) (π : Perm n) : R :=
  match n with
  | 0 => 0
  | m + 1 => m2Comp inst π (Fin.last m)

/-- Total machine-2 completion time F(π) = Σ_{k=0}^{n-1} C_k(π). -/
noncomputable def totalFlow {n : Nat} (inst : FlowShop R n) (π : Perm n) : R :=
  sumFin (fun k : Fin n => m2Comp inst π k)

/-- `π` attains minimum makespan across all permutations. -/
def isMakespanOptimal {n : Nat} (inst : FlowShop R n) (π : Perm n) : Prop :=
  ∀ σ : Perm n, makespan inst π ≤ makespan inst σ

/-- `π` is a makespan-preserving insertion-local minimum. -/
def isInsertLocalMin {n : Nat} (inst : FlowShop R n) (π : Perm n) : Prop :=
  isMakespanOptimal inst π ∧
  ∀ i j : Fin n, isMakespanOptimal inst (π.insertNeighbor i j) →
    totalFlow inst π ≤ totalFlow inst (π.insertNeighbor i j)

/-- `π` is a global lexicographic optimum (M*, F*). -/
def isLexOptimal {n : Nat} (inst : FlowShop R n) (π : Perm n) : Prop :=
  isMakespanOptimal inst π ∧
  ∀ σ : Perm n, isMakespanOptimal inst σ → totalFlow inst π ≤ totalFlow inst σ

theorem m1Comp_zero {n : Nat} (hn : 0 < n) (inst : FlowShop R n) (π : Perm n) :
    m1Comp inst π ⟨0, hn⟩ = inst.a (π ⟨0, hn⟩) := by
  unfold m1Comp
  simp only [sumFin_succ, sumFin_zero, zero_add]
  rfl

theorem m1Comp_succ {n : Nat} (inst : FlowShop R n) (π : Perm n) (k : Nat) (hk : k + 1 < n) :
    m1Comp inst π ⟨k + 1, hk⟩ = m1Comp inst π ⟨k, by omega⟩ + inst.a (π ⟨k + 1, hk⟩) := by
  unfold m1Comp
  rw [sumFin_succ]
  rfl

end Schedule

end FlowshopBounds
