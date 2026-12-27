/-
  FlowshopBounds/FMD.lean
  First-Machine Dominance (min_j a_j ≥ max_j b_j):
  - Proposition 1: Exact closed-form formulas for C_k, M(π), F(π), and makespan optimality
  - Lemma 1: Prefix sorting & eligible-endpoint insertion inequality for insertion-local minima
  - Exact 5-term finite layer-cake identity (pure finite algebra over any LinearOrderedCommRing)
  - Theorem 1: 7 * F(π*) - 5 * F(π) ≥ 2 * Σ b_j + n*(n+1)*a_min > 0
    (equivalently F(π) / F(π*) < 7/5 and (F(π) - F(π*)) / F(π) < 2/7 in any ordered field)
-/
import FlowshopBounds.PermSum

namespace FlowshopBounds

section NatTriHelpers

theorem nat_tri_succ (r : Nat) :
    r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 2) / 2 := by
  have h1 : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem nat_tri3_succ (r : Nat) :
    r * (r + 3) / 2 + (r + 2) = (r + 1) * (r + 4) / 2 := by
  have h1 : (r + 1) * (r + 4) = r * (r + 3) + 2 * (r + 2) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem nat_tri3_plus_one (r : Nat) :
    r * (r + 3) / 2 + 1 = (r + 1) * (r + 2) / 2 := by
  have h1 : (r + 1) * (r + 2) = r * (r + 3) + 2 * 1 := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
  rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem nat_two_mul_tri (r : Nat) :
    2 * (r * (r + 1) / 2) = r * (r + 1) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

theorem nat_two_mul_tri3 (r : Nat) :
    2 * (r * (r + 3) / 2) = r * (r + 3) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have h1 : (k + 1) * (k + 4) = k * (k + 3) + 2 * (k + 2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.mul_add, ih]

theorem nat_75_sq (r : Nat) (hr : 2 ≤ r) :
    5 * (r * (r + 3) / 2) + (r - 2) * (r - 2) = 7 * (r * (r + 1) / 2) + 4 := by
  have h1 := nat_two_mul_tri r
  have h2 := nat_two_mul_tri3 r
  have hadd : (r - 2) + 2 = r := Nat.sub_add_cancel hr
  have h3 : (r - 2) * (r - 2) + 4 * r = r * r + 4 := by
    have hsq : r * r = ((r - 2) + 2) * ((r - 2) + 2) := by rw [hadd]
    rw [hsq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  have h4 : r * (r + 3) = r * r + 3 * r := by rw [Nat.mul_add, Nat.mul_comm r 3]
  have h5 : r * (r + 1) = r * r + r := by rw [Nat.mul_add, Nat.mul_one]
  omega

end NatTriHelpers

section FMD

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

/-- First-machine dominance: every machine-2 time is ≤ every machine-1 time. -/
def isFMD {n : Nat} (inst : FlowShop R n) : Prop :=
  ∀ j k : Fin n, inst.b j ≤ inst.a k

/-! ### Proposition 1: Closed-form FMD formulas -/

theorem fmd_m2CompAux {n : Nat} (inst : FlowShop R n) (hFMD : isFMD inst) (π : Perm n)
    (k : Nat) (hk : k < n) :
    m2CompAux inst π k hk = m1Comp inst π ⟨k, hk⟩ + inst.b (π ⟨k, hk⟩) := by
  induction k with
  | zero =>
    unfold m2CompAux
    rw [m1Comp_zero hk]
  | succ j ih =>
    unfold m2CompAux
    rw [ih (by omega), m1Comp_succ inst π j hk]
    have hle : m1Comp inst π ⟨j, by omega⟩ + inst.b (π ⟨j, by omega⟩) ≤
        m1Comp inst π ⟨j, by omega⟩ + inst.a (π ⟨j + 1, hk⟩) :=
      add_le_add_left (hFMD _ _) _
    rw [rmax_eq_left hle]

theorem fmd_m2Comp {n : Nat} (inst : FlowShop R n) (hFMD : isFMD inst) (π : Perm n) (k : Fin n) :
    m2Comp inst π k = m1Comp inst π k + inst.b (π k) :=
  fmd_m2CompAux inst hFMD π k.val k.isLt

theorem fmd_makespan {m : Nat} (inst : FlowShop R (m + 1)) (hFMD : isFMD inst) (π : Perm (m + 1)) :
    makespan inst π = sumFin inst.a + inst.b (π (Fin.last m)) := by
  change m2Comp inst π (Fin.last m) = sumFin inst.a + inst.b (π (Fin.last m))
  rw [fmd_m2Comp inst hFMD π (Fin.last m)]
  congr 1
  unfold m1Comp
  have h1 : sumFin (fun i : Fin ((Fin.last m).val + 1) => inst.a (π ⟨i.val, by omega⟩)) =
      sumFin (fun i : Fin (m + 1) => inst.a (π i)) :=
    sumFin_congr (fun _ => rfl)
  rw [h1, sumFin_perm inst.a π]

theorem fmd_totalFlow {n : Nat} (inst : FlowShop R n) (hFMD : isFMD inst) (π : Perm n) :
    totalFlow inst π =
      sumFin (fun k : Fin n => natCast (n - k.val) * inst.a (π k)) + sumFin inst.b := by
  unfold totalFlow
  have h1 : sumFin (fun k : Fin n => m2Comp inst π k) =
      sumFin (fun k : Fin n => m1Comp inst π k + inst.b (π k)) :=
    sumFin_congr (fun k => fmd_m2Comp inst hFMD π k)
  rw [h1, sumFin_add, sumFin_perm inst.b π]
  congr 1
  unfold m1Comp
  exact sumFin_prefix_sums (fun k : Fin n => inst.a (π k))

theorem fmd_makespanOptimal_iff {m : Nat} (inst : FlowShop R (m + 1)) (hFMD : isFMD inst)
    (π : Perm (m + 1)) :
    isMakespanOptimal inst π ↔ ∀ j : Fin (m + 1), inst.b (π (Fin.last m)) ≤ inst.b j := by
  constructor
  · intro hopt j
    let σ := π.comp (swapPerm (π.invFun j) (Fin.last m))
    have hle := hopt σ
    rw [fmd_makespan inst hFMD π, fmd_makespan inst hFMD σ] at hle
    have hσlast : σ (Fin.last m) = j := by
      change π (swapFun (π.invFun j) (Fin.last m) (Fin.last m)) = j
      unfold swapFun
      by_cases hp : Fin.last m = π.invFun j
      · rw [if_pos hp]; exact (congrArg π hp).trans (π.right_inv j)
      · rw [if_neg hp, if_pos rfl]; exact π.right_inv j
    rw [hσlast] at hle
    have h2 := add_le_add_left hle (-(sumFin inst.a))
    rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h2
    exact h2
  · intro hmin σ
    rw [fmd_makespan inst hFMD π, fmd_makespan inst hFMD σ]
    exact add_le_add_left (hmin (σ (Fin.last m))) _

/-! ### Rearrangement inequality for weighted sums -/

theorem weighted_swap_diff {n : Nat} (f : Fin n → R) (u v : Fin n) (huv : u.val < v.val) :
    sumFin (fun k : Fin n => natCast (n - k.val) * f (swapFun u v k)) +
      natCast (v.val - u.val) * f u =
    sumFin (fun k : Fin n => natCast (n - k.val) * f k) +
      natCast (v.val - u.val) * f v := by
  have hne : u ≠ v := fun h => by have := congrArg Fin.val h; omega
  have hvu : v ≠ u := fun h => hne h.symm
  let g : Fin n → R := fun k => natCast (n - k.val) * f k
  have hstep : (fun k : Fin n => natCast (n - k.val) * f (swapFun u v k)) =
      updateFin (updateFin g u (natCast (n - u.val) * f v)) v (natCast (n - v.val) * f u) := by
    funext k
    unfold swapFun updateFin g
    by_cases hkv : k = v
    · subst hkv; simp [hvu]
    · by_cases hku : k = u
      · subst hku; simp [hkv]
      · simp [hku, hkv]
  rw [hstep]
  have h1 := sumFin_update (updateFin g u (natCast (n - u.val) * f v)) v (natCast (n - v.val) * f u)
  have h1v : updateFin g u (natCast (n - u.val) * f v) v = natCast (n - v.val) * f v := by
    unfold updateFin g; simp [hvu]
  rw [h1v] at h1
  have h2 := sumFin_update g u (natCast (n - u.val) * f v)
  have hgu : g u = natCast (n - u.val) * f u := rfl
  rw [hgu] at h2
  have hsplit : n - u.val = (n - v.val) + (v.val - u.val) := by
    have := v.isLt; omega
  have hnu_u : natCast (n - u.val) * f u =
      natCast (n - v.val) * f u + natCast (v.val - u.val) * f u := by
    rw [hsplit, natCast_add, right_distrib]
  have hnu_v : natCast (n - u.val) * f v =
      natCast (n - v.val) * f v + natCast (v.val - u.val) * f v := by
    rw [hsplit, natCast_add, right_distrib]
  apply add_right_cancel (c := natCast (n - v.val) * f v)
  calc sumFin (updateFin (updateFin g u (natCast (n - u.val) * f v)) v (natCast (n - v.val) * f u)) +
         natCast (v.val - u.val) * f u + natCast (n - v.val) * f v
      = (sumFin (updateFin (updateFin g u (natCast (n - u.val) * f v)) v (natCast (n - v.val) * f u)) +
         natCast (n - v.val) * f v) + natCast (v.val - u.val) * f u := by
        rw [add_assoc, add_comm (natCast (v.val - u.val) * f u), ← add_assoc]
    _ = (sumFin (updateFin g u (natCast (n - u.val) * f v)) + natCast (n - v.val) * f u) +
         natCast (v.val - u.val) * f u := by rw [h1]
    _ = sumFin (updateFin g u (natCast (n - u.val) * f v)) + natCast (n - u.val) * f u := by
        rw [add_assoc, ← hnu_u]
    _ = sumFin g + natCast (n - u.val) * f v := h2
    _ = sumFin g + (natCast (n - v.val) * f v + natCast (v.val - u.val) * f v) := by rw [hnu_v]
    _ = sumFin g + natCast (v.val - u.val) * f v + natCast (n - v.val) * f v := by
        rw [add_comm (natCast (n - v.val) * f v), ← add_assoc]

theorem rearrangement_sorted_le {n : Nat} (f : Fin n → R) (τ : Perm n)
    (hsort : ∀ i j : Fin n, i.val ≤ j.val → f (τ i) ≤ f (τ j)) :
    sumFin (fun k : Fin n => natCast (n - k.val) * f (τ k)) ≤
    sumFin (fun k : Fin n => natCast (n - k.val) * f k) := by
  induction n with
  | zero => exact le_refl 0
  | succ m ih =>
    let u := τ (Fin.last m)
    have hmax : ∀ k : Fin (m + 1), f k ≤ f u := by
      intro k
      have hk := hsort (τ.invFun k) (Fin.last m) (by have := (τ.invFun k).isLt; simp; omega)
      rw [τ.right_inv k] at hk
      exact hk
    let f' : Fin (m + 1) → R := fun k => f (swapFun u (Fin.last m) k)
    have hf'_le : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f' k) ≤
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) := by
      by_cases hu : u = Fin.last m
      · have heq : f' = f := by
          funext k; unfold f' swapFun; rw [hu]
          by_cases h : k = Fin.last m <;> simp [h]
        rw [heq]; exact le_refl _
      · have hult : u.val < (Fin.last m).val := by
          have := u.isLt
          have : u.val ≠ m := fun h => hu (Fin.ext h)
          simp; omega
        have hdiff := weighted_swap_diff f u (Fin.last m) hult
        have hle_term : natCast ((Fin.last m).val - u.val) * f (Fin.last m) ≤
            natCast ((Fin.last m).val - u.val) * f u :=
          mul_le_mul_of_nonneg_left (hmax (Fin.last m)) (natCast_nonneg _)
        have hsum_le : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f' k) +
            natCast ((Fin.last m).val - u.val) * f u ≤
            sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) +
            natCast ((Fin.last m).val - u.val) * f u := by
          rw [hdiff]
          exact add_le_add_left hle_term _
        have hcancel := add_le_add_right hsum_le (-(natCast ((Fin.last m).val - u.val) * f u))
        rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at hcancel
        exact hcancel
    let σ := (swapPerm u (Fin.last m)).comp τ
    have hσeq : ∀ k, f' (σ k) = f (τ k) := by
      intro k
      change f (swapFun u (Fin.last m) (swapFun u (Fin.last m) (τ k))) = f (τ k)
      rw [swapFun_inv]
    have hσlast : σ (Fin.last m) = Fin.last m := by
      change swapFun u (Fin.last m) u = Fin.last m
      unfold swapFun; simp
    have hσlt : ∀ i : Fin m, (σ i.castSucc).val < m := by
      intro i
      have hne : σ i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := σ.injective (heq.trans hσlast.symm)
        have h2 := congrArg Fin.val h1
        simp at h2; omega
      have := (σ i.castSucc).isLt
      have : (σ i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    have hσinvlt : ∀ i : Fin m, (σ.invFun i.castSucc).val < m := by
      intro i
      have hne : σ.invFun i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := congrArg σ heq
        rw [σ.right_inv, hσlast] at h1
        have h2 := congrArg Fin.val h1
        simp at h2; omega
      have := (σ.invFun i.castSucc).isLt
      have : (σ.invFun i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    let τ' : Perm m := {
      toFun := fun i => ⟨(σ i.castSucc).val, hσlt i⟩
      invFun := fun i => ⟨(σ.invFun i.castSucc).val, hσinvlt i⟩
      left_inv := fun i => by apply Fin.ext; dsimp; rw [σ.left_inv]; rfl
      right_inv := fun i => by apply Fin.ext; dsimp; rw [σ.right_inv]; rfl
    }
    have hsort' : ∀ i j : Fin m, i.val ≤ j.val → f' (τ' i).castSucc ≤ f' (τ' j).castSucc := by
      intro i j hij
      have hi : (τ' i).castSucc = σ i.castSucc := Fin.ext rfl
      have hj : (τ' j).castSucc = σ j.castSucc := Fin.ext rfl
      rw [hi, hj, hσeq, hσeq]
      exact hsort i.castSucc j.castSucc hij
    have hih := ih (fun i : Fin m => f' i.castSucc) τ' hsort'
    have hdecomp : ∀ g : Fin (m + 1) → R,
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * g k) =
        sumFin (fun i : Fin m => natCast (m - i.val) * g i.castSucc) +
        sumFin (fun i : Fin m => g i.castSucc) + g (Fin.last m) := by
      intro g
      rw [sumFin_succ (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * g k)]
      have hlast : natCast (m + 1 - (Fin.last m).val) * g (Fin.last m) = g (Fin.last m) := by
        have : m + 1 - (Fin.last m).val = 1 := by simp
        rw [this, natCast_succ, natCast_zero, zero_add, one_mul]
      rw [hlast]
      congr 1
      rw [← sumFin_add]
      apply sumFin_congr
      intro i
      have hsub : m + 1 - i.castSucc.val = (m - i.val) + 1 := by
        have := i.isLt; simp; omega
      rw [hsub, natCast_succ, right_distrib, one_mul]
    have hsum_eq : sumFin (fun i : Fin m => f' (τ' i).castSucc) =
        sumFin (fun i : Fin m => f' i.castSucc) :=
      sumFin_perm (fun i : Fin m => f' i.castSucc) τ'
    have hlhs : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (τ k)) =
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f' (σ k)) :=
      sumFin_congr (fun k => by rw [hσeq])
    rw [hlhs, hdecomp (fun k => f' (σ k)), hσlast]
    have h1 : sumFin (fun i : Fin m => natCast (m - i.val) * f' (σ i.castSucc)) =
        sumFin (fun i : Fin m => natCast (m - i.val) * f' (τ' i).castSucc) :=
      sumFin_congr (fun i => by congr 1)
    have h2 : sumFin (fun i : Fin m => f' (σ i.castSucc)) =
        sumFin (fun i : Fin m => f' (τ' i).castSucc) :=
      sumFin_congr (fun i => by congr 1)
    rw [h1, h2, hsum_eq]
    have hstep_le : sumFin (fun i : Fin m => natCast (m - i.val) * f' (τ' i).castSucc) +
        sumFin (fun i : Fin m => f' i.castSucc) + f' (Fin.last m) ≤
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f' k) := by
      rw [hdecomp f']
      exact add_le_add_right (add_le_add_right hih _) _
    exact le_trans hstep_le hf'_le

/-! ### Lemma 1: Prefix sorting and last-position insertion inequality -/

theorem fmd_localMin_prefix_adj {m : Nat} (inst : FlowShop R (m + 1)) (hFMD : isFMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π)
    (i : Fin m) (hi : i.val + 1 < m) :
    inst.a (π i.castSucc) ≤ inst.a (π ⟨i.val + 1, by omega⟩) := by
  let i0 : Fin (m + 1) := i.castSucc
  have hi0 : i0.val + 1 < m + 1 := by dsimp [i0]; omega
  let i1 : Fin (m + 1) := ⟨i0.val + 1, hi0⟩
  let π' := π.insertNeighbor i0 i1
  have hπ'_eq : ∀ k : Fin (m + 1), π' k = π (swapFun i0 i1 k) := by
    intro k
    change π (Perm.insertPos i0 i1 k) = π (swapFun i0 i1 k)
    rw [Perm.insertPos_adj i0 hi0 k]
    congr 1
    unfold swapFun
    by_cases h1 : k = i0
    · rw [h1, if_pos rfl, if_pos rfl]
    · by_cases h2 : k = i1
      · have hne : i1.val ≠ i0.val := by dsimp [i0, i1]; omega
        rw [h2, if_neg hne, if_pos rfl, if_neg (fun h => hne (congrArg Fin.val h)), if_pos rfl]
      · have hne1 : k.val ≠ i0.val := fun h => h1 (Fin.ext h)
        have hne2 : k.val ≠ i0.val + 1 := fun h => h2 (Fin.ext h)
        rw [if_neg hne1, if_neg hne2, if_neg h1, if_neg h2]
  have hπ'_last : π' (Fin.last m) = π (Fin.last m) := by
    rw [hπ'_eq]
    unfold swapFun
    have h1 : Fin.last m ≠ i0 := fun h => by have := congrArg Fin.val h; simp [i0] at this; omega
    have h2 : Fin.last m ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this; omega
    simp [h1, h2]
  have hπ'_opt : isMakespanOptimal inst π' := by
    rw [fmd_makespanOptimal_iff inst hFMD π']
    rw [hπ'_last]
    exact (fmd_makespanOptimal_iff inst hFMD π).mp hloc.1
  have hle := hloc.2 i0 i1 hπ'_opt
  rw [fmd_totalFlow inst hFMD π, fmd_totalFlow inst hFMD π'] at hle
  have hle' := add_le_add_right hle (-(sumFin inst.b))
  rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at hle'
  have hsum_eq : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π' k)) =
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π (swapFun i0 i1 k))) :=
    sumFin_congr (fun k => by rw [hπ'_eq])
  rw [hsum_eq] at hle'
  have hdiff := weighted_swap_diff (fun k => inst.a (π k)) i0 i1 (by simp [i0, i1])
  have hsub1 : i1.val - i0.val = 1 := by simp [i0, i1]
  rw [hsub1, natCast_succ, natCast_zero, zero_add, one_mul, one_mul] at hdiff
  have h2 := add_le_add_right hle' (inst.a (π i0))
  rw [hdiff] at h2
  have h3 := add_le_add_left h2 (-(sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π k))))
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h3
  exact h3

theorem fmd_localMin_prefix_sorted {m : Nat} (inst : FlowShop R (m + 1)) (hFMD : isFMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π) :
    ∀ i j : Fin m, i.val ≤ j.val → inst.a (π i.castSucc) ≤ inst.a (π j.castSucc) := by
  intro i j hij
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  dsimp at hij
  have hstep : ∀ d : Nat, ∀ h : iv + d < m,
      inst.a (π ⟨iv, by omega⟩) ≤ inst.a (π ⟨iv + d, by omega⟩) := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d' ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := fmd_localMin_prefix_adj inst hFMD π hloc ⟨iv + d', by omega⟩ (by dsimp; omega)
      exact le_trans h1 h2
  have heq : iv + (jv - iv) = jv := Nat.add_sub_of_le hij
  have hres := hstep (jv - iv) (by omega)
  have hcast : (⟨iv + (jv - iv), by omega⟩ : Fin (m + 1)) = ⟨jv, by omega⟩ := Fin.ext heq
  rw [hcast] at hres
  exact hres

theorem insertPosVal_step (q m k : Nat) (hq : q < m) (hk : k ≤ m) :
    Perm.insertPosVal q m k =
      let v := Perm.insertPosVal (q + 1) m k
      if v = q then q + 1 else if v = q + 1 then q else v := by
  dsimp only
  have hlhs : Perm.insertPosVal q m k =
      if k < q then k else if k < m then k + 1 else q := by
    unfold Perm.insertPosVal
    rw [if_pos hq]
    by_cases h1 : k < q
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : k < m
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, if_pos (by omega)]
  have hrhs : Perm.insertPosVal (q + 1) m k =
      if q + 1 < m then
        if k < q + 1 then k else if k < m then k + 1 else q + 1
      else k := by
    unfold Perm.insertPosVal
    by_cases hqm : q + 1 < m
    · rw [if_pos hqm, if_pos hqm]
      by_cases h1 : k < q + 1
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : k < m
        · rw [if_pos h2, if_pos h2]
        · rw [if_neg h2, if_neg h2, if_pos (by omega)]
    · rw [if_neg hqm, if_neg hqm, if_neg (by omega)]
  rw [hlhs, hrhs]
  repeat (first | split | omega)

theorem weighted_insert_last_diff {m : Nat} (f : Fin (m + 1) → R) (p : Fin m) :
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos p.castSucc (Fin.last m) k)) -
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) =
    sumFin (fun k : Fin (m + 1) => if p.val < k.val then f k - f p.castSucc else 0) := by
  obtain ⟨pv, hpv⟩ := p
  have haux : ∀ (d : Nat) (f : Fin (m + 1) → R) (q : Nat) (hq : q + d = m),
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos ⟨q, by omega⟩ (Fin.last m) k)) -
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) =
      sumFin (fun k : Fin (m + 1) => if q < k.val then f k - f ⟨q, by omega⟩ else 0) := by
    intro d
    induction d with
    | zero =>
      intro f q hq
      have hqlast : (⟨q, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
      have hlhs : (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos ⟨q, by omega⟩ (Fin.last m) k)) =
          (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) := by
        funext k; congr 2; rw [hqlast]
        apply Fin.ext; change Perm.insertPosVal m m k.val = k.val
        unfold Perm.insertPosVal; simp
      rw [hlhs, sub_self_eq_zero]
      symm
      have hzero : sumFin (fun k : Fin (m + 1) => if q < k.val then f k - f ⟨q, by omega⟩ else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k
        rw [if_neg (by have := k.isLt; omega)]
      rw [hzero, sumFin_const, mul_zero]
    | succ d' ih =>
      intro f q hq
      let q0 : Fin (m + 1) := ⟨q, by omega⟩
      let q1 : Fin (m + 1) := ⟨q + 1, by omega⟩
      let f1 : Fin (m + 1) → R := fun k => f (swapFun q0 q1 k)
      have hcomp : ∀ k : Fin (m + 1),
          f (Perm.insertPos q0 (Fin.last m) k) = f1 (Perm.insertPos q1 (Fin.last m) k) := by
        intro k
        unfold f1
        congr 1
        apply Fin.ext
        have hstep := insertPosVal_step q m k.val (by omega) (by have := k.isLt; omega)
        change Perm.insertPosVal q m k.val = (swapFun q0 q1 (Perm.insertPos q1 (Fin.last m) k)).val
        rw [hstep]
        let v := Perm.insertPos q1 (Fin.last m) k
        have hv : v.val = Perm.insertPosVal (q + 1) m k.val := rfl
        rw [← hv]
        unfold swapFun
        by_cases h1 : v = q0
        · rw [if_pos h1, if_pos (congrArg Fin.val h1)]
        · have h1' : v.val ≠ q := fun h => h1 (Fin.ext h)
          rw [if_neg h1, if_neg h1']
          by_cases h2 : v = q1
          · rw [if_pos h2, if_pos (congrArg Fin.val h2)]
          · have h2' : v.val ≠ q + 1 := fun h => h2 (Fin.ext h)
            rw [if_neg h2, if_neg h2']
      have hih := ih f1 (q + 1) (by omega)
      have hswap := weighted_swap_diff f q0 q1 (by dsimp [q0, q1]; omega)
      have hsub1 : q1.val - q0.val = 1 := by dsimp [q0, q1]; omega
      rw [hsub1, natCast_succ, natCast_zero, zero_add, one_mul, one_mul] at hswap
      have hswap_sub : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) -
          sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) = f q1 - f q0 := by
        apply add_right_cancel (c := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0)
        calc (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) -
               sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k)) +
               (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0)
            = sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k) + f q0 := by
              rw [← add_assoc, sub_add_cancel]
          _ = sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q1 := hswap
          _ = (f q1 - f q0) + (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k) + f q0) := by
              rw [add_comm (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k)) (f q0),
                  ← add_assoc, sub_add_cancel, add_comm]
      have hS0 : sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f (Perm.insertPos q0 (Fin.last m) k)) =
          sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 (Perm.insertPos q1 (Fin.last m) k)) :=
        sumFin_congr (fun k => by rw [hcomp])
      rw [hS0]
      have hteles : ∀ a b c : R, a - c = (a - b) + (b - c) := by
        intro a b c
        simp only [sub_eq_add_neg]
        rw [add_assoc, ← add_assoc (-b) b (-c), add_left_neg, zero_add]
      rw [hteles _ (sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f1 k)) _, hih, hswap_sub]
      have hf1q1 : f1 q1 = f q0 := by
        unfold f1 swapFun
        have hne : q1 ≠ q0 := fun h => by have := congrArg Fin.val h; dsimp [q0, q1] at this; omega
        rw [if_neg hne, if_pos rfl]
      have hsum_eq : sumFin (fun k : Fin (m + 1) => if q + 1 < k.val then f1 k - f1 q1 else 0) =
          sumFin (fun k : Fin (m + 1) => if q + 1 < k.val then f k - f q0 else 0) := by
        apply sumFin_congr; intro k
        by_cases hk : q + 1 < k.val
        · rw [if_pos hk, if_pos hk, hf1q1]
          have hf1k : f1 k = f k := by
            unfold f1 swapFun
            have a : k ≠ q0 := fun h => by have := congrArg Fin.val h; dsimp [q0] at this; omega
            have b : k ≠ q1 := fun h => by have := congrArg Fin.val h; dsimp [q1] at this; omega
            rw [if_neg a, if_neg b]
          rw [hf1k]
        · rw [if_neg hk, if_neg hk]
      rw [hsum_eq]
      have hupd : (fun k : Fin (m + 1) => if q < k.val then f k - f q0 else 0) =
          updateFin (fun k : Fin (m + 1) => if q + 1 < k.val then f k - f q0 else 0) q1 (f q1 - f q0) := by
        funext k; unfold updateFin
        by_cases hkq1 : k = q1
        · subst hkq1; simp [q1]
        · rw [if_neg hkq1]
          dsimp only
          have hne : k.val ≠ q + 1 := fun h => hkq1 (Fin.ext h)
          by_cases hk : q < k.val
          · have hk2 : q + 1 < k.val := by omega
            rw [if_pos hk, if_pos hk2]
          · have hk2 : ¬(q + 1 < k.val) := by omega
            rw [if_neg hk, if_neg hk2]
      rw [hupd]
      have hu := sumFin_update (fun k : Fin (m + 1) => if q + 1 < k.val then f k - f q0 else 0) q1 (f q1 - f q0)
      have hq1_zero : (if q + 1 < q1.val then f q1 - f q0 else (0 : R)) = 0 := by
        rw [if_neg (by dsimp [q1]; omega)]
      rw [hq1_zero, add_zero] at hu
      exact hu.symm
  exact haux (m - pv) f pv (by omega)

theorem fmd_localMin_insert_last {m : Nat} (inst : FlowShop R (m + 1)) (hFMD : isFMD inst)
    (π : Perm (m + 1)) (hloc : isInsertLocalMin inst π)
    (p : Fin m) (helig : ∀ j : Fin (m + 1), inst.b (π p.castSucc) ≤ inst.b j) :
    0 ≤ sumFin (fun k : Fin (m + 1) => if p.val < k.val then inst.a (π k) - inst.a (π p.castSucc) else 0) := by
  let π' := π.insertNeighbor p.castSucc (Fin.last m)
  have hπ'_last : π' (Fin.last m) = π p.castSucc := by
    change π (Perm.insertPos p.castSucc (Fin.last m) (Fin.last m)) = π p.castSucc
    congr 1; apply Fin.ext
    change Perm.insertPosVal p.val m m = p.val
    unfold Perm.insertPosVal
    have hp : p.val < m := p.isLt
    rw [if_pos hp, if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hπ'_opt : isMakespanOptimal inst π' := by
    rw [fmd_makespanOptimal_iff inst hFMD π', hπ'_last]
    exact helig
  have hle := hloc.2 p.castSucc (Fin.last m) hπ'_opt
  rw [fmd_totalFlow inst hFMD π, fmd_totalFlow inst hFMD π'] at hle
  have hle' := add_le_add_right hle (-(sumFin inst.b))
  rw [add_assoc, add_right_neg, add_zero, add_assoc, add_right_neg, add_zero] at hle'
  have hsub := sub_nonneg.mpr hle'
  change 0 ≤ sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π (Perm.insertPos p.castSucc (Fin.last m) k))) -
      sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π k)) at hsub
  rw [weighted_insert_last_diff (fun k => inst.a (π k)) p] at hsub
  exact hsub

/-! ### Exact 5-Term Finite Layer-Cake Identity and Theorem 1 -/

/-- Weight function of the sorted schedule placing `y idx` at the end. -/
def wFMD (m : Nat) (idx k : Fin (m + 1)) : R :=
  if k = idx then 1
  else if k.val < idx.val then natCast (m + 1 - k.val)
  else natCast (m + 2 - k.val)

theorem sumFin_wFMD_tail_nat (m : Nat) (idx : Fin (m + 1)) (t : Nat) (ht : t ≤ m) :
    sumFin (fun k : Fin (m + 1) => if t < k.val then wFMD (R := R) m idx k else 0) =
      if t < idx.val then natCast ((m - t) * (m - t + 1) / 2)
      else natCast ((m - t) * (m - t + 3) / 2) := by
  have haux : ∀ (r : Nat) (t : Nat) (ht : t + r = m),
      sumFin (fun k : Fin (m + 1) => if t < k.val then wFMD (R := R) m idx k else 0) =
        if t < idx.val then natCast (r * (r + 1) / 2)
        else natCast (r * (r + 3) / 2) := by
    intro r
    induction r with
    | zero =>
      intro t ht
      have htm : t = m := by omega
      rw [htm]
      have hzero : sumFin (fun k : Fin (m + 1) => if m < k.val then wFMD (R := R) m idx k else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k
        rw [if_neg (by have := k.isLt; omega)]
      rw [hzero, sumFin_const, mul_zero]
      have hneg : ¬(m < idx.val) := by have := idx.isLt; omega
      rw [if_neg hneg]; rfl
    | succ r' ih =>
      intro t ht
      let t1 : Fin (m + 1) := ⟨t + 1, by omega⟩
      have hupd : (fun k : Fin (m + 1) => if t < k.val then wFMD (R := R) m idx k else 0) =
          updateFin (fun k : Fin (m + 1) => if t + 1 < k.val then wFMD (R := R) m idx k else 0)
            t1 (wFMD (R := R) m idx t1) := by
        funext k; unfold updateFin
        by_cases hkt1 : k = t1
        · subst hkt1; simp [t1]
        · rw [if_neg hkt1]
          dsimp only
          have hne : k.val ≠ t + 1 := fun h => hkt1 (Fin.ext h)
          by_cases hk : t < k.val
          · have hk2 : t + 1 < k.val := by omega
            rw [if_pos hk, if_pos hk2]
          · have hk2 : ¬(t + 1 < k.val) := by omega
            rw [if_neg hk, if_neg hk2]
      rw [hupd]
      have hu := sumFin_update (fun k : Fin (m + 1) => if t + 1 < k.val then wFMD (R := R) m idx k else 0)
        t1 (wFMD (R := R) m idx t1)
      have ht1z : (if t + 1 < t1.val then wFMD (R := R) m idx t1 else 0) = 0 := by
        rw [if_neg (by dsimp [t1]; omega)]
      rw [ht1z, add_zero] at hu
      rw [hu, ih (t + 1) (by omega)]
      unfold wFMD
      by_cases h1 : t1 = idx
      · have htid : t < idx.val := by rw [← h1]; dsimp [t1]; omega
        have ht1id : ¬(t + 1 < idx.val) := by rw [← h1]; dsimp [t1]; omega
        rw [if_pos htid, if_neg ht1id, if_pos h1, ← natCast_succ, nat_tri3_plus_one r']
      · by_cases h2 : t1.val < idx.val
        · have htid : t < idx.val := by dsimp [t1] at h2; omega
          have ht1id : t + 1 < idx.val := by dsimp [t1] at h2; exact h2
          rw [if_pos htid, if_pos ht1id, if_neg h1, if_pos h2]
          have hsub : m + 1 - t1.val = r' + 1 := by dsimp [t1]; omega
          rw [hsub, ← natCast_add, nat_tri_succ r']
        · have htid : ¬(t < idx.val) := by
            have hne : t + 1 ≠ idx.val := fun h => h1 (Fin.ext h)
            dsimp [t1] at h2; omega
          have ht1id : ¬(t + 1 < idx.val) := by dsimp [t1] at h2; exact h2
          rw [if_neg htid, if_neg ht1id, if_neg h1, if_neg h2]
          have hsub : m + 2 - t1.val = r' + 2 := by dsimp [t1]; omega
          rw [hsub, ← natCast_add, nat_tri3_succ r']
  exact haux (m - t) t (by omega)

theorem sumFin_wFMD_total (m : Nat) (idx : Fin (m + 1)) :
    sumFin (wFMD (R := R) m idx) = natCast ((m + 1) * (m + 2) / 2) := by
  rw [sumFin_succ_front]
  have htail : sumFin (fun i : Fin m => wFMD (R := R) m idx i.succ) =
      sumFin (fun k : Fin (m + 1) => if 0 < k.val then wFMD (R := R) m idx k else 0) := by
    rw [sumFin_succ_front (fun k : Fin (m + 1) => if 0 < k.val then wFMD (R := R) m idx k else 0)]
    rw [if_neg (by simp), zero_add]
    apply sumFin_congr; intro i
    rw [if_pos (by simp)]
  rw [htail, sumFin_wFMD_tail_nat m idx 0 (Nat.zero_le m)]
  unfold wFMD
  by_cases h0 : (0 : Fin (m + 1)) = idx
  · have hneg : ¬(0 < idx.val) := by rw [← h0]; simp
    rw [if_pos h0, if_neg hneg, add_comm, ← natCast_succ]
    simp only [Nat.sub_zero]
    rw [nat_tri3_plus_one m]
  · have hpos : 0 < idx.val := by
      have hne : idx.val ≠ 0 := fun h => h0 (Fin.ext h.symm)
      omega
    have hpos' : (0 : Fin (m + 1)).val < idx.val := hpos
    rw [if_neg h0, if_pos hpos', if_pos hpos]
    have hsub : m + 1 - (0 : Fin (m + 1)).val = m + 1 := by simp
    rw [hsub, add_comm, ← natCast_add]
    simp only [Nat.sub_zero]
    rw [nat_tri_succ m]

/-- Moving the last job to a smaller index `j ≤ i` in a sorted array `y` cannot decrease `W(y, ·)`. -/
theorem wFMD_antitone {m : Nat} (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (i j : Fin (m + 1)) (hji : j.val ≤ i.val) :
    sumFin (fun k : Fin (m + 1) => wFMD m i k * y k) ≤
    sumFin (fun k : Fin (m + 1) => wFMD m j k * y k) := by
  rw [weighted_sum_telescope (wFMD (R := R) m i) y,
      weighted_sum_telescope (wFMD (R := R) m j) y,
      sumFin_wFMD_total m i, sumFin_wFMD_total m j]
  apply add_le_add_left
  apply sumFin_le_sumFin
  intro t
  have hδ : 0 ≤ y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩ :=
    sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  apply mul_le_mul_of_nonneg_right _ hδ
  rw [sumFin_wFMD_tail_nat m i t.val (by omega), sumFin_wFMD_tail_nat m j t.val (by omega)]
  let r := m - t.val
  by_cases h1 : t.val < j.val
  · rw [if_pos (by omega), if_pos h1]; exact le_refl _
  · by_cases h2 : t.val < i.val
    · rw [if_pos h2, if_neg h1]
      exact natCast_le_natCast (Nat.div_le_div_right (Nat.mul_le_mul_left r (by omega)))
    · rw [if_neg h2, if_neg h1]; exact le_refl _

/-- Lower bound on `W(y, idx)` in terms of `y 0`. -/
theorem wFMD_ge_base {m : Nat} (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (idx : Fin (m + 1)) :
    natCast ((m + 1) * (m + 2) / 2) * y 0 ≤
    sumFin (fun k : Fin (m + 1) => wFMD m idx k * y k) := by
  rw [weighted_sum_telescope (wFMD (R := R) m idx) y, sumFin_wFMD_total m idx]
  have hnonneg : 0 ≤ sumFin (fun t : Fin m =>
      sumFin (fun k : Fin (m + 1) => if t.val < k.val then wFMD (R := R) m idx k else 0) *
      (y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩)) := by
    apply sumFin_nonneg; intro t
    apply mul_nonneg
    · rw [sumFin_wFMD_tail_nat m idx t.val (by omega)]
      split <;> exact natCast_nonneg _
    · exact sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  have := add_le_add_left hnonneg (natCast ((m + 1) * (m + 2) / 2) * y 0)
  rw [add_zero] at this
  exact this

/-- **Exact 5-term finite layer-cake bound** on any sorted array `y : Fin (m+1) → R` with `i < j`:
    if `y j - y i ≤ Σ_{k > j} (y k - y j)`, then
    `natCast ((m+1)*(m+2)) * y 0 ≤ 7 * W(y, j) - 5 * W(y, i)`. -/
theorem fmd_sorted_layer_cake_bound {m : Nat} (y : Fin (m + 1) → R)
    (hsort : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b)
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (hloc : y j - y i ≤ sumFin (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0)) :
    natCast ((m + 1) * (m + 2)) * y 0 ≤
      natCast 7 * sumFin (fun k : Fin (m + 1) => wFMD m j k * y k) -
      natCast 5 * sumFin (fun k : Fin (m + 1) => wFMD m i k * y k) := by
  let δ : Fin m → R := fun t => y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩
  have hδ : ∀ t : Fin m, 0 ≤ δ t := fun t => sub_nonneg.mpr (hsort _ _ (by dsimp; omega))
  have hWj := weighted_sum_telescope (wFMD (R := R) m j) y
  have hWi := weighted_sum_telescope (wFMD (R := R) m i) y
  rw [sumFin_wFMD_total m j] at hWj
  rw [sumFin_wFMD_total m i] at hWi
  have hadd_sub : ∀ a b c : R, (a + b) - (a + c) = b - c := by
    intro a b c
    rw [sub_eq_add_neg, neg_add, add_assoc, ← add_assoc b (-a) (-c), add_comm b (-a),
        add_assoc (-a) b (-c), ← add_assoc a (-a), add_right_neg, zero_add, ← sub_eq_add_neg]
  have hgap_δ : y j - y i = sumFin (fun t : Fin m => if i.val ≤ t.val ∧ t.val < j.val then δ t else 0) := by
    have hj := fin_telescope y j
    have hi := fin_telescope y i
    rw [sumFin_prefix_indicator δ j.val (by omega)] at hj
    rw [sumFin_prefix_indicator δ i.val (by omega)] at hi
    have hdiff : y j - y i =
        sumFin (fun t : Fin m => if t.val < j.val then δ t else 0) -
        sumFin (fun t : Fin m => if t.val < i.val then δ t else 0) := by
      rw [hj, hi, hadd_sub]
    rw [hdiff, ← sumFin_sub]
    apply sumFin_congr; intro t
    by_cases h1 : t.val < i.val
    · have h2 : t.val < j.val := by omega
      have h3 : ¬(i.val ≤ t.val ∧ t.val < j.val) := by omega
      rw [if_pos h2, if_pos h1, if_neg h3, sub_self_eq_zero]
    · by_cases h2 : t.val < j.val
      · have h3 : i.val ≤ t.val ∧ t.val < j.val := by omega
        rw [if_pos h2, if_neg h1, if_pos h3, sub_eq_add_neg, neg_zero, add_zero]
      · have h3 : ¬(i.val ≤ t.val ∧ t.val < j.val) := by omega
        rw [if_neg h2, if_neg h1, if_neg h3, sub_self_eq_zero]
  have habove_δ : sumFin (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0) =
      sumFin (fun t : Fin m => if j.val ≤ t.val then natCast (m - t.val) * δ t else 0) := by
    have hstep1 : sumFin (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0) =
        sumFin (fun k : Fin (m + 1) =>
          sumFin (fun t : Fin m => if j.val ≤ t.val ∧ t.val < k.val then δ t else 0)) := by
      apply sumFin_congr; intro k
      by_cases hjk : j.val < k.val
      · rw [if_pos hjk]
        have hk := fin_telescope y k
        have hj := fin_telescope y j
        rw [sumFin_prefix_indicator δ k.val (by omega)] at hk
        rw [sumFin_prefix_indicator δ j.val (by omega)] at hj
        have hdiff : y k - y j =
            sumFin (fun t : Fin m => if t.val < k.val then δ t else 0) -
            sumFin (fun t : Fin m => if t.val < j.val then δ t else 0) := by
          rw [hk, hj, hadd_sub]
        rw [hdiff, ← sumFin_sub]
        apply sumFin_congr; intro t
        by_cases h1 : t.val < j.val
        · rw [if_pos (by omega), if_pos h1, if_neg (by omega), sub_self_eq_zero]
        · by_cases h2 : t.val < k.val
          · rw [if_pos h2, if_neg h1, if_pos (by omega), sub_eq_add_neg, neg_zero, add_zero]
          · rw [if_neg h2, if_neg h1, if_neg (by omega), sub_self_eq_zero]
      · rw [if_neg hjk]
        symm
        have hz : sumFin (fun t : Fin m => if j.val ≤ t.val ∧ t.val < k.val then δ t else 0) =
            sumFin (fun _ : Fin m => (0 : R)) := by
          apply sumFin_congr; intro t; rw [if_neg (by omega)]
        rw [hz, sumFin_const, mul_zero]
    rw [hstep1, sumFin_comm]
    apply sumFin_congr; intro t
    by_cases hjt : j.val ≤ t.val
    · rw [if_pos hjt]
      have hcnt : sumFin (fun k : Fin (m + 1) => if j.val ≤ t.val ∧ t.val < k.val then δ t else 0) =
          sumFin (fun k : Fin (m + 1) => if t.val < k.val then (1 : R) else 0) * δ t := by
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro k
        by_cases htk : t.val < k.val
        · rw [if_pos ⟨hjt, htk⟩, if_pos htk, one_mul]
        · rw [if_neg (fun h => htk h.2), if_neg htk, zero_mul]
      rw [hcnt]
      congr 1
      have hcount : ∀ (r q : Nat) (hq : q + r = m),
          sumFin (fun k : Fin (m + 1) => if q < k.val then (1 : R) else 0) = natCast r := by
        intro r
        induction r with
        | zero =>
          intro q hq
          have hz : sumFin (fun k : Fin (m + 1) => if q < k.val then (1 : R) else 0) =
              sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
            apply sumFin_congr; intro k; rw [if_neg (by have := k.isLt; omega)]
          rw [hz, sumFin_const, mul_zero]; rfl
        | succ r' ihr =>
          intro q hq
          let q1 : Fin (m + 1) := ⟨q + 1, by omega⟩
          have hupd : (fun k : Fin (m + 1) => if q < k.val then (1 : R) else 0) =
              updateFin (fun k : Fin (m + 1) => if q + 1 < k.val then (1 : R) else 0) q1 1 := by
            funext k; unfold updateFin
            by_cases hkq : k = q1
            · subst hkq; simp [q1]
            · rw [if_neg hkq]
              dsimp only
              have hne : k.val ≠ q + 1 := fun h => hkq (Fin.ext h)
              by_cases hk : q < k.val
              · have hk2 : q + 1 < k.val := by omega
                rw [if_pos hk, if_pos hk2]
              · have hk2 : ¬(q + 1 < k.val) := by omega
                rw [if_neg hk, if_neg hk2]
          rw [hupd]
          have hu := sumFin_update (fun k : Fin (m + 1) => if q + 1 < k.val then (1 : R) else 0) q1 1
          have hq1z : (if q + 1 < q1.val then (1 : R) else 0) = 0 := by rw [if_neg (by dsimp [q1]; omega)]
          rw [hq1z, add_zero] at hu
          rw [hu, ihr (q + 1) (by omega), natCast_succ]
      exact hcount (m - t.val) t.val (by have := t.isLt; omega)
    · rw [if_neg hjt]
      have hz : sumFin (fun k : Fin (m + 1) => if j.val ≤ t.val ∧ t.val < k.val then δ t else 0) =
          sumFin (fun _ : Fin (m + 1) => (0 : R)) := by
        apply sumFin_congr; intro k; rw [if_neg (fun h => hjt h.1)]
      rw [hz, sumFin_const, mul_zero]
  rw [hWj, hWi, left_distrib, left_distrib]
  have hconst : natCast 7 * (natCast ((m + 1) * (m + 2) / 2) * y 0) -
      natCast 5 * (natCast ((m + 1) * (m + 2) / 2) * y 0) =
      natCast ((m + 1) * (m + 2)) * y 0 := by
    rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul]
    have h75 : (natCast (7 * ((m + 1) * (m + 2) / 2)) : R) - natCast (5 * ((m + 1) * (m + 2) / 2)) =
        natCast ((m + 1) * (m + 2)) := by
      have h2 := nat_two_mul_tri (m + 1)
      have hnat : 5 * ((m + 1) * (m + 2) / 2) + (m + 1) * (m + 2) = 7 * ((m + 1) * (m + 2) / 2) := by
        rw [← h2]; omega
      rw [← hnat, natCast_add, add_comm, add_sub_cancel]
    rw [h75]
  have hsum_nonneg : 0 ≤
      natCast 7 * sumFin (fun t : Fin m =>
        sumFin (fun k : Fin (m + 1) => if t.val < k.val then wFMD (R := R) m j k else 0) * δ t) -
      natCast 5 * sumFin (fun t : Fin m =>
        sumFin (fun k : Fin (m + 1) => if t.val < k.val then wFMD (R := R) m i k else 0) * δ t) := by
    have hloc' : 0 ≤ natCast 4 * (
        sumFin (fun t : Fin m => if j.val ≤ t.val then natCast (m - t.val) * δ t else 0) -
        sumFin (fun t : Fin m => if i.val ≤ t.val ∧ t.val < j.val then δ t else 0)) := by
      rw [← habove_δ, ← hgap_δ]
      exact mul_nonneg (natCast_nonneg 4) (sub_nonneg.mpr hloc)
    have hpoint : ∀ t : Fin m,
        natCast 4 * ((if j.val ≤ t.val then natCast (m - t.val) * δ t else 0) -
                     (if i.val ≤ t.val ∧ t.val < j.val then δ t else 0)) ≤
        natCast 7 * (sumFin (fun k : Fin (m + 1) => if t.val < k.val then wFMD (R := R) m j k else 0) * δ t) -
        natCast 5 * (sumFin (fun k : Fin (m + 1) => if t.val < k.val then wFMD (R := R) m i k else 0) * δ t) := by
      intro t
      rw [sumFin_wFMD_tail_nat m j t.val (by omega), sumFin_wFMD_tail_nat m i t.val (by omega)]
      let r := m - t.val
      have hr : 1 ≤ r := by have := t.isLt; omega
      by_cases hti : t.val < i.val
      · have htj : t.val < j.val := by omega
        rw [if_pos htj, if_pos hti, if_neg (by omega), if_neg (by omega), sub_self_eq_zero, mul_zero]
        rw [← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul]
        have h2 := nat_two_mul_tri r
        have hnat : 5 * (r * (r + 1) / 2) + r * (r + 1) = 7 * (r * (r + 1) / 2) := by omega
        have hsub : (natCast (7 * (r * (r + 1) / 2)) : R) - natCast (5 * (r * (r + 1) / 2)) =
            natCast (r * (r + 1)) := by
          rw [← hnat, natCast_add, add_comm, add_sub_cancel]
        rw [hsub]
        exact mul_nonneg (natCast_nonneg _) (hδ t)
      · by_cases htj : t.val < j.val
        · rw [if_pos htj, if_neg hti, if_neg (by omega), if_pos ⟨by omega, htj⟩]
          rw [sub_eq_add_neg, zero_add, mul_neg]
          rw [← mul_assoc, ← mul_assoc, ← sub_mul]
          have hsq : (natCast 7 * natCast (r * (r + 1) / 2) : R) - natCast 5 * natCast (r * (r + 3) / 2) + natCast 4 =
              ((natCast r : R) - natCast 2) * ((natCast r : R) - natCast 2) := by
            by_cases hr1 : r = 1
            · rw [hr1]
              have h1 : (1 * (1 + 1) / 2 : Nat) = 1 := rfl
              have h2 : (1 * (1 + 3) / 2 : Nat) = 2 := rfl
              rw [h1, h2, ← natCast_mul, ← natCast_mul]
              have hlhs : (natCast 7 : R) - natCast 10 + natCast 4 = 1 := by
                have h11 : (natCast 7 : R) + natCast 4 = natCast 10 + 1 := by
                  rw [← natCast_add, ← natCast_succ]
                rw [sub_eq_add_neg, add_assoc, add_comm (-natCast 10), ← add_assoc, h11,
                    add_assoc, add_comm (1 : R), ← add_assoc, add_right_neg, zero_add]
              have hrhs : ((natCast 1 : R) - natCast 2) * ((natCast 1 : R) - natCast 2) = 1 := by
                have h12 : (natCast 1 : R) - natCast 2 = -(1 : R) := by
                  have h2 : (natCast 2 : R) = natCast 1 + 1 := rfl
                  rw [h2, sub_eq_add_neg, neg_add, ← add_assoc, add_right_neg, zero_add]
                rw [h12, neg_mul_neg, one_mul]
              rw [hlhs, hrhs]
            · have hr2 : 2 ≤ r := by omega
              have hnat := nat_75_sq r hr2
              have hcast : (natCast r : R) - natCast 2 = natCast (r - 2) := by
                have hadd : (r - 2) + 2 = r := Nat.sub_add_cancel hr2
                have hsub : (natCast ((r - 2) + 2) : R) - natCast 2 = natCast (r - 2) := by
                  rw [natCast_add, add_sub_cancel]
                rwa [hadd] at hsub
              rw [hcast, ← natCast_mul, ← natCast_mul, ← natCast_mul]
              apply add_right_cancel (c := natCast (5 * (r * (r + 3) / 2)))
              calc (natCast (7 * (r * (r + 1) / 2)) : R) - natCast (5 * (r * (r + 3) / 2)) + natCast 4 +
                    natCast (5 * (r * (r + 3) / 2))
                  = natCast (7 * (r * (r + 1) / 2)) + natCast 4 := by
                    rw [add_assoc, add_comm (natCast 4), ← add_assoc, sub_add_cancel]
                _ = natCast (7 * (r * (r + 1) / 2) + 4) := (natCast_add _ _).symm
                _ = natCast (5 * (r * (r + 3) / 2) + (r - 2) * (r - 2)) := by rw [hnat]
                _ = natCast ((r - 2) * (r - 2)) + natCast (5 * (r * (r + 3) / 2)) := by
                    rw [natCast_add, add_comm]
          have hnonneg : 0 ≤ ((natCast 7 * natCast (r * (r + 1) / 2) : R) - natCast 5 * natCast (r * (r + 3) / 2) + natCast 4) * δ t := by
            rw [hsq]
            exact mul_nonneg (sq_nonneg _) (hδ t)
          have hgoal := add_le_add_right hnonneg (-(natCast 4 * δ t))
          rw [zero_add, right_distrib, add_assoc, add_right_neg, add_zero] at hgoal
          exact hgoal
        · rw [if_neg htj, if_neg hti, if_pos (by omega), if_neg (by omega)]
          rw [sub_eq_add_neg, neg_zero, add_zero]
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← sub_mul, ← natCast_mul, ← natCast_mul, ← natCast_mul]
          have h2 := nat_two_mul_tri3 r
          have hnat : 5 * (r * (r + 3) / 2) + r * (r + 3) = 7 * (r * (r + 3) / 2) := by omega
          have hsub : (natCast (7 * (r * (r + 3) / 2)) : R) - natCast (5 * (r * (r + 3) / 2)) =
              natCast (r * (r + 3)) := by
            rw [← hnat, natCast_add, add_comm, add_sub_cancel]
          rw [hsub]
          have hle_nat : 4 * r ≤ r * (r + 3) := by
            rw [Nat.mul_comm 4 r]
            exact Nat.mul_le_mul_left r (by omega)
          exact mul_le_mul_of_nonneg_right (natCast_le_natCast hle_nat) (hδ t)
    have hsum_le := sumFin_le_sumFin hpoint
    rw [sumFin_mul_left, sumFin_sub] at hsum_le
    rw [sumFin_sub, sumFin_mul_left, sumFin_mul_left] at hsum_le
    exact le_trans hloc' hsum_le
  have hrearr : ∀ a b c d : R, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d
    simp only [sub_eq_add_neg, neg_add]
    rw [add_assoc, ← add_assoc b (-c) (-d), add_comm b (-c), add_assoc (-c) b (-d), ← add_assoc]
  rw [hrearr, hconst]
  have := add_le_add_left hsum_nonneg (natCast ((m + 1) * (m + 2)) * y 0)
  rw [add_zero] at this
  exact this

/-! ### Inserting `B` into a sorted prefix and proving Theorem 1 -/

noncomputable def insertSortedSlot {m : Nat} (x : Fin m → R) (B : R) : Fin (m + 1) :=
  match m with
  | 0 => 0
  | k + 1 =>
    @ite (Fin (k + 2)) (x (Fin.last k) ≤ B) (Classical.propDecidable _)
      (Fin.last (k + 1))
      (insertSortedSlot (fun i : Fin k => x i.castSucc) B).castSucc

theorem insertSortedSlot_lt {m : Nat} (x : Fin m → R) (B : R)
    (hsort : ∀ i j : Fin m, i.val ≤ j.val → x i ≤ x j)
    (k : Fin m) (hk : k.val < (insertSortedSlot x B).val) :
    x k ≤ B := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m' ih =>
    unfold insertSortedSlot at hk
    split at hk
    · rename_i hle
      exact le_trans (hsort k (Fin.last m') (by have := k.isLt; simp; omega)) hle
    · rename_i hgt
      have hkm' : k.val < m' := by
        have h1 := (insertSortedSlot (fun i : Fin m' => x i.castSucc) B).isLt
        simp at hk; omega
      exact ih (fun i => x i.castSucc) (fun i j hij => hsort i.castSucc j.castSucc hij)
        ⟨k.val, hkm'⟩ hk

theorem insertSortedSlot_ge {m : Nat} (x : Fin m → R) (B : R)
    (hsort : ∀ i j : Fin m, i.val ≤ j.val → x i ≤ x j)
    (k : Fin m) (hk : (insertSortedSlot x B).val ≤ k.val) :
    B ≤ x k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m' ih =>
    unfold insertSortedSlot at hk
    split at hk
    · have := k.isLt; simp at hk; omega
    · rename_i hgt
      have hB_last : B ≤ x (Fin.last m') := by
        rcases le_total (x (Fin.last m')) B with h | h
        · exact absurd h hgt
        · exact h
      by_cases hlast : k = Fin.last m'
      · rw [hlast]; exact hB_last
      · have hkm' : k.val < m' := by
          have := k.isLt
          have : k.val ≠ m' := fun h => hlast (Fin.ext h)
          omega
        exact ih (fun i => x i.castSucc) (fun i j hij => hsort i.castSucc j.castSucc hij)
          ⟨k.val, hkm'⟩ hk

/-- For any permutation `π` with `y := a ∘ (π ∘ insertEquiv (last m) q)`,
    `Σ_{k} (m+1-k) a(π k) = Σ_{k} wFMD m q k * y k`. -/
theorem weighted_eq_wFMD {m : Nat} (y : Fin (m + 1) → R) (idx : Fin (m + 1)) :
    sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * y (Perm.insertPos idx (Fin.last m) k)) =
    sumFin (fun k : Fin (m + 1) => wFMD m idx k * y k) := by
  have hperm := sumFin_perm
    (fun k : Fin (m + 1) => wFMD (R := R) m idx k * y k)
    (Perm.insertEquiv idx (Fin.last m))
  rw [← hperm]
  apply sumFin_congr
  intro k
  congr 1
  change natCast (m + 1 - k.val) = wFMD (R := R) m idx (Perm.insertPos idx (Fin.last m) k)
  unfold wFMD
  let v := Perm.insertPos idx (Fin.last m) k
  have hv : v.val = Perm.insertPosVal idx.val m k.val := rfl
  unfold Perm.insertPosVal at hv
  by_cases hidx : idx.val < m
  · rw [if_pos hidx] at hv
    by_cases h1 : k.val < idx.val
    · rw [if_pos h1] at hv
      have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg hne, if_pos (by omega), hv]
    · by_cases h2 : k.val < m
      · rw [if_neg h1, if_pos h2] at hv
        have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
        have hgt : ¬(v.val < idx.val) := by omega
        rw [if_neg hne, if_neg hgt, hv]
        have hsub : m + 2 - (k.val + 1) = m + 1 - k.val := by omega
        rw [hsub]
      · have hkm : k.val = m := by have := k.isLt; omega
        rw [if_neg h1, if_neg h2, if_pos hkm] at hv
        have heq : v = idx := Fin.ext hv
        rw [if_pos heq, hkm]
        have h1' : m + 1 - m = 1 := by omega
        rw [h1', natCast_succ, natCast_zero, zero_add]
  · have hidxm : idx.val = m := by have := idx.isLt; omega
    rw [if_neg hidx, if_neg (by omega)] at hv
    by_cases hkm : k.val = m
    · have heq : v = idx := Fin.ext (by omega)
      rw [if_pos heq, hkm]
      have h1' : m + 1 - m = 1 := by omega
      rw [h1', natCast_succ, natCast_zero, zero_add]
    · have hne : v ≠ idx := fun h => by have := congrArg Fin.val h; omega
      have hlt : v.val < idx.val := by have := k.isLt; omega
      rw [if_neg hne, if_pos hlt, hv]

/-- **Theorem 1 (First-Machine-Dominant 7/5 Locality Bound).**
    For any `n = m + 1 ≥ 1`, any first-machine-dominant instance (`min a ≥ max b`)
    over any `LinearOrderedCommRing R` (e.g. ℝ, ℚ, ℤ), any makespan-preserving
    insertion-local minimum `π`, and any makespan-optimal schedule `π_opt`:
    `2 * Σ b_j + n*(n+1) * a_min ≤ 7 * F(π_opt) - 5 * F(π)`. -/
theorem theorem1_fmd_bound {m : Nat} (inst : FlowShop R (m + 1))
    (hFMD : isFMD inst)
    (π π_opt : Perm (m + 1))
    (hloc : isInsertLocalMin inst π)
    (hopt : isMakespanOptimal inst π_opt)
    (a_min : R) (hamin : ∀ j : Fin (m + 1), a_min ≤ inst.a j) :
    natCast 2 * sumFin inst.b + natCast ((m + 1) * (m + 2)) * a_min ≤
      natCast 7 * totalFlow inst π_opt - natCast 5 * totalFlow inst π := by
  rw [fmd_totalFlow inst hFMD π_opt, fmd_totalFlow inst hFMD π]
  let S_opt := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π_opt k))
  let S_loc := sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π k))
  change natCast 2 * sumFin inst.b + natCast ((m + 1) * (m + 2)) * a_min ≤
      natCast 7 * (S_opt + sumFin inst.b) - natCast 5 * (S_loc + sumFin inst.b)
  have hb_sep : natCast 7 * (S_opt + sumFin inst.b) - natCast 5 * (S_loc + sumFin inst.b) =
      natCast 2 * sumFin inst.b + (natCast 7 * S_opt - natCast 5 * S_loc) := by
    rw [left_distrib, left_distrib]
    have h75b : natCast 7 * sumFin inst.b - natCast 5 * sumFin inst.b = natCast 2 * sumFin inst.b := by
      rw [← sub_mul]
      have h75 : (natCast 7 : R) - natCast 5 = natCast 2 := by
        have : (natCast 5 : R) + natCast 2 = natCast 7 := (natCast_add 5 2).symm
        rw [← this, add_comm, add_sub_cancel]
      rw [h75]
    have hrearr : ∀ a b c d : R, (a + b) - (c + d) = (b - d) + (a - c) := by
      intro a b c d
      simp only [sub_eq_add_neg, neg_add]
      rw [add_assoc, ← add_assoc b (-c) (-d), add_comm b (-c), add_assoc (-c) b (-d), ← add_assoc,
          add_comm (a + -c)]
    rw [hrearr, h75b]
  rw [hb_sep]
  apply add_le_add_left
  -- Construct the sorted array `y` of all `m + 1` values of `inst.a` by inserting `B` into `π`'s sorted prefix
  let x : Fin m → R := fun i => inst.a (π i.castSucc)
  let B : R := inst.a (π (Fin.last m))
  have hx_sorted : ∀ a b : Fin m, a.val ≤ b.val → x a ≤ x b :=
    fmd_localMin_prefix_sorted inst hFMD π hloc
  let q : Fin (m + 1) := insertSortedSlot x B
  let τ_y : Perm (m + 1) := π.comp (Perm.insertEquiv (Fin.last m) q)
  let y : Fin (m + 1) → R := fun k => inst.a (τ_y k)
  -- Check y is sorted nondecreasing
  have hy_val : ∀ k : Fin (m + 1),
      y k = if hk1 : k.val < q.val then x ⟨k.val, by have := q.isLt; omega⟩
            else if hk2 : k.val = q.val then B
            else x ⟨k.val - 1, by have := k.isLt; omega⟩ := by
    intro k
    change inst.a (π (Perm.insertPos (Fin.last m) q k)) = _
    by_cases hqm : q.val < m
    · have hp : Perm.insertPosVal m q.val k.val =
          if k.val < q.val then k.val
          else if k.val = q.val then m
          else k.val - 1 := by
        unfold Perm.insertPosVal
        rw [if_neg (by omega), if_pos hqm]
        by_cases h1 : k.val < q.val
        · rw [if_pos h1, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : k.val = q.val
          · rw [if_pos h2, if_pos h2]
          · rw [if_neg h2, if_neg h2, if_pos (by have := k.isLt; omega)]
      by_cases h1 : k.val < q.val
      · rw [dif_pos h1]; congr 2; apply Fin.ext
        change Perm.insertPosVal m q.val k.val = k.val; rw [hp, if_pos h1]
      · rw [dif_neg h1]
        by_cases h2 : k.val = q.val
        · rw [dif_pos h2]; congr 2; apply Fin.ext
          change Perm.insertPosVal m q.val k.val = m; rw [hp, if_neg h1, if_pos h2]
        · rw [dif_neg h2]; congr 2; apply Fin.ext
          change Perm.insertPosVal m q.val k.val = k.val - 1; rw [hp, if_neg h1, if_neg h2]
    · have hqeq : q.val = m := by have := q.isLt; omega
      have hp : Perm.insertPosVal m q.val k.val = k.val := by
        unfold Perm.insertPosVal; rw [if_neg (by omega), if_neg (by omega)]
      by_cases h1 : k.val < q.val
      · rw [dif_pos h1]; congr 2; apply Fin.ext
        change Perm.insertPosVal m q.val k.val = k.val; exact hp
      · have h2 : k.val = q.val := by have := k.isLt; omega
        rw [dif_neg h1, dif_pos h2]; congr 2; apply Fin.ext
        change Perm.insertPosVal m q.val k.val = m; rw [hp]; omega
  have hy_sorted : ∀ a b : Fin (m + 1), a.val ≤ b.val → y a ≤ y b := by
    intro a b hab
    rw [hy_val a, hy_val b]
    by_cases ha1 : a.val < q.val
    · rw [dif_pos ha1]
      by_cases hb1 : b.val < q.val
      · rw [dif_pos hb1]; exact hx_sorted _ _ hab
      · rw [dif_neg hb1]
        by_cases hb2 : b.val = q.val
        · rw [dif_pos hb2]; exact insertSortedSlot_lt x B hx_sorted _ ha1
        · rw [dif_neg hb2]
          exact le_trans (insertSortedSlot_lt x B hx_sorted _ ha1)
            (insertSortedSlot_ge x B hx_sorted _ (by dsimp; omega))
    · rw [dif_neg ha1]
      have hb1 : ¬(b.val < q.val) := by omega
      rw [dif_neg hb1]
      by_cases ha2 : a.val = q.val
      · rw [dif_pos ha2]
        by_cases hb2 : b.val = q.val
        · rw [dif_pos hb2]; exact le_refl B
        · rw [dif_neg hb2]; exact insertSortedSlot_ge x B hx_sorted _ (by dsimp; omega)
      · have hb2 : b.val ≠ q.val := by omega
        rw [dif_neg ha2, dif_neg hb2]
        exact hx_sorted _ _ (by dsimp; omega)
  -- Express S_loc as W(y, q)
  have hS_loc : S_loc = sumFin (fun k : Fin (m + 1) => wFMD m q k * y k) := by
    rw [← weighted_eq_wFMD y q]
    apply sumFin_congr; intro k
    congr 2
    change π k = π (Perm.insertPos (Fin.last m) q (Perm.insertPos q (Fin.last m) k))
    rw [Perm.insertPos_inv]
  -- Let e := π_opt (Fin.last m) and j := τ_y.invFun e
  let e := π_opt (Fin.last m)
  let j : Fin (m + 1) := τ_y.invFun e
  have hj_eq : τ_y j = e := τ_y.right_inv e
  -- Show W(y, j) ≤ S_opt via rearrangement_sorted_le on the m-element prefix!
  have hW_le_Sopt : sumFin (fun k : Fin (m + 1) => wFMD m j k * y k) ≤ S_opt := by
    rw [← weighted_eq_wFMD y j]
    let σ_sorted : Perm (m + 1) := τ_y.comp (Perm.insertEquiv j (Fin.last m))
    have hσ_last : σ_sorted (Fin.last m) = e := by
      change τ_y (Perm.insertPos j (Fin.last m) (Fin.last m)) = e
      have hv : Perm.insertPos j (Fin.last m) (Fin.last m) = j := by
        apply Fin.ext; change Perm.insertPosVal j.val m m = j.val
        unfold Perm.insertPosVal
        by_cases hjlt : j.val < m
        · rw [if_pos hjlt, if_neg (by omega), if_neg (by omega), if_pos rfl]
        · have hjm : j.val = m := by have := j.isLt; omega
          rw [if_neg hjlt, if_neg (by omega), hjm]
      rw [hv, hj_eq]
    -- Prefix of σ_sorted is sorted nondecreasing
    have hσ_pre_sorted : ∀ a b : Fin m, a.val ≤ b.val →
        inst.a (σ_sorted a.castSucc) ≤ inst.a (σ_sorted b.castSucc) := by
      intro a b hab
      apply hy_sorted
      change Perm.insertPosVal j.val m a.val ≤ Perm.insertPosVal j.val m b.val
      unfold Perm.insertPosVal
      by_cases hjlt : j.val < m
      · rw [if_pos hjlt, if_pos hjlt]
        have ha : a.val < m := a.isLt
        have hb : b.val < m := b.isLt
        by_cases h1 : a.val < j.val
        · rw [if_pos h1]
          by_cases h2 : b.val < j.val
          · rw [if_pos h2]; exact hab
          · rw [if_neg h2, if_pos hb]; omega
        · rw [if_neg h1, if_pos ha, if_neg (by omega), if_pos hb]; omega
      · rw [if_neg hjlt, if_neg (by omega), if_neg hjlt, if_neg (by omega)]; exact hab
    -- Relate prefix of σ_sorted and prefix of π_opt via a Perm m
    let ρ : Perm (m + 1) := π_opt.symm.comp σ_sorted
    have hρ_last : ρ (Fin.last m) = Fin.last m := by
      change π_opt.invFun (σ_sorted (Fin.last m)) = Fin.last m
      rw [hσ_last]; exact π_opt.left_inv (Fin.last m)
    have hρ_lt : ∀ i : Fin m, (ρ i.castSucc).val < m := by
      intro i
      have hne : ρ i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := ρ.injective (heq.trans hρ_last.symm)
        have h2 := congrArg Fin.val h1; simp at h2; omega
      have := (ρ i.castSucc).isLt
      have : (ρ i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    have hρ_inv_lt : ∀ i : Fin m, (ρ.invFun i.castSucc).val < m := by
      intro i
      have hne : ρ.invFun i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := congrArg ρ heq
        rw [ρ.right_inv, hρ_last] at h1
        have h2 := congrArg Fin.val h1; simp at h2; omega
      have := (ρ.invFun i.castSucc).isLt
      have : (ρ.invFun i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    let τ_pre : Perm m := {
      toFun := fun i => ⟨(ρ i.castSucc).val, hρ_lt i⟩
      invFun := fun i => ⟨(ρ.invFun i.castSucc).val, hρ_inv_lt i⟩
      left_inv := fun i => by apply Fin.ext; dsimp; rw [ρ.left_inv]; rfl
      right_inv := fun i => by apply Fin.ext; dsimp; rw [ρ.right_inv]; rfl
    }
    have hτ_eq : ∀ i : Fin m, inst.a (π_opt (τ_pre i).castSucc) = inst.a (σ_sorted i.castSucc) := by
      intro i
      have hc : (τ_pre i).castSucc = ρ i.castSucc := Fin.ext rfl
      rw [hc]
      change inst.a (π_opt (π_opt.invFun (σ_sorted i.castSucc))) = _
      rw [π_opt.right_inv]
    have hrearr := rearrangement_sorted_le (fun i : Fin m => inst.a (π_opt i.castSucc)) τ_pre
      (fun a b hab => by dsimp only; rw [hτ_eq a, hτ_eq b]; exact hσ_pre_sorted a b hab)
    have hsum_pre : sumFin (fun i : Fin m => inst.a (σ_sorted i.castSucc)) =
        sumFin (fun i : Fin m => inst.a (π_opt i.castSucc)) := by
      have h1 := sumFin_perm (fun i : Fin m => inst.a (π_opt i.castSucc)) τ_pre
      rw [← h1]; apply sumFin_congr; intro i; exact (hτ_eq i).symm
    have hdecomp : ∀ g : Fin (m + 1) → R,
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * g k) =
        sumFin (fun i : Fin m => natCast (m - i.val) * g i.castSucc) +
        sumFin (fun i : Fin m => g i.castSucc) + g (Fin.last m) := by
      intro g
      rw [sumFin_succ (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * g k)]
      have hlast : natCast (m + 1 - (Fin.last m).val) * g (Fin.last m) = g (Fin.last m) := by
        have : m + 1 - (Fin.last m).val = 1 := by simp
        rw [this, natCast_succ, natCast_zero, zero_add, one_mul]
      rw [hlast]; congr 1; rw [← sumFin_add]; apply sumFin_congr; intro i
      have hsub : m + 1 - i.castSucc.val = (m - i.val) + 1 := by
        have := i.isLt; simp; omega
      rw [hsub, natCast_succ, right_distrib, one_mul]
    change sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (σ_sorted k)) ≤
        sumFin (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * inst.a (π_opt k))
    rw [hdecomp (fun k => inst.a (σ_sorted k)), hdecomp (fun k => inst.a (π_opt k)),
        hσ_last, hsum_pre]
    have hpre_eq : sumFin (fun i : Fin m => natCast (m - i.val) * inst.a (σ_sorted i.castSucc)) =
        sumFin (fun i : Fin m => natCast (m - i.val) * inst.a (π_opt (τ_pre i).castSucc)) :=
      sumFin_congr (fun i => by rw [hτ_eq i])
    rw [hpre_eq]
    exact add_le_add_right (add_le_add_right hrearr _) _
  -- Also y 0 ≥ a_min
  have hy0 : a_min ≤ y 0 := hamin (τ_y 0)
  have hbase_le : natCast ((m + 1) * (m + 2)) * a_min ≤ natCast ((m + 1) * (m + 2)) * y 0 :=
    mul_le_mul_of_nonneg_left hy0 (natCast_nonneg _)
  -- Compare `q.val` and `j.val`
  by_cases hqj : q.val < j.val
  · -- Case 2: q < j. Show local-min condition y j - y q ≤ Σ_{k > j} (y k - y j)
    have hjm : j.val - 1 < m := by have := j.isLt; omega
    let p : Fin m := ⟨j.val - 1, hjm⟩
    have hp_eq : π p.castSucc = e := by
      rw [← hj_eq]
      change π p.castSucc = π (Perm.insertPos (Fin.last m) q j)
      congr 1; apply Fin.ext
      change j.val - 1 = Perm.insertPosVal m q.val j.val
      unfold Perm.insertPosVal
      have hqm : q.val < m := by have := j.isLt; omega
      rw [if_neg (by omega), if_pos hqm, if_neg (by omega), if_neg (by omega), if_pos (by have := j.isLt; omega)]
    have helig_p : ∀ k : Fin (m + 1), inst.b (π p.castSucc) ≤ inst.b k := by
      rw [hp_eq]; exact (fmd_makespanOptimal_iff inst hFMD π_opt).mp hopt
    have hloc_p := fmd_localMin_insert_last inst hFMD π hloc p helig_p
    -- Rewrite Σ_{k > p} (a(π k) - a(π p)) = (Σ_{k > j} (y k - y j)) - (y j - y q)
    have hap : inst.a (π p.castSucc) = y j := by rw [hp_eq, ← hj_eq]
    have hyq : y q = inst.a (π (Fin.last m)) := by
      rw [hy_val q, dif_neg (by omega), dif_pos rfl]
    have hsum_rel :
        sumFin (fun k : Fin (m + 1) => if p.val < k.val then inst.a (π k) - inst.a (π p.castSucc) else 0) =
        sumFin (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0) - (y j - y q) := by
      rw [sumFin_succ (fun k : Fin (m + 1) => if p.val < k.val then inst.a (π k) - inst.a (π p.castSucc) else 0)]
      have hlast_p : p.val < (Fin.last m).val := by simp [p]; omega
      rw [if_pos hlast_p, hap, ← hyq]
      have hpre_eq : sumFin (fun i : Fin m => if p.val < i.castSucc.val then inst.a (π i.castSucc) - y j else 0) =
          sumFin (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0) := by
        rw [sumFin_succ_front (fun k : Fin (m + 1) => if j.val < k.val then y k - y j else 0)]
        rw [if_neg (by simp), zero_add]
        apply sumFin_congr; intro i
        have hcond : (p.val < i.castSucc.val) ↔ (j.val < i.succ.val) := by
          simp [p]; omega
        by_cases hc : j.val < i.succ.val
        · rw [if_pos (hcond.mpr hc), if_pos hc]
          have hyi : y i.succ = inst.a (π i.castSucc) := by
            have hgt1 : ¬(i.succ.val < q.val) := by have := hqj; simp at hc ⊢; omega
            have hgt2 : i.succ.val ≠ q.val := by have := hqj; simp at hc ⊢; omega
            rw [hy_val i.succ, dif_neg hgt1, dif_neg hgt2]
            rfl
          rw [hyi]
        · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]
      rw [hpre_eq]
      -- Now: S + (y q - y j) = S - (y j - y q)
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      rw [add_comm (y q) (-y j)]
    rw [hsum_rel, sub_nonneg] at hloc_p
    have hlc := fmd_sorted_layer_cake_bound y hy_sorted q j hqj hloc_p
    have h7_le : natCast 7 * sumFin (fun k : Fin (m + 1) => wFMD m j k * y k) ≤ natCast 7 * S_opt :=
      mul_le_mul_of_nonneg_left hW_le_Sopt (natCast_nonneg 7)
    have hfinal : natCast 7 * sumFin (fun k : Fin (m + 1) => wFMD m j k * y k) -
        natCast 5 * sumFin (fun k : Fin (m + 1) => wFMD m q k * y k) ≤
        natCast 7 * S_opt - natCast 5 * S_loc := by
      rw [hS_loc, sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_right h7_le _
    exact le_trans hbase_le (le_trans hlc hfinal)
  · -- Case 1: j ≤ q. Then S_loc = W(y, q) ≤ W(y, j) ≤ S_opt, so 7 S_opt - 5 S_loc ≥ 2 S_loc ≥ (m+1)(m+2) y 0
    have hji : j.val ≤ q.val := by omega
    have hloc_le_opt : S_loc ≤ S_opt := by
      rw [hS_loc]
      exact le_trans (wFMD_antitone y hy_sorted q j hji) hW_le_Sopt
    have h2loc : natCast 2 * S_loc ≤ natCast 7 * S_opt - natCast 5 * S_loc := by
      have h7 : natCast 7 * S_loc ≤ natCast 7 * S_opt :=
        mul_le_mul_of_nonneg_left hloc_le_opt (natCast_nonneg 7)
      have h75 : natCast 7 * S_loc - natCast 5 * S_loc = natCast 2 * S_loc := by
        rw [← sub_mul]
        have : (natCast 7 : R) - natCast 5 = natCast 2 := by
          have h52 : (natCast 5 : R) + natCast 2 = natCast 7 := (natCast_add 5 2).symm
          rw [← h52, add_comm, add_sub_cancel]
        rw [this]
      rw [← h75, sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_right h7 _
    have hbase2 : natCast ((m + 1) * (m + 2)) * y 0 ≤ natCast 2 * S_loc := by
      rw [hS_loc]
      have h1 := mul_le_mul_of_nonneg_left (wFMD_ge_base y hy_sorted q) (natCast_nonneg 2)
      rw [← mul_assoc, ← natCast_mul, nat_two_mul_tri (m + 1)] at h1
      exact h1
    exact le_trans hbase_le (le_trans hbase2 h2loc)

/-- Corollary of Theorem 1: strict inequality `5 * F(π) < 7 * F(π_opt)` whenever `a_j, b_j > 0`.
    In any ordered field (such as ℝ or ℚ), this is `F(π)/F(π_opt) < 7/5` and `(F(π) - F(π_opt))/F(π) < 2/7`. -/
theorem theorem1_fmd_strict {m : Nat} (inst : FlowShop R (m + 1))
    (hFMD : isFMD inst)
    (ha : ∀ j : Fin (m + 1), 0 < inst.a j)
    (hb : ∀ j : Fin (m + 1), 0 < inst.b j)
    (π π_opt : Perm (m + 1))
    (hloc : isInsertLocalMin inst π)
    (hopt : isMakespanOptimal inst π_opt) :
    natCast 5 * totalFlow inst π < natCast 7 * totalFlow inst π_opt := by
  have hbound := theorem1_fmd_bound inst hFMD π π_opt hloc hopt 0 (fun j => le_of_lt (ha j))
  rw [mul_zero, add_zero] at hbound
  have hpos : (0 : R) < natCast 2 * sumFin inst.b :=
    mul_pos_nat (by decide) (sumFin_pos (Nat.succ_pos m) hb)
  exact sub_pos.mp (lt_of_lt_of_le hpos hbound)

end FMD

end FlowshopBounds
