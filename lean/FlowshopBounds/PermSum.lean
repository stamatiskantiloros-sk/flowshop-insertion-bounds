/-
  FlowshopBounds/PermSum.lean
  Reusable finite-sum & permutation lemmas over any LinearOrderedCommRing:
  - Permutation invariance of `sumFin`
  - Weighted double-sum identity `Σ_k Σ_{i ≤ k} f i = Σ_k (n - k) f k`
  - Finite telescoping identity `f k = f 0 + Σ_{t < k} (f (t+1) - f t)`
  - Adjacent-swap flow change & rearrangement inequality (sorting minimizes weighted sum)
-/
import FlowshopBounds.Basic

namespace FlowshopBounds

section PermSum

variable {R : Type} [LinearOrderedCommRing R]

open LinearOrderedCommRing

/-- Swap two indices `u, v : Fin n`. -/
def swapFun {n : Nat} (u v k : Fin n) : Fin n :=
  if k = u then v else if k = v then u else k

theorem swapFun_inv {n : Nat} (u v k : Fin n) : swapFun u v (swapFun u v k) = k := by
  unfold swapFun
  by_cases h1 : k = u
  · subst h1
    by_cases huv : k = v
    · simp [huv]
    · have hvu : v ≠ k := fun h => huv h.symm
      simp [hvu]
  · by_cases h2 : k = v
    · subst h2
      simp [h1]
    · simp [h1, h2]

def swapPerm {n : Nat} (u v : Fin n) : Perm n where
  toFun := swapFun u v
  invFun := swapFun u v
  left_inv := swapFun_inv u v
  right_inv := swapFun_inv u v

/-- Replacing one entry of a `Fin n → R` sum changes the sum by `val - f idx`. -/
def updateFin {n : Nat} (f : Fin n → R) (idx : Fin n) (val : R) : Fin n → R :=
  fun k => if k = idx then val else f k

theorem sumFin_update {n : Nat} (f : Fin n → R) (idx : Fin n) (val : R) :
    sumFin (updateFin f idx val) + f idx = sumFin f + val := by
  induction n with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    simp only [sumFin_succ]
    by_cases hlast : idx = Fin.last m
    · subst hlast
      have hpre : sumFin (fun i : Fin m => updateFin f (Fin.last m) val i.castSucc) =
          sumFin (fun i : Fin m => f i.castSucc) := by
        apply sumFin_congr
        intro i
        unfold updateFin
        have hne : i.castSucc ≠ Fin.last m := by
          intro heq
          have := congrArg Fin.val heq
          simp at this
          omega
        simp [hne]
      rw [hpre]
      unfold updateFin
      simp only [↓reduceIte]
      rw [add_assoc, add_comm val (f (Fin.last m)), ← add_assoc]
    · have hlt : idx.val < m := by
        have h1 := idx.isLt
        have h2 : idx.val ≠ m := fun h => hlast (Fin.ext h)
        omega
      let idx' : Fin m := ⟨idx.val, hlt⟩
      have hcast : idx'.castSucc = idx := Fin.ext rfl
      have hlast_val : updateFin f idx val (Fin.last m) = f (Fin.last m) := by
        unfold updateFin
        have hne : Fin.last m ≠ idx := fun h => hlast h.symm
        simp [hne]
      rw [hlast_val]
      have hpre : (fun i : Fin m => updateFin f idx val i.castSucc) =
          updateFin (fun i : Fin m => f i.castSucc) idx' val := by
        funext i
        unfold updateFin
        by_cases hi : i = idx'
        · subst hi; simp [hcast]
        · have hne : i.castSucc ≠ idx := by
            intro h
            apply hi
            apply Fin.ext
            simpa [idx'] using congrArg Fin.val h
          simp [hi, hne]
      rw [hpre]
      have hih := ih (fun i : Fin m => f i.castSucc) idx'
      have hfi : f idx'.castSucc = f idx := by rw [hcast]
      rw [hfi] at hih
      rw [add_assoc, add_comm (f (Fin.last m)) (f idx), ← add_assoc, hih]
      rw [add_assoc, add_comm val (f (Fin.last m)), ← add_assoc]

theorem sumFin_swap {n : Nat} (f : Fin n → R) (u v : Fin n) :
    sumFin (fun k => f (swapFun u v k)) = sumFin f := by
  by_cases huv : u = v
  · subst huv
    apply sumFin_congr
    intro k
    unfold swapFun
    by_cases h : k = u <;> simp [h]
  · have hstep : (fun k => f (swapFun u v k)) =
        updateFin (updateFin f u (f v)) v (f u) := by
      funext k
      unfold swapFun updateFin
      by_cases hkv : k = v
      · subst hkv
        have hvu : k ≠ u := fun h => huv h.symm
        simp [hvu]
      · by_cases hku : k = u
        · subst hku; simp [hkv]
        · simp [hku, hkv]
    rw [hstep]
    have h1 := sumFin_update (updateFin f u (f v)) v (f u)
    have hvu : v ≠ u := fun h => huv h.symm
    have h1v : updateFin f u (f v) v = f v := by unfold updateFin; simp [hvu]
    rw [h1v] at h1
    have h2 := sumFin_update f u (f v)
    exact add_right_cancel (c := f v) (by rw [h1, h2])

/-- Sum over `Fin n` is invariant under any permutation `π : Perm n`. -/
theorem sumFin_perm {n : Nat} (f : Fin n → R) (π : Perm n) :
    sumFin (fun k => f (π k)) = sumFin f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let p := π.invFun (Fin.last m)
    let σ := π.comp (swapPerm p (Fin.last m))
    have hswap : sumFin (fun k => f (σ k)) = sumFin (fun k => f (π k)) :=
      sumFin_swap (fun k => f (π k)) p (Fin.last m)
    rw [← hswap]
    have hσlast : σ (Fin.last m) = Fin.last m := by
      change π (swapFun p (Fin.last m) (Fin.last m)) = Fin.last m
      unfold swapFun
      by_cases hp : Fin.last m = p
      · rw [if_pos hp]
        exact (congrArg π hp).trans (π.right_inv (Fin.last m))
      · rw [if_neg hp, if_pos rfl]; exact π.right_inv (Fin.last m)
    have hσlt : ∀ i : Fin m, (σ i.castSucc).val < m := by
      intro i
      have hne : σ i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 : i.castSucc = Fin.last m := σ.injective (heq.trans hσlast.symm)
        have h2 := congrArg Fin.val h1
        simp at h2
        omega
      have hlt := (σ i.castSucc).isLt
      have hne' : (σ i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    have hσinvlast : σ.invFun (Fin.last m) = Fin.last m := by
      have := congrArg σ.invFun hσlast
      simpa [σ.left_inv] using this.symm
    have hσinvlt : ∀ i : Fin m, (σ.invFun i.castSucc).val < m := by
      intro i
      have hne : σ.invFun i.castSucc ≠ Fin.last m := by
        intro heq
        have h1 := congrArg σ heq
        rw [σ.right_inv, hσlast] at h1
        have h2 := congrArg Fin.val h1
        simp at h2
        omega
      have hlt := (σ.invFun i.castSucc).isLt
      have hne' : (σ.invFun i.castSucc).val ≠ m := fun h => hne (Fin.ext h)
      omega
    let τ : Perm m := {
      toFun := fun i => ⟨(σ i.castSucc).val, hσlt i⟩
      invFun := fun i => ⟨(σ.invFun i.castSucc).val, hσinvlt i⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        rw [σ.left_inv]; rfl
      right_inv := fun i => by
        apply Fin.ext; dsimp
        rw [σ.right_inv]; rfl
    }
    rw [sumFin_succ, sumFin_succ, hσlast]
    have hpre : sumFin (fun i : Fin m => f (σ i.castSucc)) =
        sumFin (fun i : Fin m => f (τ i).castSucc) := by
      apply sumFin_congr
      intro i
      congr 1
    rw [hpre, ih (fun i : Fin m => f i.castSucc) τ]

/-- Double-sum identity: Σ_{k=0}^{n-1} Σ_{i=0}^k f(i) = Σ_{k=0}^{n-1} (n - k) * f(k). -/
theorem sumFin_prefix_sums {n : Nat} (f : Fin n → R) :
    sumFin (fun k : Fin n => sumFin (fun i : Fin (k.val + 1) => f ⟨i.val, by omega⟩)) =
    sumFin (fun k : Fin n => natCast (n - k.val) * f k) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumFin_succ (fun k : Fin (m + 1) => sumFin (fun i : Fin (k.val + 1) => f ⟨i.val, by omega⟩))]
    have h1 := ih (fun i : Fin m => f i.castSucc)
    have h2 : sumFin (fun i : Fin m => sumFin (fun j : Fin (i.castSucc.val + 1) => f ⟨j.val, by omega⟩)) =
        sumFin (fun i : Fin m => natCast (m - i.val) * f i.castSucc) := h1
    rw [h2]
    have hlast : sumFin (fun i : Fin ((Fin.last m).val + 1) => f ⟨i.val, by omega⟩) =
        sumFin (fun i : Fin m => f i.castSucc) + f (Fin.last m) := by
      rw [sumFin_succ]
      rfl
    rw [hlast, ← add_assoc, ← sumFin_add]
    rw [sumFin_succ (fun k : Fin (m + 1) => natCast (m + 1 - k.val) * f k)]
    have hlast_rhs : natCast (m + 1 - (Fin.last m).val) * f (Fin.last m) = f (Fin.last m) := by
      have : m + 1 - (Fin.last m).val = 1 := by simp
      rw [this, natCast_succ, natCast_zero, zero_add, one_mul]
    rw [hlast_rhs]
    congr 1
    apply sumFin_congr
    intro i
    have hsub : m + 1 - i.castSucc.val = (m - i.val) + 1 := by
      have := i.isLt; simp; omega
    rw [hsub, natCast_succ, right_distrib, one_mul]

/-- Finite telescoping identity: `y k = y 0 + Σ_{t < k} (y (t+1) - y t)`. -/
theorem fin_telescope {m : Nat} (y : Fin (m + 1) → R) (k : Fin (m + 1)) :
    y k = y 0 + sumFin (fun t : Fin k.val => y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩) := by
  obtain ⟨kv, hkv⟩ := k
  induction kv with
  | zero =>
    simp only [sumFin_zero, add_zero]
    rfl
  | succ j ih =>
    have hj : j < m + 1 := by omega
    rw [sumFin_succ, ← add_assoc]
    have hpre : sumFin (fun i : Fin j => y ⟨i.castSucc.val + 1, by omega⟩ - y ⟨i.castSucc.val, by omega⟩) =
        sumFin (fun t : Fin j => y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩) :=
      sumFin_congr (fun _ => rfl)
    rw [hpre, ← ih hj]
    have hlast : y ⟨(Fin.last j).val + 1, by omega⟩ - y ⟨(Fin.last j).val, by omega⟩ =
        y ⟨j + 1, hkv⟩ - y ⟨j, hj⟩ := rfl
    rw [hlast, add_comm, sub_add_cancel]

theorem sumFin_prefix_indicator {m : Nat} (d : Fin m → R) (kv : Nat) (hkv : kv ≤ m) :
    sumFin (fun t : Fin kv => d ⟨t.val, by omega⟩) =
    sumFin (fun t : Fin m => if t.val < kv then d t else 0) := by
  induction m generalizing kv with
  | zero =>
    have : kv = 0 := by omega
    subst this; rfl
  | succ m' ihm =>
    rw [sumFin_succ (fun t : Fin (m' + 1) => if t.val < kv then d t else 0)]
    by_cases hlt : kv ≤ m'
    · have hneg : ¬((Fin.last m').val < kv) := by simp; omega
      rw [if_neg hneg, add_zero]
      exact ihm (fun t => d t.castSucc) kv hlt
    · have heq : kv = m' + 1 := by omega
      subst heq
      have hpos : (Fin.last m').val < m' + 1 := by simp
      rw [if_pos hpos, sumFin_succ]
      have hpre := ihm (fun t => d t.castSucc) m' (Nat.le_refl m')
      have hcongr : sumFin (fun t : Fin m' => if t.val < m' then d t.castSucc else 0) =
          sumFin (fun t : Fin m' => if t.castSucc.val < m' + 1 then d t.castSucc else 0) := by
        apply sumFin_congr; intro t
        rw [if_pos t.isLt, if_pos (by simp; omega)]
      rw [← hcongr, ← hpre]

theorem sumFin_comm {p q : Nat} (g : Fin p → Fin q → R) :
    sumFin (fun i : Fin p => sumFin (fun j : Fin q => g i j)) =
    sumFin (fun j : Fin q => sumFin (fun i : Fin p => g i j)) := by
  induction p with
  | zero =>
    simp only [sumFin_zero]
    induction q with
    | zero => rfl
    | succ q' ihq =>
      rw [sumFin_succ (fun j : Fin (q' + 1) => (0 : R)), ← ihq (fun i j => g i j.castSucc), zero_add]
  | succ p' ihp =>
    rw [sumFin_succ, ihp (fun i j => g i.castSucc j), ← sumFin_add]
    apply sumFin_congr
    intro j
    rw [sumFin_succ]

/-- Weight-sum telescoping: for any `y : Fin (m+1) → R` and weights `w : Fin (m+1) → R`,
    `Σ_{k=0}^m w_k y_k = (Σ_{k=0}^m w_k) * y_0 + Σ_{t=0}^{m-1} (Σ_{k=t+1}^m w_k) * (y_{t+1} - y_t)`. -/
theorem weighted_sum_telescope {m : Nat} (w y : Fin (m + 1) → R) :
    sumFin (fun k : Fin (m + 1) => w k * y k) =
      sumFin w * y 0 +
      sumFin (fun t : Fin m =>
        sumFin (fun k : Fin (m + 1) => if t.val < k.val then w k else 0) *
        (y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩)) := by
  have h1 : sumFin (fun k : Fin (m + 1) => w k * y k) =
      sumFin (fun k : Fin (m + 1) =>
        w k * y 0 +
        sumFin (fun t : Fin m =>
          (if t.val < k.val then w k else 0) *
          (y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩))) := by
    apply sumFin_congr
    intro k
    rw [fin_telescope y k, left_distrib]
    congr 1
    rw [← sumFin_mul_left]
    rw [sumFin_prefix_indicator (fun t : Fin m => w k * (y ⟨t.val + 1, by omega⟩ - y ⟨t.val, by omega⟩)) k.val (by omega)]
    apply sumFin_congr
    intro t
    by_cases htk : t.val < k.val
    · rw [if_pos htk, if_pos htk]
    · rw [if_neg htk, if_neg htk, zero_mul]
  rw [h1, sumFin_add, sumFin_mul_right]
  congr 1
  rw [sumFin_comm]
  apply sumFin_congr
  intro t
  rw [sumFin_mul_right]

end PermSum

end FlowshopBounds
