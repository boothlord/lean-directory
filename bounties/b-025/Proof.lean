import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hS : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hS
    simp only [addLiq, hS, ite_true]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r0 + a0) /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self, hr0, Nat.zero_add]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * (p.r1 + a1) /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self, hr1, Nat.zero_add]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · simp only [addLiq, hS, ite_false]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    have key0 : m * p.r0 ≤ a0 * p.shares := by
      have h1 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 :=
            Nat.mul_le_mul_right p.r0 h1
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have key1 : m * p.r1 ≤ a1 * p.shares := by
      have h1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 :=
            Nat.mul_le_mul_right p.r1 h1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have : m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add m p.r0 a0
      rw [this]
      have h2 : (p.shares + m) * a0 = a0 * p.shares + m * a0 := by
        rw [Nat.add_mul, Nat.mul_comm p.shares a0]
      rw [h2]
      exact Nat.add_le_add_right key0 (m * a0)
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [hmin]
      apply Nat.div_le_of_le_mul
      have : m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add m p.r1 a1
      rw [this]
      have h2 : (p.shares + m) * a1 = a1 * p.shares + m * a1 := by
        rw [Nat.add_mul, Nat.mul_comm p.shares a1]
      rw [h2]
      exact Nat.add_le_add_right key1 (m * a1)
