import TokenSwap

/-- Deposit case arithmetic: minting `L ≤ min (useA*T/eA) (useB*T/eB)` LP tokens against
reserves `eA, eB` with `T = lpSupply + MINIMUM_LIQUIDITY` never decreases the per-share
value `eA*eB/T^2`. Key step: `(T+L)*eA ≤ T*(eA+useA)` since `L*eA ≤ useA*T`, likewise for B;
multiply the two. -/
theorem deposit_share_nondecreasing (eA eB useA useB T L : Nat)
    (hL : L ≤ min (useA * T / eA) (useB * T / eB)) :
    eA * eB * (T + L) ^ 2 ≤ (eA + useA) * (eB + useB) * T ^ 2 := by
  have h1 : L * eA ≤ useA * T := by
    have hLe : L ≤ useA * T / eA := Nat.le_trans hL (Nat.min_le_left _ _)
    calc L * eA ≤ (useA * T / eA) * eA := Nat.mul_le_mul hLe (Nat.le_refl _)
      _ ≤ useA * T := Nat.div_mul_le_self _ _
  have h2 : L * eB ≤ useB * T := by
    have hLe : L ≤ useB * T / eB := Nat.le_trans hL (Nat.min_le_right _ _)
    calc L * eB ≤ (useB * T / eB) * eB := Nat.mul_le_mul hLe (Nat.le_refl _)
      _ ≤ useB * T := Nat.div_mul_le_self _ _
  have hA : (T + L) * eA ≤ T * (eA + useA) := by
    rw [Nat.add_mul, Nat.mul_add]
    have h1' : L * eA ≤ T * useA := by rw [Nat.mul_comm T useA]; exact h1
    omega
  have hB : (T + L) * eB ≤ T * (eB + useB) := by
    rw [Nat.add_mul, Nat.mul_add]
    have h2' : L * eB ≤ T * useB := by rw [Nat.mul_comm T useB]; exact h2
    omega
  have hmul := Nat.mul_le_mul hA hB
  rw [Nat.pow_two, Nat.pow_two]
  calc eA * eB * ((T + L) * (T + L)) = ((T + L) * eA) * ((T + L) * eB) := by ac_rfl
    _ ≤ (T * (eA + useA)) * (T * (eB + useB)) := hmul
    _ = (eA + useA) * (eB + useB) * (T * T) := by ac_rfl

/-- Withdraw case arithmetic: burning `amount` LP tokens pays `amountA, amountB` with
`amountA*T ≤ amount*eA` and `amountB*T ≤ amount*eB`, so the per-share value never decreases.
Key step: `eA*(T-amount) ≤ (eA-amountA)*T`, likewise for B; multiply the two. -/
theorem withdraw_share_nondecreasing (eA eB amount T amountA amountB : Nat)
    (hA' : amountA * T ≤ amount * eA) (hB' : amountB * T ≤ amount * eB) :
    eA * eB * (T - amount) ^ 2 ≤ (eA - amountA) * (eB - amountB) * T ^ 2 := by
  have hA : eA * (T - amount) ≤ (eA - amountA) * T := by
    rw [Nat.mul_sub, Nat.sub_mul]
    have h1 : amountA * T ≤ eA * amount := by rw [Nat.mul_comm eA amount]; exact hA'
    omega
  have hB : eB * (T - amount) ≤ (eB - amountB) * T := by
    rw [Nat.mul_sub, Nat.sub_mul]
    have h1 : amountB * T ≤ eB * amount := by rw [Nat.mul_comm eB amount]; exact hB'
    omega
  have hmul := Nat.mul_le_mul hA hB
  rw [Nat.pow_two, Nat.pow_two]
  calc eA * eB * ((T - amount) * (T - amount))
      = (eA * (T - amount)) * (eB * (T - amount)) := by ac_rfl
    _ ≤ ((eA - amountA) * T) * ((eB - amountB) * T) := hmul
    _ = (eA - amountA) * (eB - amountB) * (T * T) := by ac_rfl

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have oA := hp.owedA_le
    have oB := hp.owedB_le
    simp only [Pool.effectiveA, Pool.effectiveB] at hp ⊢
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    case deposit.inl =>
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      generalize hB : amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) = bReq
      generalize hLF1 : amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA) = lfA
      generalize hLF2 : bReq * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB) = lfB
      generalize hL : min lfA lfB = L
      have hIdx : (pool.lpSupply + L) + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) + L :=
        Nat.add_right_comm _ _ _
      rw [hIdx]
      have hEA : (pool.vaultA + amountA) - pool.owedA
          = (pool.vaultA - pool.owedA) + amountA := by
        rw [Nat.add_comm (pool.vaultA) amountA, Nat.add_sub_assoc oA,
          Nat.add_comm amountA (pool.vaultA - pool.owedA)]
      have hEB : (pool.vaultB + bReq) - pool.owedB
          = (pool.vaultB - pool.owedB) + bReq := by
        rw [Nat.add_comm (pool.vaultB) bReq, Nat.add_sub_assoc oB,
          Nat.add_comm bReq (pool.vaultB - pool.owedB)]
      rw [hEA, hEB]
      refine deposit_share_nondecreasing _ _ _ _ _ _ ?_
      rw [← hL, ← hLF1, ← hLF2]
      exact Nat.le_refl _
    case deposit.inr =>
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      generalize hA : amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) = aReq
      generalize hLF1 : aReq * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA) = lfA
      generalize hLF2 : amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB) = lfB
      generalize hL : min lfA lfB = L
      have hIdx : (pool.lpSupply + L) + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) + L :=
        Nat.add_right_comm _ _ _
      rw [hIdx]
      have hEA : (pool.vaultA + aReq) - pool.owedA
          = (pool.vaultA - pool.owedA) + aReq := by
        rw [Nat.add_comm (pool.vaultA) aReq, Nat.add_sub_assoc oA,
          Nat.add_comm aReq (pool.vaultA - pool.owedA)]
      have hEB : (pool.vaultB + amountB) - pool.owedB
          = (pool.vaultB - pool.owedB) + amountB := by
        rw [Nat.add_comm (pool.vaultB) amountB, Nat.add_sub_assoc oB,
          Nat.add_comm amountB (pool.vaultB - pool.owedB)]
      rw [hEA, hEB]
      refine deposit_share_nondecreasing _ _ _ _ _ _ ?_
      rw [← hL, ← hLF1, ← hLF2]
      exact Nat.le_refl _
  | withdraw w w' amount minimumAOut minimumBOut h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at hp ⊢
    unfold withdrawLiquidity at h
    ok_facts h
    try subst pool'
    simp only [Pool.effectiveA, Pool.effectiveB]
    generalize hEqA : amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outA
    generalize hEqB : amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY) = outB
    have hIdx : (pool.lpSupply - amount) + MINIMUM_LIQUIDITY
        = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount :=
      (Nat.sub_add_comm (show amount ≤ pool.lpSupply by assumption)).symm
    rw [hIdx]
    have hEA : (pool.vaultA - outA) - pool.owedA
        = (pool.vaultA - pool.owedA) - outA := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm outA pool.owedA]
    have hEB : (pool.vaultB - outB) - pool.owedB
        = (pool.vaultB - pool.owedB) - outB := by
      rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm outB pool.owedB]
    rw [hEA, hEB]
    have hA' : outA * (pool.lpSupply + MINIMUM_LIQUIDITY)
        ≤ amount * (pool.vaultA - pool.owedA) := by
      rw [← hEqA]; exact Nat.div_mul_le_self _ _
    have hB' : outB * (pool.lpSupply + MINIMUM_LIQUIDITY)
        ≤ amount * (pool.vaultB - pool.owedB) := by
      rw [← hEqB]; exact Nat.div_mul_le_self _ _
    refine withdraw_share_nondecreasing _ _ _ _ _ _ ?_ ?_
    · exact hA'
    · exact hB'
  | swap w w' inputIsA input minimumOutput h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at hp ⊢
    unfold swapTokens at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      refine Nat.mul_le_mul ?_ (Nat.le_refl _)
      assumption
  | claim w w' h =>
    simp only [Pool.effectiveA, Pool.effectiveB] at hp ⊢
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨hP, -⟩ := h
      have hA : pool'.vaultA - pool'.owedA = pool.vaultA - pool.owedA := by
        rw [← hP]; simp only [Pool.effectiveA, Pool.effectiveB]; omega
      have hB : pool'.vaultB - pool'.owedB = pool.vaultB - pool.owedB := by
        rw [← hP]; simp only [Pool.effectiveA, Pool.effectiveB]; omega
      have hS : pool'.lpSupply = pool.lpSupply := by rw [← hP]
      rw [hA, hB, hS]
      simp_all
