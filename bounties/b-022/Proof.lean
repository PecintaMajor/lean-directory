import Geppetto

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- ---- Arithmetic helpers (Nat forms; omega does not handle UInt64 here). ----
  have htgtN : target.toNat ≤ 2 ^ 64 - 256 := by
    have h := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    rw [hmax] at h; exact h
  have hRN : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have h := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    rw [hmax] at h; exact h
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hadd_assoc : ∀ (x c1 c2 : UInt64), x + c1 + c2 = x + (c1 + c2) := fun x c1 c2 => by
    apply UInt64.toBitVec_inj.mp; exact BitVec.add_assoc x.toBitVec c1.toBitVec c2.toBitVec
  have hTgtAdd : ∀ c : UInt64, c.toNat ≤ 96 → (target + c).toNat = target.toNat + c.toNat := by
    intro c hc
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h96 : (ABI.accDataOffset + 8).toNat = 96 := by decide
  have h80' : (ABI.accLamportsOffset + 8).toNat = 80 := by decide
  have hRAdd8 : ((recipient + ABI.accLamportsOffset) + 8).toNat =
      (recipient + ABI.accLamportsOffset).toNat + 8 := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
  -- Any target offset ≤ 88 stays in bounds.
  have hTgtBound : ∀ o : UInt64, o.toNat ≤ 88 → target + o ≤ 0xFFFFFFFFFFFFFFF7 := by
    intro o ho
    apply UInt64.le_iff_toNat_le.mpr
    rw [hTgtAdd o (by omega)]
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    rw [hmax]; omega
  -- Target-target disjointness: (target+o1)+8 ≤ target+o2 when o1+8 ≤ o2.
  have hTT : ∀ o1 o2 : UInt64, o1.toNat + 8 ≤ o2.toNat → o2.toNat ≤ 88 →
      (target + o1) + 8 ≤ target + o2 := by
    intro o1 o2 h12 h2
    have ho1 : (o1 + 8).toNat = o1.toNat + 8 := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
    have hL : (target + o1 + 8).toNat = target.toNat + o1.toNat + 8 := by
      rw [show target + o1 + 8 = target + (o1 + 8) from hadd_assoc _ _ _, hTgtAdd _ (by omega), ho1]
      omega
    have hR : (target + o2).toNat = target.toNat + o2.toNat := hTgtAdd o2 (by omega)
    apply UInt64.le_iff_toNat_le.mpr
    rw [hL, hR]; omega
  -- Recipient lamport word vs target lamport word (from hdisj, both cases).
  have hRT : (recipient + ABI.accLamportsOffset) + 8 ≤ target + ABI.accLamportsOffset ∨
      (target + ABI.accLamportsOffset) + 8 ≤ recipient + ABI.accLamportsOffset := by
    rcases hdisj with h1 | h2
    · left
      have h1N : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 := by
        have h := UInt64.le_iff_toNat_le.mp h1
        rw [hRAdd8, hTgtAdd _ (by decide : (40 : UInt64).toNat ≤ 96)] at h
        exact h
      apply UInt64.le_iff_toNat_le.mpr
      rw [hRAdd8, hTgtAdd _ (by decide : (72 : UInt64).toNat ≤ 96)]
      omega
    · right
      have h2N : target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
        have h := UInt64.le_iff_toNat_le.mp h2
        have hL : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
          rw [show target + ABI.accDataOffset + 8 = target + (ABI.accDataOffset + 8) from hadd_assoc _ _ _]
          rw [hTgtAdd _ (by decide : (ABI.accDataOffset + 8).toNat ≤ 96), h96]
        rw [hL] at h; exact h
      apply UInt64.le_iff_toNat_le.mpr
      have hL : (target + ABI.accLamportsOffset + 8).toNat = target.toNat + 80 := by
        rw [show target + ABI.accLamportsOffset + 8 = target + (ABI.accLamportsOffset + 8) from hadd_assoc _ _ _]
        rw [hTgtAdd _ (by decide : (ABI.accLamportsOffset + 8).toNat ≤ 96), h80']
      rw [hL]; omega
  -- Recipient lamport word vs any target word at offset o ≥ 40 (both hdisj cases).
  have hRT2 : ∀ o : UInt64, 40 ≤ o.toNat → o.toNat ≤ 88 →
      (recipient + ABI.accLamportsOffset) + 8 ≤ target + o ∨
      (target + o) + 8 ≤ recipient + ABI.accLamportsOffset := by
    intro o ho1 ho2
    rcases hdisj with h1 | h2
    · left
      have h1N : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 := by
        have h := UInt64.le_iff_toNat_le.mp h1
        rw [hRAdd8, hTgtAdd _ (by decide : (40 : UInt64).toNat ≤ 96)] at h
        exact h
      apply UInt64.le_iff_toNat_le.mpr
      rw [hRAdd8, hTgtAdd o (by omega)]; omega
    · right
      have h2N : target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
        have h := UInt64.le_iff_toNat_le.mp h2
        have hL : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
          rw [show target + ABI.accDataOffset + 8 = target + (ABI.accDataOffset + 8) from hadd_assoc _ _ _]
          rw [hTgtAdd _ (by decide : (ABI.accDataOffset + 8).toNat ≤ 96), h96]
        rw [hL] at h; exact h
      apply UInt64.le_iff_toNat_le.mpr
      have ho : (o + 8).toNat = o.toNat + 8 := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h8]
      have hL : (target + o + 8).toNat = target.toNat + o.toNat + 8 := by
        rw [show target + o + 8 = target + (o + 8) from hadd_assoc _ _ _, hTgtAdd _ (by omega), ho]
        omega
      rw [hL]; omega
  -- ---- Preconditions (same case split as close_requires_writable_and_no_overflow). ----
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, hWt⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, hWr⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRecLam sadd =>
            rw [hadd] at h
            obtain ⟨hNoOv, hNewRec, hNewRecNat, hsadd⟩ :=
              (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRecLam s sadd).mp hadd
            rw [hsadd] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 LeanSVM.AccountView.dataPtr
              LeanSVM.AccountView.ownerPtr at h
            dsimp only [bind, SolanaM.bind] at h
            by_cases hd : (((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRecLam).readU64
                (target + ABI.accDataLenOffset)) ≥ 8
            · rw [ite_eq_left hd] at h
              have hs' : s' = (((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                  (recipient + ABI.accLamportsOffset) newRecLam).writeU64
                  (target + ABI.accDataOffset) 0).writeU64
                  (target + ABI.accDataLenOffset) 0).writeU64
                  (target + ABI.accOwnerOffset) 0).writeU64
                  (target + ABI.accOwnerOffset + 8) 0).writeU64
                  (target + ABI.accOwnerOffset + 16) 0).writeU64
                  (target + ABI.accOwnerOffset + 24) 0 := by
                cases h; rfl
              rw [hs']
              simp only [hadd_assoc]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 24) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 16) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 8) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT ABI.accOwnerOffset ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hTT ABI.accLamportsOffset ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hTT ABI.accLamportsOffset ABI.accDataOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ hRT hrec (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_same]
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 24) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 16) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 8) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 ABI.accOwnerOffset (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 ABI.accDataLenOffset (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 ABI.accDataOffset (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_same]
                exact hNewRec
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 24) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 16) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 8) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT ABI.accOwnerOffset ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_same]
              · intro k hk
                have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hxNat : (target + (ABI.accOwnerOffset + k)).toNat = target.toNat + 40 + k.toNat := by
                  have h40' : (ABI.accOwnerOffset).toNat = 40 := h40
                  have hok : (ABI.accOwnerOffset + k).toNat = 40 + k.toNat := by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h40']
                  rw [hTgtAdd _ (by omega), hok]
                  omega
                have hb40 : target + ABI.accOwnerOffset ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb48 : target + (ABI.accOwnerOffset + 8) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb56 : target + (ABI.accOwnerOffset + 16) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb64 : target + (ABI.accOwnerOffset + 24) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have ha40N : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset).toNat ≤ 96), h40]
                have ha48N : (target + (ABI.accOwnerOffset + 8)).toNat = target.toNat + 48 := by
                  have h48 : (ABI.accOwnerOffset + 8).toNat = 48 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 8).toNat ≤ 96), h48]
                have ha56N : (target + (ABI.accOwnerOffset + 16)).toNat = target.toNat + 56 := by
                  have h56 : (ABI.accOwnerOffset + 16).toNat = 56 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 16).toNat ≤ 96), h56]
                have ha64N : (target + (ABI.accOwnerOffset + 24)).toNat = target.toNat + 64 := by
                  have h64 : (ABI.accOwnerOffset + 24).toNat = 64 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 24).toNat ≤ 96), h64]
                rcases (by omega : k.toNat < 8 ∨ 8 ≤ k.toNat ∧ k.toNat < 16 ∨ 16 ≤ k.toNat ∧ k.toNat < 24 ∨ 24 ≤ k.toNat ∧ k.toNat < 32) with h1 | h2 | h3 | h4
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb56 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha56N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb48 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha48N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha40N]; omega) (by rw [ha40N, hxNat]; omega) (by rw [ha40N, hxNat]; omega)]
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb56 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha56N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha48N]; omega) (by rw [ha48N, hxNat]; omega) (by rw [ha48N, hxNat]; omega)]
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha56N]; omega) (by rw [ha56N, hxNat]; omega) (by rw [ha56N, hxNat]; omega)]
                · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha64N]; omega) (by rw [ha64N, hxNat]; omega) (by rw [ha64N, hxNat]; omega)]
            · rw [ite_eq_right hd] at h
              have hs' : s' = ((((((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                  (recipient + ABI.accLamportsOffset) newRecLam).writeU64
                  (target + ABI.accDataLenOffset) 0).writeU64
                  (target + ABI.accOwnerOffset) 0).writeU64
                  (target + ABI.accOwnerOffset + 8) 0).writeU64
                  (target + ABI.accOwnerOffset + 16) 0).writeU64
                  (target + ABI.accOwnerOffset + 24) 0 := by
                cases h; rfl
              rw [hs']
              simp only [hadd_assoc]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 24) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 16) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 8) ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT ABI.accOwnerOffset ABI.accLamportsOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (hTT ABI.accLamportsOffset ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ hRT hrec (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_same]
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 24) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 16) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 (ABI.accOwnerOffset + 8) (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 ABI.accOwnerOffset (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (hRT2 ABI.accDataLenOffset (by decide) (by decide)).symm (hTgtBound _ (by decide)) hrec,
                    SvmState.readU64_writeU64_same]
                exact hNewRec
              · rw [SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 24) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 16) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT (ABI.accOwnerOffset + 8) ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inl (hTT ABI.accOwnerOffset ABI.accDataLenOffset (by decide) (by decide))) (hTgtBound _ (by decide)) (hTgtBound _ (by decide)),
                    SvmState.readU64_writeU64_same]
              · intro k hk
                have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
                have hxNat : (target + (ABI.accOwnerOffset + k)).toNat = target.toNat + 40 + k.toNat := by
                  have h40' : (ABI.accOwnerOffset).toNat = 40 := h40
                  have hok : (ABI.accOwnerOffset + k).toNat = 40 + k.toNat := by
                    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), h40']
                  rw [hTgtAdd _ (by omega), hok]
                  omega
                have hb40 : target + ABI.accOwnerOffset ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb48 : target + (ABI.accOwnerOffset + 8) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb56 : target + (ABI.accOwnerOffset + 16) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have hb64 : target + (ABI.accOwnerOffset + 24) ≤ 0xFFFFFFFFFFFFFFF7 := hTgtBound _ (by decide)
                have ha40N : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset).toNat ≤ 96), h40]
                have ha48N : (target + (ABI.accOwnerOffset + 8)).toNat = target.toNat + 48 := by
                  have h48 : (ABI.accOwnerOffset + 8).toNat = 48 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 8).toNat ≤ 96), h48]
                have ha56N : (target + (ABI.accOwnerOffset + 16)).toNat = target.toNat + 56 := by
                  have h56 : (ABI.accOwnerOffset + 16).toNat = 56 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 16).toNat ≤ 96), h56]
                have ha64N : (target + (ABI.accOwnerOffset + 24)).toNat = target.toNat + 64 := by
                  have h64 : (ABI.accOwnerOffset + 24).toNat = 64 := by decide
                  rw [hTgtAdd _ (by decide : (ABI.accOwnerOffset + 24).toNat ≤ 96), h64]
                rcases (by omega : k.toNat < 8 ∨ 8 ≤ k.toNat ∧ k.toNat < 16 ∨ 16 ≤ k.toNat ∧ k.toNat < 24 ∨ 24 ≤ k.toNat ∧ k.toNat < 32) with h1 | h2 | h3 | h4
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb56 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha56N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb48 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha48N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha40N]; omega) (by rw [ha40N, hxNat]; omega) (by rw [ha40N, hxNat]; omega)]
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb56 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha56N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha48N]; omega) (by rw [ha48N, hxNat]; omega) (by rw [ha48N, hxNat]; omega)]
                · rw [LeanSVM.SvmState.mem_writeU64_outside _ _ _ _ hb64 (Or.inl (by
                      apply UInt64.lt_iff_toNat_lt.mpr; rw [hxNat, ha64N]; omega)),
                      LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha56N]; omega) (by rw [ha56N, hxNat]; omega) (by rw [ha56N, hxNat]; omega)]
                · rw [LeanSVM.CPI.mem_writeU64_zero_inside _ _ _ (by rw [ha64N]; omega) (by rw [ha64N, hxNat]; omega) (by rw [ha64N, hxNat]; omega)]
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
