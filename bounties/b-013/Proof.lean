import FoundraSpendQuota

open LeanSVM LeanSVM.Verify
set_option linter.unusedSimpArgs false
namespace Foundra.SpendQuota

private theorem frameWrite (state : SvmState) (base addr off v : UInt64)
    (fits : base.toNat + 72 ≤ 2 ^ 64) (offFits : off.toNat + 8 ≤ 72)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat) :
    (state.writeU64 (base + off) v).readU8 addr = state.readU8 addr := by
  have away (i : UInt64) (hi : i.toNat < 8) : (addr == (base + off) + i) = false := by
    rw [beq_eq_false_iff_ne]
    intro eq
    have hb : (base + off).toNat = base.toNat + off.toNat :=
      u64_add_toNat_noWrap (by omega)
    have he := congrArg UInt64.toNat eq
    rw [u64_add_toNat_noWrap (by rw [hb]; omega), hb] at he
    omega
  simp only [SvmState.readU8, SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
  simp only [UInt64.add_assoc]
  simp only [show (2 + 1 : UInt64) = 3 by decide, show (4 + 1 : UInt64) = 5 by decide,
    show (4 + 2 : UInt64) = 6 by decide]
  simp only [← UInt64.add_assoc]
  have h0 : addr ≠ base + off := by
    simpa [beq_eq_false_iff_ne] using away 0 (by decide)
  have h7 : addr ≠ base + off + 4 + 3 := by
    simpa [beq_eq_false_iff_ne, UInt64.add_assoc, show (4 + 3 : UInt64) = 7 by decide] using away 7 (by decide)
  simp [h0, h7, away 1 (by decide), away 2 (by decide), away 3 (by decide), away 4 (by decide), away 5 (by decide), away 6 (by decide)]

private theorem frameInit (quota authority : AccountView) (budget cap : UInt64)
    (state result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (accepted : SolanaM.runEntry (initializeQuota quota authority budget cap) state = (0, result)) :
    result.readU8 addr = state.readU8 addr := by
  by_cases unsigned : state.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, rawLoadU8,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, SolanaM.runEntry, unsigned] at accepted
    exact ((by decide : Err.missingRequiredSignature ≠ 0) accepted.1).elim
  by_cases fresh : state.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (cap != 0 && cap <= budget) = true
    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
        AccountView.writeDataU64, AccountView.dataPtr, rawLoadU8, rawLoadU64, rawStoreU64,
        pubkeyCopy, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
        SolanaM.runEntry, unsigned, fresh, valid, ← UInt64.add_assoc] at accepted
      subst result
      change (quota + ABI.accDataOffset).toNat + 72 ≤ 2 ^ 64 at fits
      change addr.toNat < (quota + ABI.accDataOffset).toNat ∨ (quota + ABI.accDataOffset).toNat + 72 ≤ addr.toNat at outside
      have z (st : SvmState) (v : UInt64) := frameWrite st (quota + ABI.accDataOffset) addr 0 v fits (by decide) outside
      simp only [UInt64.add_zero] at z
      change _ = _
      rw [z]
      rw [frameWrite _ (quota + ABI.accDataOffset) addr sequenceOffset _ fits (by decide) outside,
          frameWrite _ (quota + ABI.accDataOffset) addr reservedOffset _ fits (by decide) outside,
          frameWrite _ (quota + ABI.accDataOffset) addr perRequestOffset _ fits (by decide) outside,
          frameWrite _ (quota + ABI.accDataOffset) addr budgetOffset _ fits (by decide) outside]
      rw [UInt64.add_assoc (quota + ABI.accDataOffset) authorityOffset 24,
          frameWrite _ (quota + ABI.accDataOffset) addr (authorityOffset + 24) _ fits (by decide) outside,
          UInt64.add_assoc (quota + ABI.accDataOffset) authorityOffset 16,
          frameWrite _ (quota + ABI.accDataOffset) addr (authorityOffset + 16) _ fits (by decide) outside,
          UInt64.add_assoc (quota + ABI.accDataOffset) authorityOffset 8,
          frameWrite _ (quota + ABI.accDataOffset) addr (authorityOffset + 8) _ fits (by decide) outside,
          frameWrite _ (quota + ABI.accDataOffset) addr authorityOffset _ fits (by decide) outside]
    · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
        rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
        SolanaM.fail, SolanaM.runEntry, unsigned, fresh, valid] at accepted
      exact ((by decide : Err.invalidArgument ≠ 0) accepted.1).elim
  · simp [initializeQuota, AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
      rawLoadU8, rawLoadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, SolanaM.pure,
      SolanaM.fail, SolanaM.runEntry, unsigned, fresh] at accepted
    exact ((by decide : Err.accountAlreadyInitialized ≠ 0) accepted.1).elim

private theorem b013ReserveStep (quota authority : AccountView) (sequence amount : UInt64)
    (state : SvmState) :
    let base := AccountView.dataPtr quota
    reserveQuota quota authority sequence amount state =
      if state.readU64 base ≠ 1 then .err Err.uninitializedAccount state
      else if readPubkey state (base + authorityOffset) ≠ readPubkey state (AccountView.keyPtr authority)
        then .err Err.incorrectProgramId state
      else match reserve (state.readU64 (base + budgetOffset))
          (state.readU64 (base + perRequestOffset)) (state.readU64 (base + reservedOffset))
          (state.readU64 (base + sequenceOffset)) sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next := by
  let keyPtr := quota + ABI.accDataOffset + authorityOffset
  have keyCheck := (pubkeyEq_ok_iff keyPtr (AccountView.keyPtr authority)
    (decide (readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)))
    state state).mpr ⟨rfl, rfl⟩
  by_cases initialized : state.readU64 (quota + ABI.accDataOffset) = 1
  · by_cases key : readPubkey state keyPtr = readPubkey state (AccountView.keyPtr authority)
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, AccountView.writeDataU64, rawLoadU64,
        rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, ← UInt64.add_assoc,
        AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) = _ from key]
      let base := quota + ABI.accDataOffset
      generalize reserve (state.readU64 (base + budgetOffset)) (state.readU64 (base + perRequestOffset))
        (state.readU64 (base + reservedOffset)) (state.readU64 (base + sequenceOffset)) sequence amount state = outcome
      cases outcome <;> rfl
    · simp [reserveQuota, requireKeyEq, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr, initialized,
        show pubkeyEq (quota + ABI.accDataOffset + authorityOffset) authority.keyPtr state = _ from keyCheck,
        key, show readPubkey state (quota + ABI.accDataOffset + authorityOffset) ≠ _ from key]
  · simp [reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
      SolanaM.require, SolanaM.fail, AccountView.dataPtr, initialized]

private theorem b013ReserveError (budget cap reserved expected sequence amount code : UInt64)
    (state next : SvmState) (failed : reserve budget cap reserved expected sequence amount state = .err code next) :
    code ≠ 0 ∧ next = state := by
  unfold reserve at failed
  split at failed
  · cases failed; exact ⟨by decide, rfl⟩
  · split at failed
    · cases failed; exact ⟨by decide, rfl⟩
    · split at failed
      · cases failed; exact ⟨by decide, rfl⟩
      · split at failed
        · cases failed; exact ⟨by decide, rfl⟩
        · cases failed


private theorem frameReserve (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState) (addr : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (accepted : SolanaM.runEntry (reserveQuota quota authority sequence amount) state = (0, result)) :
    result.readU8 addr = state.readU8 addr := by
  let base := AccountView.dataPtr quota
  let budget := state.readU64 (base + budgetOffset)
  let cap := state.readU64 (base + perRequestOffset)
  let reserved := state.readU64 (base + reservedOffset)
  let expected := state.readU64 (base + sequenceOffset)
  have step := b013ReserveStep quota authority sequence amount state
  unfold SolanaM.runEntry at accepted
  by_cases initialized : state.readU64 (AccountView.dataPtr quota) = 1
  · by_cases key : readPubkey state (AccountView.dataPtr quota + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority)
    · simp only [initialized, key, ne_self_iff_false, ↓reduceIte] at step
      change reserveQuota quota authority sequence amount state =
        (match reserve budget cap reserved expected sequence amount state with
        | .ok values next =>
          .ok () ((next.writeU64 (base + reservedOffset) values.1).writeU64 (base + sequenceOffset) values.2)
        | .err code next => .err code next) at step
      cases outcome : reserve budget cap reserved expected sequence amount state with
      | err code next =>
        have rejected := b013ReserveError _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome] at accepted
        exact (rejected.1 (congrArg Prod.fst accepted)).elim
      | ok values next =>
        obtain ⟨total, following⟩ := values
        obtain ⟨_, _, _, _, _, _, _, sameState⟩ := successfulReservation _ _ _ _ _ _ _ _ _ _ outcome
        rw [step, outcome] at accepted
        change (0, (next.writeU64 (base + reservedOffset) total).writeU64 (base + sequenceOffset) following) = (0, result) at accepted
        have hs := congrArg Prod.snd accepted
        change (next.writeU64 (base + reservedOffset) total).writeU64 (base + sequenceOffset) following = result at hs
        rw [← hs, sameState,
          frameWrite _ base addr sequenceOffset _ fits (by decide) outside,
          frameWrite _ base addr reservedOffset _ fits (by decide) outside]
    · simp [initialized, key] at step
      rw [step] at accepted
      exact (by decide : Err.incorrectProgramId ≠ 0) (congrArg Prod.fst accepted) |>.elim
  · simp [initialized] at step
    rw [step] at accepted
    exact (by decide : Err.uninitializedAccount ≠ 0) (congrArg Prod.fst accepted) |>.elim

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  let authority := if state.mem (Input.firstAccount input) = ABI.nonDupMarker then
      Input.firstAccount input + ((state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    else Input.firstAccount input + 8
  have second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state :=
    AccountView.nextCursor_exact _ _
  have hc : state.readU64 input = 2 := by
    by_cases hn : state.readU64 input = 2
    · exact hn
    · simp [entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.fail, SolanaM.runEntry, hn] at accepted
      exact ((by decide : Err.invalidArgument ≠ 0) accepted.1).elim
  let after := if state.mem authority = ABI.nonDupMarker then
      authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&& ABI.align8Mask)
    else authority + 8
  have ha : AccountView.nextCursor authority state = .ok after state :=
    AccountView.nextCursor_exact _ _
  have hp : Input.parse2 input state = .ok (Input.firstAccount input, authority,
      {ptr := after + 8, len := state.readU64 after}, after + 8 + state.readU64 after) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, Bind.bind, Pure.pure,
      SolanaM.bind, SolanaM.pure, SolanaM.require, hc, second, ha, Input.skipAccounts]
  let quota := Input.firstAccount input
  let programId := after + 8 + state.readU64 after
  have ownerCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr quota) programId
    (decide (readPubkey state (AccountView.ownerPtr quota) = readPubkey state programId))
    state state).mpr ⟨rfl, rfl⟩
  simp only [entrypoint, Input.numAccounts, Bind.bind, SolanaM.require] at accepted
  simp only [AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
    AccountView.requireSigner, AccountView.isSigner, AccountView.dataLen, requireKeyEq,
    rawLoadU8, rawLoadU64, loadU64, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure,
    SolanaM.require, SolanaM.runEntry] at accepted
  simp [hc, hp, SolanaM.pure] at accepted
  have hlen : state.readU64 after = 24 := by
    by_cases hh : state.readU64 after = 24
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidInstructionData ≠ 0) accepted.1).elim
  simp [hlen, SolanaM.pure] at accepted
  have hnd0 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker := by
    by_cases hh : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hnd0, SolanaM.pure] at accepted
  have hnd1 : state.readU8 authority = ABI.nonDupMarker := by
    by_cases hh : state.readU8 authority = ABI.nonDupMarker
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hnd1, SolanaM.pure] at accepted
  have hwr : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0 := by
    intro hh
    simp [hh, SolanaM.fail] at accepted
    exact (by decide : Err.invalidAccountData ≠ 0) accepted.1
  simp [hwr, SolanaM.pure] at accepted
  have hsig : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    intro hh
    simp [hh, SolanaM.fail] at accepted
    exact (by decide : Err.missingRequiredSignature ≠ 0) accepted.1
  simp [hsig, SolanaM.pure] at accepted
  have ownerCheck' : pubkeyEq (Input.firstAccount input).ownerPtr (after + 8 + 24) state =
      .ok (decide (readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24))) state := by
    simpa [quota, programId, hlen] using ownerCheck
  rw [ownerCheck'] at accepted
  have ho : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24) := by
    by_cases hh : readPubkey state (Input.firstAccount input).ownerPtr = readPubkey state (after + 8 + 24)
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.illegalOwner ≠ 0) accepted.1).elim
  simp [ho, SolanaM.pure] at accepted
  have hsize : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize := by
    by_cases hh : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) = quotaSize
    · exact hh
    · simp [hh, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidAccountData ≠ 0) accepted.1).elim
  simp [hsize, SolanaM.pure] at accepted
  by_cases hop1 : state.readU64 (after + 8) = 1
  · simp [hop1] at accepted
    exact frameInit _ _ _ _ _ _ addr fits outside accepted
  · simp [hop1] at accepted
    by_cases hop2 : state.readU64 (after + 8) = 2
    · simp [hop2] at accepted
      exact frameReserve _ _ _ _ _ _ addr fits outside accepted
    · simp [hop2, SolanaM.fail] at accepted
      exact ((by decide : Err.invalidInstructionData ≠ 0) accepted.1).elim
