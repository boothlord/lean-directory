import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- Generic helpers: error codes are never zero, and read-only steps keep the state.
  have bind_ne {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (hm : ∀ s c s', m s = .err c s' → c ≠ 0)
      (hf : ∀ a s c s', f a s = .err c s' → c ≠ 0) :
      ∀ s c s', (m >>= f) s = .err c s' → c ≠ 0 := by
    intro s c s' h
    cases hm' : m s with
    | err c' s2 =>
      have hbind : (m >>= f) s = .err c' s2 := by simp [Bind.bind, SolanaM.bind, hm']
      rw [hbind] at h; cases h; exact hm s c s' hm'
    | ok a s1 =>
      have hbind : (m >>= f) s = f a s1 := by simp [Bind.bind, SolanaM.bind, hm']
      rw [hbind] at h; exact hf a s1 c s' h
  have pure_ne {α : Type} (a : α) :
      ∀ s c s', (Pure.pure a : SolanaM α) s = .err c s' → c ≠ 0 := by
    intro s c s' h; cases h
  have fail_ne {α : Type} {code : UInt64} (hc : code ≠ 0) :
      ∀ s c s', (SolanaM.fail code : SolanaM α) s = .err c s' → c ≠ 0 := by
    intro s c s' h; cases h; exact hc
  have require_ne {cond : Bool} {code : UInt64} (hc : code ≠ 0) :
      ∀ s c s', SolanaM.require cond code s = .err c s' → c ≠ 0 := by
    intro s c s' h
    unfold SolanaM.require at h
    split at h
    · cases h
    · cases h; exact hc
  have load8_ne (p : Ptr) : ∀ s c s', rawLoadU8 p s = .err c s' → c ≠ 0 := by
    intro s c s' h; unfold rawLoadU8 at h; cases h
  have load64_ne (p : Ptr) : ∀ s c s', rawLoadU64 p s = .err c s' → c ≠ 0 := by
    intro s c s' h; unfold rawLoadU64 at h; cases h
  have store64_ne (p : Ptr) (v : UInt64) :
      ∀ s c s', rawStoreU64 p v s = .err c s' → c ≠ 0 := by
    intro s c s' h; unfold rawStoreU64 at h; cases h
  have nextCursor_ne (acc : AccountView) :
      ∀ s c s', AccountView.nextCursor acc s = .err c s' → c ≠ 0 := by
    unfold AccountView.nextCursor
    apply bind_ne (load8_ne acc)
    intro dup
    split
    · apply bind_ne (load64_ne _)
      intro dlen
      exact pure_ne _
    · exact pure_ne _
  have skip_ne : ∀ (n : Nat) (remaining : UInt64), remaining.toNat = n →
      ∀ cursor s c s', Input.skipAccounts cursor remaining s = .err c s' → c ≠ 0 := by
    intro n
    induction n with
    | zero =>
      intro remaining hrem cursor s c s' h
      have hzero : remaining = 0 := UInt64.toNat_inj.mp (by rw [hrem]; rfl)
      subst hzero
      rw [Input.skipAccounts] at h
      simp only [↓reduceDIte] at h
      cases h
    | succ n ih =>
      intro remaining hrem cursor s c s' h
      have hne : remaining ≠ 0 := by
        intro hz; rw [hz] at hrem; simp at hrem
      rw [Input.skipAccounts] at h
      simp only [hne, ↓reduceDIte] at h
      refine bind_ne (nextCursor_ne cursor) ?_ s c s' h
      intro next s1 c1 s1' h1
      refine ih (remaining - 1) ?_ next s1 c1 s1' h1
      have hpos : 0 < remaining.toNat := by rw [hrem]; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
      simp [hrem]
  have parse2_ne (inp : Ptr) :
      ∀ s c s', Input.parse2 inp s = .err c s' → c ≠ 0 := by
    unfold Input.parse2 Input.numAccounts
    apply bind_ne (load64_ne inp)
    intro n
    apply bind_ne (require_ne (by decide))
    intro _
    apply bind_ne (nextCursor_ne _)
    intro acc1
    apply bind_ne (nextCursor_ne _)
    intro after1
    apply bind_ne (skip_ne _ _ rfl after1)
    intro after
    apply bind_ne (load64_ne after)
    intro ixLen
    exact pure_ne _
  have pubkeyEq_ne (p1 p2 : Ptr) :
      ∀ s c s', pubkeyEq p1 p2 s = .err c s' → c ≠ 0 := by
    unfold pubkeyEq
    apply bind_ne (load64_ne p1); intro a0
    apply bind_ne (load64_ne p2); intro b0
    split
    · exact pure_ne _
    apply bind_ne (load64_ne _); intro a1
    apply bind_ne (load64_ne _); intro b1
    split
    · exact pure_ne _
    apply bind_ne (load64_ne _); intro a2
    apply bind_ne (load64_ne _); intro b2
    split
    · exact pure_ne _
    apply bind_ne (load64_ne _); intro a3
    apply bind_ne (load64_ne _); intro b3
    exact pure_ne _
  have requireKeyEq_ne (p1 p2 : Ptr) {err : UInt64} (hc : err ≠ 0) :
      ∀ s c s', requireKeyEq p1 p2 err s = .err c s' → c ≠ 0 := by
    unfold requireKeyEq
    apply bind_ne (pubkeyEq_ne p1 p2)
    intro eq
    exact require_ne hc
  have requireSigner_ne (acc : AccountView) :
      ∀ s c s', (AccountView.requireSigner acc) s = .err c s' → c ≠ 0 := by
    unfold AccountView.requireSigner AccountView.isSigner
    apply bind_ne _ _
    · apply bind_ne (load8_ne _)
      intro b
      exact pure_ne _
    · intro ok
      exact require_ne (by decide)
  have requireWritable_ne (acc : AccountView) :
      ∀ s c s', (AccountView.requireWritable acc) s = .err c s' → c ≠ 0 := by
    unfold AccountView.requireWritable AccountView.isWritable
    apply bind_ne _ _
    · apply bind_ne (load8_ne _)
      intro b
      exact pure_ne _
    · intro ok
      exact require_ne (by decide)
  have requireNonDup_ne (acc : AccountView) :
      ∀ s c s', (AccountView.requireNonDup acc) s = .err c s' → c ≠ 0 := by
    unfold AccountView.requireNonDup
    apply bind_ne (load8_ne acc)
    intro b
    exact require_ne (by decide)
  have pubkeyCopy_ne (dst src : Ptr) :
      ∀ s c s', pubkeyCopy dst src s = .err c s' → c ≠ 0 := by
    unfold pubkeyCopy
    apply bind_ne (load64_ne src); intro w0
    apply bind_ne (store64_ne dst w0); intro _
    apply bind_ne (load64_ne _); intro w1
    apply bind_ne (store64_ne _ w1); intro _
    apply bind_ne (load64_ne _); intro w2
    apply bind_ne (store64_ne _ w2); intro _
    apply bind_ne (load64_ne _); intro w3
    exact store64_ne _ w3
  have initialize_ne (quota auth : AccountView) (budget perRequest : UInt64) :
      ∀ s c s', initializeQuota quota auth budget perRequest s = .err c s' → c ≠ 0 := by
    unfold initializeQuota AccountView.readDataU64 AccountView.writeDataU64
    apply bind_ne (requireSigner_ne quota); intro _
    apply bind_ne (load64_ne _); intro version
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (pubkeyCopy_ne _ _); intro _
    apply bind_ne (store64_ne _ _); intro _
    apply bind_ne (store64_ne _ _); intro _
    apply bind_ne (store64_ne _ _); intro _
    apply bind_ne (store64_ne _ _); intro _
    exact store64_ne _ _
  have reserve_ne (budget perRequest reserved expected sequence amount : UInt64) :
      ∀ s c s', reserve budget perRequest reserved expected sequence amount s = .err c s' → c ≠ 0 := by
    intro s c s' h
    unfold reserve at h
    split at h
    · cases h; decide
    split at h
    · cases h; decide
    split at h
    · cases h; decide
    split at h
    · cases h; decide
    · cases h
  have reserveQuota_ne (quota auth : AccountView) (sequence amount : UInt64) :
      ∀ s c s', reserveQuota quota auth sequence amount s = .err c s' → c ≠ 0 := by
    unfold reserveQuota AccountView.readDataU64 AccountView.writeDataU64
    apply bind_ne (load64_ne _); intro version
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (requireKeyEq_ne _ _ (by decide)); intro _
    apply bind_ne (load64_ne _); intro budget
    apply bind_ne (load64_ne _); intro perRequest
    apply bind_ne (load64_ne _); intro reserved
    apply bind_ne (load64_ne _); intro expected
    apply bind_ne (reserve_ne _ _ _ _ _ _); intro values
    apply bind_ne (store64_ne _ _); intro _
    exact store64_ne _ _
  have entrypoint_ne :
      ∀ s c s', entrypoint input s = .err c s' → c ≠ 0 := by
    unfold entrypoint Input.numAccounts AccountView.dataLen loadU64
    apply bind_ne (load64_ne input); intro count
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (parse2_ne input); intro parsed
    obtain ⟨quota, auth, ix, programId⟩ := parsed
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (requireNonDup_ne quota); intro _
    apply bind_ne (requireNonDup_ne auth); intro _
    apply bind_ne (requireWritable_ne quota); intro _
    apply bind_ne (requireSigner_ne auth); intro _
    apply bind_ne (requireKeyEq_ne _ _ (by decide)); intro _
    apply bind_ne (load64_ne _); intro size
    apply bind_ne (require_ne (by decide)); intro _
    apply bind_ne (load64_ne _); intro operation
    apply bind_ne (load64_ne _); intro first
    apply bind_ne (load64_ne _); intro secondv
    intro s c s' h
    split at h
    · exact initialize_ne quota auth first secondv s c s' h
    split at h
    · exact reserveQuota_ne quota auth first secondv s c s' h
    · cases h; decide
  -- Accepted with code 0 therefore means the entrypoint returned ok.
  have hok : entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : entrypoint input state with
    | ok u s' =>
      cases u
      rw [h] at accepted
      cases accepted
      rfl
    | err c s' =>
      rw [h] at accepted
      cases accepted
      exact absurd rfl (entrypoint_ne state 0 result h)
  -- Destructure the successful entrypoint run.
  unfold entrypoint at hok
  rw [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, hok⟩ := hok
  have hs1 : s1 = state := by
    have := (rawLoadU64_ok_iff input count state s1).mp hcount
    exact this.2
  subst s1
  rw [bind_ok_iff] at hok
  obtain ⟨_, s2, hreq, hok⟩ := hok
  have hs2 : s2 = state := ((require_ok_iff _ _ _ _ _).mp hreq).2
  subst s2
  rw [bind_ok_iff] at hok
  obtain ⟨parsed, s3, hparse, hok⟩ := hok
  obtain ⟨quota, auth, ix, programId⟩ := parsed
  -- Identify the parsed accounts and the unchanged state.
  have hquota : quota = Input.firstAccount input ∧ auth = authority ∧ s3 = state := by
    unfold Input.parse2 Input.numAccounts at hparse
    rw [bind_ok_iff] at hparse
    obtain ⟨n, t1, hn, hparse⟩ := hparse
    have ht1 : t1 = state := ((rawLoadU64_ok_iff input n state t1).mp hn).2
    subst t1
    rw [bind_ok_iff] at hparse
    obtain ⟨_, t2, hreqn, hparse⟩ := hparse
    have ht2 : t2 = state := ((require_ok_iff _ _ _ _ _).mp hreqn).2
    subst t2
    rw [bind_ok_iff] at hparse
    obtain ⟨acc1, t3, hacc1, hparse⟩ := hparse
    have hacc1eq : acc1 = authority ∧ t3 = state := by
      rw [second] at hacc1
      cases hacc1
      exact ⟨rfl, rfl⟩
    obtain ⟨hacc1a, hacc1b⟩ := hacc1eq
    subst acc1
    subst t3
    rw [bind_ok_iff] at hparse
    obtain ⟨after1, t4, hafter1, hparse⟩ := hparse
    have ht4 : t4 = state := by
      unfold AccountView.nextCursor at hafter1
      rw [bind_ok_iff] at hafter1
      obtain ⟨dup, u1, hdup, hafter1⟩ := hafter1
      have hu1 : u1 = state := ((rawLoadU8_ok_iff _ _ _ _).mp hdup).2
      subst u1
      split at hafter1
      · rw [bind_ok_iff] at hafter1
        obtain ⟨dlen, u2, hdlen, hafter1⟩ := hafter1
        have hu2 : u2 = state := ((rawLoadU64_ok_iff _ _ _ _).mp hdlen).2
        subst u2
        exact ((pure_ok_iff _ _ _ _).mp hafter1).2
      · exact ((pure_ok_iff _ _ _ _).mp hafter1).2
    subst t4
    rw [bind_ok_iff] at hparse
    obtain ⟨after, t5, hafter, hparse⟩ := hparse
    have ht5 : t5 = state := by
      have skip_state : ∀ (m : Nat) (remaining : UInt64), remaining.toNat = m →
          ∀ cursor s a s', Input.skipAccounts cursor remaining s = .ok a s' → s' = s := by
        intro m
        induction m with
        | zero =>
          intro remaining hrem cursor s a s' h
          have hzero : remaining = 0 := UInt64.toNat_inj.mp (by rw [hrem]; rfl)
          subst hzero
          rw [Input.skipAccounts] at h
          simp at h
          exact h.2
        | succ m ih =>
          intro remaining hrem cursor s a s' h
          have hne : remaining ≠ 0 := by
            intro hz; rw [hz] at hrem; simp at hrem
          rw [Input.skipAccounts] at h
          simp only [hne, ↓reduceDIte] at h
          rw [bind_ok_iff] at h
          obtain ⟨next, u1, hnext, h⟩ := h
          have hu1 : u1 = s := by
            unfold AccountView.nextCursor at hnext
            rw [bind_ok_iff] at hnext
            obtain ⟨dup, v1, hdup, hnext⟩ := hnext
            have hv1 : v1 = s := ((rawLoadU8_ok_iff _ _ _ _).mp hdup).2
            subst v1
            split at hnext
            · rw [bind_ok_iff] at hnext
              obtain ⟨dlen, v2, hdlen, hnext⟩ := hnext
              have hv2 : v2 = s := ((rawLoadU64_ok_iff _ _ _ _).mp hdlen).2
              subst v2
              exact ((pure_ok_iff _ _ _ _).mp hnext).2
            · exact ((pure_ok_iff _ _ _ _).mp hnext).2
          subst u1
          refine ih (remaining - 1) ?_ next s a s' h
          have hpos : 0 < remaining.toNat := by rw [hrem]; omega
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
          simp [hrem]
      exact skip_state _ _ rfl after1 state after t5 hafter
    subst t5
    rw [bind_ok_iff] at hparse
    obtain ⟨ixLen, t6, hixLen, hparse⟩ := hparse
    have ht6 : t6 = state := ((rawLoadU64_ok_iff _ _ _ _).mp hixLen).2
    subst t6
    have hfin := (pure_ok_iff _ _ _ _).mp hparse
    obtain ⟨hparsed, hs3⟩ := hfin
    cases hparsed
    exact ⟨rfl, rfl, hs3⟩
  obtain ⟨hq1, hq2, hq3⟩ := hquota
  subst quota
  subst auth
  subst s3
  -- The pre-dispatch checks, all on the original state.
  rw [bind_ok_iff] at hok
  obtain ⟨_, s4, hixlen, hok⟩ := hok
  have hs4 : s4 = state := ((require_ok_iff _ _ _ _ _).mp hixlen).2
  subst s4
  rw [bind_ok_iff] at hok
  obtain ⟨_, s5, hnd1, hok⟩ := hok
  have hs5 : s5 = state := ((requireNonDup_ok_iff _ _ _ _).mp hnd1).2
  subst s5
  rw [bind_ok_iff] at hok
  obtain ⟨_, s6, hnd2, hok⟩ := hok
  have hs6 : s6 = state := ((requireNonDup_ok_iff _ _ _ _).mp hnd2).2
  subst s6
  rw [bind_ok_iff] at hok
  obtain ⟨_, s7, hwr, hok⟩ := hok
  have hs7 : s7 = state := ((requireWritable_ok_iff _ _ _ _).mp hwr).2
  subst s7
  rw [bind_ok_iff] at hok
  obtain ⟨_, s8, hsign, hok⟩ := hok
  have signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧ s8 = state :=
    (requireSigner_ok_iff authority Err.missingRequiredSignature state s8).mp hsign
  obtain ⟨signer, hs8⟩ := signer
  subst s8
  rw [bind_ok_iff] at hok
  obtain ⟨_, s9, howner, hok⟩ := hok
  have hs9 : s9 = state := ((requireKeyEq_ok_iff _ _ _ _ _).mp howner).2
  subst s9
  rw [bind_ok_iff] at hok
  obtain ⟨size, s10, hsize0, hok⟩ := hok
  have hs10 : s10 = state := by
    unfold AccountView.dataLen at hsize0
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hsize0).2
  subst s10
  rw [bind_ok_iff] at hok
  obtain ⟨_, s11, hsize, hok⟩ := hok
  have hs11 : s11 = state := ((require_ok_iff _ _ _ _ _).mp hsize).2
  subst s11
  rw [bind_ok_iff] at hok
  obtain ⟨operation, s12, hop, hok⟩ := hok
  have hs12 : s12 = state := by
    unfold loadU64 at hop
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hop).2
  subst s12
  rw [bind_ok_iff] at hok
  obtain ⟨first, s13, hfirst, hok⟩ := hok
  have hs13 : s13 = state := by
    unfold loadU64 at hfirst
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hfirst).2
  subst s13
  rw [bind_ok_iff] at hok
  obtain ⟨secondv, s14, hsecondv, hdispatch⟩ := hok
  have hs14 : s14 = state := by
    unfold loadU64 at hsecondv
    exact ((rawLoadU64_ok_iff _ _ _ _).mp hsecondv).2
  subst s14
  -- Dispatch: initialize cannot succeed on an initialized quota.
  refine ⟨signer, ?_⟩
  split at hdispatch
  · exfalso
    unfold initializeQuota at hdispatch
    rw [bind_ok_iff] at hdispatch
    obtain ⟨_, t1, hsignq, hdispatch⟩ := hdispatch
    have ht1 : t1 = state :=
      ((requireSigner_ok_iff _ _ _ _).mp hsignq).2
    subst t1
    rw [bind_ok_iff] at hdispatch
    obtain ⟨version, t2, hversion, hdispatch⟩ := hdispatch
    have hversionEq : version = 1 ∧ t2 = state := by
      unfold AccountView.readDataU64 at hversion
      have hv := (rawLoadU64_ok_iff _ _ _ _).mp hversion
      refine ⟨?_, hv.2⟩
      rw [hv.1]
      have hdata : AccountView.dataPtr (Input.firstAccount input) =
          Input.firstAccount input + (ABI.accDataOffset + 0) := by
        unfold AccountView.dataPtr
        simp
      rw [← hdata]
      exact initialized
    obtain ⟨hver, ht2d⟩ := hversionEq
    subst version
    subst t2
    rw [bind_ok_iff] at hdispatch
    obtain ⟨_, t3, hreqv, -⟩ := hdispatch
    have hcond := ((require_ok_iff _ _ _ _ _).mp hreqv).1
    simp at hcond
  split at hdispatch
  · unfold reserveQuota at hdispatch
    rw [bind_ok_iff] at hdispatch
    obtain ⟨version, t1, hversion, hdispatch⟩ := hdispatch
    have ht1 : t1 = state := by
      unfold AccountView.readDataU64 at hversion
      exact ((rawLoadU64_ok_iff _ _ _ _).mp hversion).2
    subst t1
    rw [bind_ok_iff] at hdispatch
    obtain ⟨_, t2, hreqv, hdispatch⟩ := hdispatch
    have ht2 : t2 = state := ((require_ok_iff _ _ _ _ _).mp hreqv).2
    subst t2
    rw [bind_ok_iff] at hdispatch
    obtain ⟨_, t3, hkey, -⟩ := hdispatch
    exact ((requireKeyEq_ok_iff _ _ _ _ _).mp hkey).1
  · cases hdispatch
