import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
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
    · refine bind_ne (requireSigner_ne quota) ?_ s c s' h
      intro _
      refine bind_ne (load64_ne _) ?_
      intro version
      refine bind_ne (require_ne (by decide)) ?_
      intro _
      refine bind_ne (require_ne (by decide)) ?_
      intro _
      refine bind_ne (pubkeyCopy_ne _ _) ?_
      intro _
      refine bind_ne (store64_ne _ _) ?_
      intro _
      refine bind_ne (store64_ne _ _) ?_
      intro _
      refine bind_ne (store64_ne _ _) ?_
      intro _
      refine bind_ne (store64_ne _ _) ?_
      intro _
      exact store64_ne _ _
    split at h
    · refine bind_ne (load64_ne _) ?_ s c s' h
      intro version
      refine bind_ne (require_ne (by decide)) ?_
      intro _
      refine bind_ne (requireKeyEq_ne _ _ (by decide)) ?_
      intro _
      refine bind_ne (load64_ne _) ?_
      intro budget
      refine bind_ne (load64_ne _) ?_
      intro perRequest
      refine bind_ne (load64_ne _) ?_
      intro reserved
      refine bind_ne (load64_ne _) ?_
      intro expected
      refine bind_ne (reserve_ne _ _ _ _ _ _) ?_
      intro values
      refine bind_ne (store64_ne _ _) ?_
      intro _
      exact store64_ne _ _
    · cases h; decide
  have bindFrame {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
      (hm : ∀ s a s', m s = .ok a s' → s'.readU8 addr = s.readU8 addr)
      (hf : ∀ a s b s', f a s = .ok b s' → s'.readU8 addr = s.readU8 addr) :
      ∀ s b s', (m >>= f) s = .ok b s' → s'.readU8 addr = s.readU8 addr := by
    intro s b s' hb
    cases hm' : m s with
    | err c s1 => simp [Bind.bind, SolanaM.bind, hm'] at hb
    | ok a s1 =>
      have hb2 : f a s1 = .ok b s' := by simpa [Bind.bind, SolanaM.bind, hm'] using hb
      exact (hf a s1 b s' hb2).trans (hm s a s1 hm')
  have requireFrame (cond : Bool) (code : UInt64) :
      ∀ s u s', SolanaM.require cond code s = .ok u s' → s'.readU8 addr = s.readU8 addr := by
    intro s u s' h
    have hs : s' = s := ((require_ok_iff cond code u s s').mp h).2
    rw [hs]
  have load64Frame (p : Ptr) :
      ∀ s v s', rawLoadU64 p s = .ok v s' → s'.readU8 addr = s.readU8 addr := by
    intro s v s' h
    have hs : s' = s := ((rawLoadU64_ok_iff p v s s').mp h).2
    rw [hs]
  have requireSignerFrame (acc : AccountView) :
      ∀ s u s', (AccountView.requireSigner acc) s = .ok u s' → s'.readU8 addr = s.readU8 addr := by
    intro s u s' h
    have hs : s' = s := ((requireSigner_ok_iff acc _ s s').mp h).2
    rw [hs]
  have requireKeyEqFrame (p1 p2 : Ptr) (err : UInt64) :
      ∀ s u s', requireKeyEq p1 p2 err s = .ok u s' → s'.readU8 addr = s.readU8 addr := by
    intro s u s' h
    have hs : s' = s := ((requireKeyEq_ok_iff p1 p2 err s s').mp h).2
    rw [hs]
  have reserveFrame (budget perRequest reserved expected sequence amount : UInt64) :
      ∀ s v s', reserve budget perRequest reserved expected sequence amount s = .ok v s' →
        s'.readU8 addr = s.readU8 addr := by
    intro s v s' h
    unfold reserve at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · cases h; rfl
  have toNatAdd {a k : UInt64} (h : a.toNat + k.toNat < 2 ^ 64) :
      (a + k).toNat = a.toNat + k.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]
  have spanNe {a len : UInt64}
      (ha : (AccountView.dataPtr (Input.firstAccount input)).toNat ≤ a.toNat)
      (hb : a.toNat + len.toNat ≤ (AccountView.dataPtr (Input.firstAccount input)).toNat + 72)
      (hlen : 0 < len.toNat) : addr ≠ a := by
    intro heq
    subst heq
    rcases outside with h | h <;> omega
  have w8 {s : SvmState} {a : UInt64} {v : UInt8} (h : addr ≠ a) :
      (s.writeU8 a v).readU8 addr = s.readU8 addr := by
    unfold SvmState.writeU8 SvmState.readU8
    simp [h]
  have w16 {s : SvmState} {a : UInt64} {v : UInt16}
      (ha : (AccountView.dataPtr (Input.firstAccount input)).toNat ≤ a.toNat)
      (hb : a.toNat + 2 ≤ (AccountView.dataPtr (Input.firstAccount input)).toNat + 72) :
      (s.writeU16 a v).readU8 addr = s.readU8 addr := by
    unfold SvmState.writeU16
    refine (w8 ?_).trans (w8 ?_)
    · have hn1 : (1 : UInt64).toNat = 1 := rfl
      have h1 : (a + 1).toNat = a.toNat + 1 := toNatAdd (by omega)
      exact spanNe (len := 1) (by omega) (by omega) (by decide)
    · exact spanNe (len := 2) ha hb (by decide)
  have w32 {s : SvmState} {a : UInt64} {v : UInt32}
      (ha : (AccountView.dataPtr (Input.firstAccount input)).toNat ≤ a.toNat)
      (hb : a.toNat + 4 ≤ (AccountView.dataPtr (Input.firstAccount input)).toNat + 72) :
      (s.writeU32 a v).readU8 addr = s.readU8 addr := by
    unfold SvmState.writeU32
    refine (w16 ?_ ?_).trans (w16 ha (by omega))
    · have hn2 : (2 : UInt64).toNat = 2 := rfl
      have h2 : (a + 2).toNat = a.toNat + 2 := toNatAdd (by omega)
      omega
    · have hn2 : (2 : UInt64).toNat = 2 := rfl
      have h2 : (a + 2).toNat = a.toNat + 2 := toNatAdd (by omega)
      omega
  have w64 {s : SvmState} {a : UInt64} {v : UInt64}
      (ha : (AccountView.dataPtr (Input.firstAccount input)).toNat ≤ a.toNat)
      (hb : a.toNat + 8 ≤ (AccountView.dataPtr (Input.firstAccount input)).toNat + 72) :
      (s.writeU64 a v).readU8 addr = s.readU8 addr := by
    unfold SvmState.writeU64
    refine (w32 ?_ ?_).trans (w32 ha (by omega))
    · have hn4 : (4 : UInt64).toNat = 4 := rfl
      have h4 : (a + 4).toNat = a.toNat + 4 := toNatAdd (by omega)
      omega
    · have hn4 : (4 : UInt64).toNat = 4 := rfl
      have h4 : (a + 4).toNat = a.toNat + 4 := toNatAdd (by omega)
      omega
  have storeFrame {a off : UInt64}
      (ha : a = AccountView.dataPtr (Input.firstAccount input) + off)
      (hoff : off.toNat + 8 ≤ 72) (v : UInt64) :
      ∀ s u s', rawStoreU64 a v s = .ok u s' → s'.readU8 addr = s.readU8 addr := by
    intro s u s' h
    unfold rawStoreU64 at h
    cases h
    rw [ha]
    have hnat : (AccountView.dataPtr (Input.firstAccount input) + off).toNat =
        (AccountView.dataPtr (Input.firstAccount input)).toNat + off.toNat :=
      toNatAdd (by omega)
    exact w64 (by omega) (by omega)
  have writeFrame (off : UInt64) (hoff : off.toNat + 8 ≤ 72) (v : UInt64) :
      ∀ s u s', AccountView.writeDataU64 (Input.firstAccount input) off v s = .ok u s' →
        s'.readU8 addr = s.readU8 addr := by
    refine storeFrame ?_ hoff v
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  have pubkeyFrame (src : Ptr) :
      ∀ s u s', pubkeyCopy (AccountView.dataPtr (Input.firstAccount input) + 8) src s = .ok u s' →
        s'.readU8 addr = s.readU8 addr := by
    unfold pubkeyCopy
    apply bindFrame (load64Frame src)
    intro w0
    apply bindFrame (storeFrame rfl (by decide) w0)
    intro _
    apply bindFrame (load64Frame _)
    intro w1
    apply bindFrame (storeFrame (off := 16) (by rw [UInt64.add_assoc, show (8 : UInt64) + 8 = 16 from by decide]) (by decide) w1)
    intro _
    apply bindFrame (load64Frame _)
    intro w2
    apply bindFrame (storeFrame (off := 24) (by rw [UInt64.add_assoc, show (8 : UInt64) + 16 = 24 from by decide]) (by decide) w2)
    intro _
    apply bindFrame (load64Frame _)
    intro w3
    exact storeFrame (off := 32) (by rw [UInt64.add_assoc, show (8 : UInt64) + 24 = 32 from by decide]) (by decide) w3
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
  unfold entrypoint at hok
  rw [bind_ok_iff] at hok
  obtain ⟨count, s1, hcount, hok⟩ := hok
  have hs1 : s1 = state := ((rawLoadU64_ok_iff input count state s1).mp hcount).2
  subst s1
  rw [bind_ok_iff] at hok
  obtain ⟨_, s2, hreq, hok⟩ := hok
  have hs2 : s2 = state := ((require_ok_iff _ _ _ _ _).mp hreq).2
  subst s2
  rw [bind_ok_iff] at hok
  obtain ⟨parsed, s3, hparse, hok⟩ := hok
  obtain ⟨quota, auth, ix, programId⟩ := parsed
  have hquota : quota = Input.firstAccount input ∧ s3 = state := by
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
    rw [AccountView.nextCursor_exact] at hacc1
    cases hacc1
    rw [bind_ok_iff] at hparse
    obtain ⟨after1, t4, hafter1, hparse⟩ := hparse
    rw [AccountView.nextCursor_exact] at hafter1
    cases hafter1
    rw [bind_ok_iff] at hparse
    obtain ⟨after, t5, hafter, hparse⟩ := hparse
    have ht5 : t5 = state := Input.skipAccounts_preserves_state _ _ _ _ _ hafter
    subst t5
    rw [bind_ok_iff] at hparse
    obtain ⟨ixLen, t6, hixLen, hparse⟩ := hparse
    have ht6 : t6 = state := ((rawLoadU64_ok_iff _ _ _ _).mp hixLen).2
    subst t6
    have hfin := (pure_ok_iff _ _ _ _).mp hparse
    obtain ⟨hparsed, hs3⟩ := hfin
    cases hparsed
    exact ⟨rfl, hs3⟩
  obtain ⟨hq1, hq3⟩ := hquota
  subst quota
  subst s3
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
  have hs8 : s8 = state := ((requireSigner_ok_iff _ _ _ _).mp hsign).2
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
  split at hdispatch
  · refine bindFrame (requireSignerFrame _) ?_ state () result hdispatch
    intro _
    refine bindFrame (load64Frame _) ?_
    intro version
    refine bindFrame (requireFrame _ _) ?_
    intro _
    refine bindFrame (requireFrame _ _) ?_
    intro _
    refine bindFrame (pubkeyFrame _) ?_
    intro _
    refine bindFrame (writeFrame 40 (by decide) _) ?_
    intro _
    refine bindFrame (writeFrame 48 (by decide) _) ?_
    intro _
    refine bindFrame (writeFrame 56 (by decide) _) ?_
    intro _
    refine bindFrame (writeFrame 64 (by decide) _) ?_
    intro _
    exact writeFrame 0 (by decide) _
  split at hdispatch
  · refine bindFrame (load64Frame _) ?_ state () result hdispatch
    intro version
    refine bindFrame (requireFrame _ _) ?_
    intro _
    refine bindFrame (requireKeyEqFrame _ _ _) ?_
    intro _
    refine bindFrame (load64Frame _) ?_
    intro budget
    refine bindFrame (load64Frame _) ?_
    intro perRequest
    refine bindFrame (load64Frame _) ?_
    intro reserved
    refine bindFrame (load64Frame _) ?_
    intro expected
    refine bindFrame (reserveFrame _ _ _ _ _ _) ?_
    intro values
    refine bindFrame (writeFrame 56 (by decide) _) ?_
    intro _
    exact writeFrame 64 (by decide) _
  · cases hdispatch
