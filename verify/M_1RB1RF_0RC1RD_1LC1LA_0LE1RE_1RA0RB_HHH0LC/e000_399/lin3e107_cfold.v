From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_abs lin3e17_val lin3e17_law lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_norm lin3e88_dec lin3e88_pure lin3e51_wake lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e90_mark lin3e90_v1 lin3e90_endw lin3e90_endv lin3e90_endd lin3e90_res lin3e93_hd0 lin3e93_nil lin3e93_frz lin3e93_sweep lin3e107_frzt lin3e107_frzv lin3e107_sweep lin3e107_cons.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cl (k : kd) (Hd : list nat) (W : list ps) : nat := rl (rin (isV k) Hd W) + tlen (tin (isV k) (kT k) W).
Definition clS (s : sst) (W : list ps) : nat := let '(k, Hd, _, _) := s in cl k Hd W.
Lemma conserve_K k Hd W n (A : list sym) k' Hd' W' n' (B : list sym) :
  (forall l r, cfgK k Hd W l n (A *> r) -[tm]->* cfgK k' Hd' W' l n' (B *> r)) ->
  n' + cl k' Hd' W' + length B = n + cl k Hd W + length A.
Proof.
  intro H.
  assert (H' : forall l r, cfgR l n (rin (isV k) Hd W) ((tc (tin (isV k) (kT k) W) ++ A) *> r) -[tm]->*
                           cfgR l n' (rin (isV k') Hd' W') ((tc (tin (isV k') (kT k') W') ++ B) *> r)).
  { intros l r. rewrite !Str_app_assoc. apply H. }
  apply conserve_R in H'. rewrite !length_app in H'. unfold cl, tlen. change Sym with sym in *. lia.
Qed.
Lemma pure_mk_cl k Hd X g x : inOK (isV k) (kT k) X -> pureC (isV k) (kT k) g = Some x -> cl k Hd (X ++ [x]) = cl k Hd X + g + 6.
Proof.
  intros HI HP.
  assert (CQ : forall l r, cfgK k Hd X l 0 (([S0]^^g ++ mk6) *> r) -[tm]->* cfgK k Hd (X ++ [x]) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym (pure_mk k Hd X g x l 0 r HI HP))). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length mk6] in CQ. change Sym with sym in *. lia.
Qed.
Lemma pure_end_cl Hd X g o S vo : pureO o g = Some (S, vo) ->
  cl (if vo then KV else K1) Hd (X ++ S) = cl KE Hd X + g + length (ocells o).
Proof.
  intro HP.
  assert (CQ : forall l r, cfgK KE Hd X l 0 (([S0]^^g ++ ocells o) *> r) -[tm]->* cfgK (if vo then KV else K1) Hd (X ++ S) l 0 ([] *> r)).
  { intros l r. rewrite Str_app_assoc. unfold cfgK. cbn [isV kT rin tin].
    pose proof (pure_end Hd X g o S vo l 0 r HP) as PP. destruct vo; exact (eq_rect _ (fun c => c -[tm]->* _) (evstep_refl _ _) _ (eq_sym PP)). }
  apply conserve_K in CQ. rewrite length_app, len_p1 in CQ. cbn [length] in CQ. change Sym with sym in *. lia.
Qed.
Fixpoint trainL (Hs : list nat) : list sym := match Hs with [] => [] | H :: t => mk6 ++ [S0]^^H ++ trainL t end.
Lemma trainR_L Hs r : trainR Hs r = trainL Hs *> r.
Proof. induction Hs as [|H t IH]; [reflexivity|]. cbn [trainR trainL]. rewrite IH, !Str_app_assoc. reflexivity. Qed.
Fixpoint tlenN (hs : list N) : nat := match hs with [] => 0 | h :: t => (6 + N.to_nat h) + tlenN t end.
Lemma trainL_len hs : length (trainL (map N.to_nat hs)) = tlenN hs.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [map trainL tlenN]. rewrite !length_app, len_p1, IH. reflexivity. Qed.
Definition fzBL (p x : nat) : list sym := [S1]^^7 ++ flat (T1 :: fzr p) ++ [S0]^^x.
Lemma fzB_L p x r : fzB p ([S0]^^x *> r) = fzBL p x *> r.
Proof. unfold fzB, fzBL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbL (p g : nat) : list sym := trainL (dts p) ++ Db ++ [S0]^^g.
Lemma fbehind_L p g r : fbehind p g r = fbL p g *> r.
Proof. unfold fbehind, fbL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbL_len p g : length (fbL p g) = tlenN (dtsN p) + (14 + g).
Proof. unfold fbL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma landingC k Hd q Iv W G : Rep (k, Hd, q, Iv) W G -> (0 <= lval Hd q Iv)%Z ->
  exists X, X <> [] /\ length X = q /\ (Eh Hd X = Iv + Z.of_nat (bres Iv))%Z /\ (Ew X = lval Hd q Iv)%Z /\ forall l n r, exists n',
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
    n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G.
Proof.
  intros (Hne & L & HH & HE) HL. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. destruct (bres_spec Iv) as (d & Ed & Hb). destruct (Eh4 Hd W) as [a Ea].
  set (m := Z.to_nat (a + d)). assert (Em : (Z.of_nat m = a + d)%Z) by (unfold m; lia).
  assert (EG : N.to_nat G = 4 * m + bres Iv) by lia.
  assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite L; lia).
  destruct (jump_any (isV k) (kT k) Hd m W HH (inOK_k k W Hne) Hne ltac:(lia)) as (j & Ej & Lj & _ & R).
  exists (itw j W). split; [exact (ne_len' W _ Hne Lj)|]. split; [lia|]. split; [unfold Eh; rewrite Lj, L; lia|]. split; [lia|].
  assert (RR : forall l n r, cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd (itw j W) l (3 * j + n) ([S0]^^(bres Iv) *> r)).
  { intros l n r. unfold cfgK. rewrite EG, zsplit. apply R. }
  intros l n r. exists (3 * j + n). split; [apply RR|].
  pose proof (conserve_K k Hd W n ([S0]^^(N.to_nat G)) k Hd (itw j W) (3 * j + n) ([S0]^^(bres Iv)) (fun l0 r0 => RR l0 n r0)) as CQ.
  rewrite !len_p1 in CQ. exact CQ.
Qed.
Lemma norm_stepC k Hd (q : nat) (Iv : Z) W G k' Hd' q' F cb (h : N) (mid : side -> side) (M : list sym) (X : list ps) :
  (forall r, mid r = M *> r) ->
  (forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mid r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> mid r) /\
                            n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G) ->
  (Z.of_nat cb <= Z.of_N h)%Z ->
  (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
     forall l n r, cfgK k Hd X l n ([S0]^^(bres Iv) *> mid ([S0]^^c *> r)) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) r) ->
  (forall c r, mid ([S0]^^(N.to_nat h) *> r) = mid ([S0]^^c *> [S0]^^(N.to_nat h - c) *> r) \/ N.to_nat h < c) ->
  forall l n r, exists W' G' n', Rep (k', Hd', q', F - Z.of_N h)%Z W' G' /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mid ([S0]^^(N.to_nat h) *> r)) -[tm]->* cfgK k' Hd' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + cl k' Hd' W' + N.to_nat G' = n + cl k Hd W + N.to_nat G + (length M + N.to_nat h).
Proof.
  intros HM R Hcb (Zw & kk & c & HZne & LZ & HH' & EF & Hc & RL) HMd l n r.
  exists Zw, (h - N.of_nat c)%N. destruct (HMd c r) as [EM|EM]; [|lia]. rewrite EM.
  destruct (R l n ([S0]^^c *> [S0]^^(N.to_nat h - c) *> r)) as (n' & R' & EQ). exists (3 * kk + n'). split; [|split].
  - unfold Rep; cbv beta iota zeta. split; [exact HZne|]. split; [exact LZ|]. split; [exact HH'|]. lia.
  - eapply evstep_trans; [exact R'|]. replace (N.to_nat (h - N.of_nat c)) with (N.to_nat h - c) by lia. apply RL.
  - assert (RC : forall l0 r0, cfgK k Hd X l0 n' (([S0]^^(bres Iv) ++ M ++ [S0]^^c) *> r0) -[tm]->* cfgK k' Hd' Zw l0 (3 * kk + n') ([] *> r0)).
    { intros l0 r0. rewrite !Str_app_assoc, <- HM. apply RL. }
    apply conserve_K in RC. rewrite !length_app, !len_p1 in RC. cbn [length] in RC. change Sym with sym in *. lia.
Qed.
Lemma fin_stepC k Hd (Iv : Z) W G k' Hd' q' (F : Z) (room cb : nat) (X : list ps) (obj beh : side -> side) (Mo Mb : list sym) :
  (forall r, obj r = Mo *> r) -> (forall r, beh r = Mb *> r) ->
  (forall l n r, exists n', cfgK k Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK k Hd X l n' ([S0]^^(bres Iv) *> r) /\
                            n' + cl k Hd X + bres Iv = n + cl k Hd W + N.to_nat G) ->
  cb <= room ->
  (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
     forall l n r, cfgK k Hd X l n ([S0]^^(bres Iv) *> obj r) -[tm]->* cfgK k' Hd' Z l (3 * kk + n) ([S0]^^(room - c) *> beh r)) ->
  forall l n r, exists W' G' n', Rep (k', Hd', q', F - Z.of_nat room)%Z W' G' /\
    cfgK k Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgK k' Hd' W' l n' ([S0]^^(N.to_nat G') *> beh r) /\
    n' + cl k' Hd' W' + N.to_nat G' + length Mb = n + cl k Hd W + N.to_nat G + length Mo.
Proof.
  intros HMo HMb R Hcb (Z & kk & c & HZne & LZ & HH' & EF & Hc & RL) l n r.
  destruct (R l n (obj r)) as (n' & R' & EQ).
  exists Z, (N.of_nat (room - c)), (3 * kk + n'). split; [|split].
  - unfold Rep; cbv beta iota zeta. split; [exact HZne|]. split; [exact LZ|]. split; [exact HH'|]. lia.
  - rewrite Nat2N.id. eapply evstep_trans; [exact R'|]. apply RL.
  - assert (RC : forall l0 r0, cfgK k Hd X l0 n' (([S0]^^(bres Iv) ++ Mo) *> r0) -[tm]->* cfgK k' Hd' Z l0 (3 * kk + n') (([S0]^^(room - c) ++ Mb) *> r0)).
    { intros l0 r0. rewrite !Str_app_assoc, <- HMo, <- HMb. apply RL. }
    apply conserve_K in RC. rewrite !length_app, !len_p1 in RC. rewrite Nat2N.id. change Sym with sym in *. lia.
Qed.
Theorem vmkC_ok s h s' W G : vmk s h = Some s' -> Rep s W G ->
  forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + (6 + N.to_nat h).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vmk in HV. cbn [cfgS clS].
  assert (PURE : forall x, pureC (isV k) (kT k) (bres Iv) = Some x -> edg x = (1 - Z.of_nat (bres Iv))%Z -> (0 <= lval Hd q Iv)%Z ->
            s' = (k, Hd, S q, 4 * Iv + 4 - Z.of_N h)%Z ->
            forall l n r, exists W' G' n', Rep s' W' G' /\
              cfgK k Hd W l n ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
              n' + clS s' W' + N.to_nat G' = n + cl k Hd W + N.to_nat G + (6 + N.to_nat h)).
  { intros x HP Hx HL -> l n r. destruct (landingC k Hd q Iv W G HR HL) as (X & HXne & LX & EX & _ & R).
    destruct (R l n (mk6 *> [S0]^^(N.to_nat h) *> r)) as (n' & R' & EQ). exists (X ++ [x]), h, n'. split; [|split].
    - unfold Rep; cbv beta iota zeta. split; [apply snoc_ne|]. split; [rewrite length_app; cbn [length]; lia|]. split; [exact HH|]. rewrite Eh_snoc. lia.
    - cbn [cfgS]. rewrite <- (pure_mk k Hd X (bres Iv) x l n' _ (inOK_k k X HXne) HP). exact R'.
    - cbn [clS]. rewrite (pure_mk_cl k Hd X (bres Iv) x (inOK_k k X HXne) HP). lia. }
  destruct k; cbn [isV kT] in *.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pD); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pDp); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct ((4 * Z.of_nat q + 8 <=? lval Hd q Iv) && (16 * Z.of_nat q + 24 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KE Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_tE_g3_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KE Hd q Iv W G KE Hd (S q) (4 * Iv + 4)%Z (16 * q + 24) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct ((8 * Z.of_nat q + 1 <=? lval Hd q Iv) && (lval Hd q Iv + 8 <=? p4 (S q)) && (32 * Z.of_nat q + 28 <=? Z.of_N h))%Z eqn:C; [|discriminate].
      bools. apply Some_inj in HV; subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      destruct (marker_t1_g1_law Hd X HH ltac:(rewrite LX, <- p4S; lia) ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC K1 Hd q Iv W G K1 Hd (S q) (4 * Iv + 28)%Z (32 * q + 28) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
    +
      destruct ((0 <=? lval Hd q Iv) && (4 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (Eh4 Hd W) as [a Ea]. unfold lval in *; rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *. rewrite ?EB in *.
      assert (EG : G = (4 * Z.to_N (a + d) + 2)%N) by lia.
      assert (EW : (Ew W = Eh Hd W + hv Hd * 4 ^ Z.of_nat (S q))%Z) by (unfold Eh; rewrite LW; lia).
      assert (HA : AnyOK (Ew W) G [h]).
      { cbn [AnyOK]. split; [rewrite EG; clear; rewrite N.add_comm, N.mul_comm, N.Div0.mod_add; reflexivity|]. split; [lia|]. split; [lia|exact I]. }
      intros l n r. destruct (abs_any Hd (hok_le Hd HH) [h] W G l n r Hne HA) as (Zf & n' & LF & EF & QF & RF).
      cbn [absT lin3e17_law.absG length map trainR] in LF, EF, RF. cbn [absQ] in QF.
      exists Zf, (h - 4)%N, n'. split; [|split; [exact RF|]].
      { unfold Rep; cbv beta iota zeta. split; [exact (len_ne Zf W 1 ltac:(lia) Hne)|]. split; [lia|]. split; [exact HH|].
        unfold Eh. rewrite LF, LW, Nat.add_1_r, (p4S (S q)). lia. }
      cbn [clS]. unfold cl. cbn [isV kT rin tin]. rewrite !rl_regP by exact HH. unfold tlen. cbn [tc length]. lia.
    + destruct ((12 * Z.of_nat q + 6 <=? lval Hd q Iv) && (48 * Z.of_nat q + 40 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_t1_g3_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC K1 Hd q Iv W G K1 Hd (S q) (4 * Iv + 28)%Z (48 * q + 40) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 1 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
  -
    destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [| | | |lia].
    + destruct (0 <=? lval Hd q Iv)%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'. apply (PURE pC); [reflexivity|reflexivity|exact C|reflexivity].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      *
        destruct ((2 <=? Z.of_nat q) && (12 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mqZ (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? p4 (S q) + 4)
                  && (4 * (mqZ (Z.of_nat q) + 1) + 32 * Z.of_nat q <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools.
        destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        destruct (marker_V_g1_law_nilc X ltac:(lia) ltac:(lia) ltac:(rewrite LX, <- p4S; lia)) as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *.
        destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
        assert (ES : s' = (K1, [h'], (q - 1)%nat, (- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_N h)%Z).
        { destruct (0 <=? (- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mq q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
          - bools. apply Some_inj in HV; subst s'. rewrite D0 by lia. reflexivity.
          - destruct ((- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV; subst s'.
            rewrite D1 by lia. reflexivity. }
        rewrite ES.
        apply (norm_stepC KV [] q Iv W G K1 [h'] (q - 1) ((- Iv + 3 + 2 * 4 ^ Z.of_nat q) / 2)%Z (4 * (mq q + 1) + 32 * q) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
           split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- mkmid h.
      * destruct ((Z.of_nat hd <=? 1) && (12 <=? lval [hd] q Iv) && (lval [hd] q Iv + 8 * (mqZ (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? p4 (S q) * (Z.of_nat hd + 1) + 4)
                  && (4 * (mqZ (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
        destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *. rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        destruct (marker_V_g1_law_hd hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX, <- p4S; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX, <- p4S in *.
        apply (norm_stepC KV [hd] q Iv W G K1 [] q ((- Iv + 3 + 4 ^ Z.of_nat (S q)) / 2)%Z (4 * (mq q + 1) + 12 * q) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- mkmid h.
    + destruct ((16 * Z.of_nat q + 44 <=? lval Hd q Iv) && (16 * Z.of_nat q + 28 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_V_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KV Hd q Iv W G KE Hd q (Iv - 14)%Z (16 * q + 28) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
    + destruct ((16 * Z.of_nat q + 52 <=? lval Hd q Iv) && (16 * Z.of_nat q + 32 <=? Z.of_N h))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV; subst s'.
      destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
      destruct (marker_V_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      apply (norm_stepC KV Hd q Iv W G KE Hd q (Iv - 17)%Z (16 * q + 32) h (fun r => mk6 *> r) mk6 X (fun _ => eq_refl)); rewrite ?EB.
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [exact (len_ne Z X 0 ltac:(lia) HXne)|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * mkmid h.
Qed.
Definition StepOKC (s : sst) (obj : side -> side) (len : nat) (s' : sst) : Prop :=
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s' W' G' /\
    cfgS s W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s' W' l n' ([S0]^^(N.to_nat G') *> r) /\
    n' + clS s' W' + N.to_nat G' = n + clS s W + N.to_nat G + len.
Lemma StepOKC_trans s o1 a1 s1 o2 a2 s2 : StepOKC s o1 a1 s1 -> StepOKC s1 o2 a2 s2 -> StepOKC s (fun r => o1 (o2 r)) (a1 + a2) s2.
Proof.
  intros A B W G HR l n r. destruct (A W G HR l n (o2 r)) as (W1 & G1 & n1 & HR1 & R1 & E1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & E2). exists W2, G2, n2. split; [exact HR2|]. split; [|lia].
  eapply evstep_trans; [exact R1|exact R2].
Qed.
Lemma StepOKC_mk s h s' : vmk s h = Some s' -> StepOKC s (fun r => mk6 *> [S0]^^(N.to_nat h) *> r) (6 + N.to_nat h) s'.
Proof. intros HV W G HR. exact (vmkC_ok s h s' W G HV HR). Qed.
Lemma vtrainC_ok hs : forall s s', vtrain s hs = Some s' -> StepOKC s (trainR (map N.to_nat hs)) (tlenN hs) s'.
Proof.
  induction hs as [|h t IH]; intros s s' H; cbn [vtrain] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [tlenN]; lia].
  - destruct (vmk s h) as [s1|] eqn:E; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Ltac endmid g := let c := fresh in let r := fresh in intros c r;
  destruct (Nat.le_gt_cases c (N.to_nat g)) as [?|?]; [left|right; lia];
  replace (N.to_nat g) with (c + (N.to_nat g - c)) at 1 by lia; rewrite zsplit; reflexivity.
Theorem vendC_ok s o g s' : vend s o g = Some s' -> StepOKC s (fun r => endc o *> [S0]^^(N.to_nat g) *> r) (length (endc o) + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vend in HV. cbn [cfgS clS].
  destruct k; cbn [isV kT] in *.
  -
    destruct ((bres Iv <? 3)%nat && (0 <=? lval Hd q Iv)%Z)%bool eqn:C; [|discriminate]. apply andb_true_iff in C as [C1 C2].
    apply Nat.ltb_lt in C1. apply Z.leb_le in C2. apply Some_inj in HV. subst s'.
    destruct (landingC KE Hd q Iv W G HR C2) as (X & HXne & LX & EX & _ & R). intros l n r.
    destruct (R l n (endc o *> [S0]^^(N.to_nat g) *> r)) as (n' & R' & EQ).
    destruct o; cbn [endc] in *.
    + assert (PE : exists S, pureO ODd (bres Iv) = Some (S, true) /\ length S = 3 /\ (Eh Hd (X ++ S) = 64 * Iv + 80)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app3, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODd S true l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODd S true PO) as PC. cbn iota in PC. change (length (ocells ODd)) with 15 in PC.
        cbn [clS]. change (length Dd) with 15. lia.
    + assert (PE : exists S, pureO ODb (bres Iv) = Some (S, false) /\ length S = 2 /\ (Eh Hd (X ++ S) = 16 * Iv + 16)%Z).
      { destruct (bres Iv) as [|[|[|b]]]; [| | |lia]; eexists; (split; [reflexivity|]); (split; [reflexivity|]); rewrite Eh_app2, EX; cbn [edg]; lia. }
      destruct PE as (S & PO & LS & ES). exists (X ++ S), g, n'. split; [|split].
      * unfold Rep; cbv beta iota zeta. split; [exact (app_ne X S HXne)|]. split; [rewrite length_app; lia|]. split; [exact HH|]. lia.
      * exact (eq_rect _ (fun c => _ -[tm]->* c) R' _ (pure_end Hd X (bres Iv) ODb S false l n' ([S0]^^(N.to_nat g) *> r) PO)).
      * pose proof (pure_end_cl Hd X (bres Iv) ODb S false PO) as PC. cbn iota in PC. change (length (ocells ODb)) with 14 in PC.
        cbn [clS]. change (length Db) with 14. lia.
  -
    destruct (Nat.even (bres Iv)) eqn:EV; [|discriminate].
    assert (EB : bres Iv = 0 \/ bres Iv = 2).
    { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate|right; reflexivity|discriminate|lia]. }
    destruct o; cbn [endc].
    + destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
      * destruct ((4 * Z.of_nat (bres Iv) <=? lval [] q Iv) && (32 * lval [] q Iv + 4 * (mdZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 124 <=? 128 * p4 q)
                  && (4 * (mdZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 76 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools.
        destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        assert (LAW : exists h' Z kk c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + q /\
                  (Eh [h'] Z + Z.of_nat c = -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q)%Z /\ c <= 4 * (md q + 1) + 32 * q + 76 /\
                  forall l n r, cfgK K1 [] X l n ([S0]^^(bres Iv) *> Dd *> [S0]^^c *> r) -[tm]->* cfgK KE [h'] Z l (3 * kk + n) r).
        { destruct EB as [EB|EB]; rewrite EB in *.
          - destruct (endword_t1_Dd_g0_law_nilc X ltac:(lia) ltac:(rewrite LX; lia)) as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
            rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia.
          - destruct (endword_t1_Dd_g2_law_nilc X ltac:(lia) ltac:(rewrite LX; lia)) as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
            rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia. }
        destruct LAW as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
        destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
        assert (ES : s' = (KE, [h'], (2 + q)%nat, -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
        { destruct (0 <=? -32 * Iv - 48 + 64 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (md q) + 1) + 32 * Z.of_nat q + 76))%Z eqn:C2.
          - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
          - destruct (-32 * Iv - 48 + 64 * 4 ^ Z.of_nat q <? -5 * (Z.of_nat q + 2))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s'.
            rewrite D1 by lia. reflexivity. }
        rewrite ES.
        apply (norm_stepC K1 [] q Iv W G KE [h'] (2 + q) (-32 * Iv - 48 + 64 * 4 ^ Z.of_nat q)%Z (4 * (md q + 1) + 32 * q + 76) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)).
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
           split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat hd <=? 1) && (4 * Z.of_nat (bres Iv) <=? lval [hd] q Iv)
                  && (32 * lval [hd] q Iv + 4 * (mdZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 88 <=? 128 * p4 q * (Z.of_nat hd + 1))
                  && (4 * (mdZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
        apply (norm_stepC K1 [hd] q Iv W G KE [] (3 + q) (-32 * Iv - 48 + 128 * 4 ^ Z.of_nat q)%Z (4 * (md q + 1) + 12 * q + 40) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)).
        -- intros l n r. apply R.
        -- lia.
        -- destruct EB as [EB|EB]; rewrite EB in *.
           ++ destruct (endword_t1_Dd_g0_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
              rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
              split; [lia|]. split; [lia|]. intros l n r. apply RL.
           ++ destruct (endword_t1_Dd_g2_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
              rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
              split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
    + destruct ((Z.of_nat q + 4 * Z.of_nat (bres Iv) <=? lval Hd q Iv) && (32 * Z.of_nat q + 72 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV. subst s'.
      destruct (landingC K1 Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R).
      apply (norm_stepC K1 Hd q Iv W G KV Hd (3 + q) (64 * Iv + 152)%Z (32 * q + 72) g (fun r => Db *> r) Db X (fun _ => eq_refl)).
      -- intros l n r. apply R.
      -- lia.
      -- destruct EB as [EB|EB]; rewrite EB in *.
         ++ destruct (endword_t1_Db_g0_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
            exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|].
            split; [lia|]. split; [lia|]. intros l n r. apply RL.
         ++ destruct (endword_t1_Db_g2_law Hd X HH ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
            exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|].
            split; [lia|]. split; [lia|]. intros l n r. apply RL.
      -- endmid g.
  -
    destruct o; cbn [endc].
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate| | | |lia].
      * destruct ((12 <=? lval Hd q Iv) && (4 * (mrZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 48 <=? 4 * lval Hd q Iv)
                  && (4 * (mrZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 16 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        rewrite ?mr_Z in *. destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g1_law Hd X HH HXne ltac:(lia) ltac:(rewrite LX; lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL). rewrite LX in *.
        apply (norm_stepC KV Hd q Iv W G KE Hd (S q) (4 * Iv - 28)%Z (4 * (mr q + 1) + 12 * q + 16) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat q + 28 <=? lval Hd q Iv) && (16 * Z.of_nat q + 52 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G KV Hd (2 + q) (16 * Iv - 208)%Z (16 * q + 52) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((Z.of_nat q + 32 <=? lval Hd q Iv) && (16 * Z.of_nat q + 56 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Dd_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G KV Hd (2 + q) (16 * Iv - 256)%Z (16 * q + 56) g (fun r => Dd *> r) Dd X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
    + destruct (bres Iv) as [|[|[|[|b]]]] eqn:EB; [discriminate|discriminate| | |lia].
      * destruct ((4 * Z.of_nat q + 28 <=? lval Hd q Iv) && (16 * Z.of_nat q + 40 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Db_g2_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G K1 Hd (S q) (4 * Iv - 56)%Z (16 * q + 40) g (fun r => Db *> r) Db X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
      * destruct ((4 * Z.of_nat q + 33 <=? lval Hd q Iv) && (16 * Z.of_nat q + 44 <=? Z.of_N g))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV. subst s'.
        destruct (landingC KV Hd q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite EB in *.
        destruct (endword_V_Db_g3_law Hd X HH HXne ltac:(lia)) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        apply (norm_stepC KV Hd q Iv W G K1 Hd (S q) (4 * Iv - 68)%Z (16 * q + 44) g (fun r => Db *> r) Db X (fun _ => eq_refl)); rewrite ?EB.
        -- intros l n r. apply R.
        -- lia.
        -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [exact HH|]. split; [lia|]. split; [lia|]. intros l n r. apply RL.
        -- endmid g.
Qed.
Theorem vfrzC_ok s p g2 s1 : vfrz s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - bneed p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vfrz in HV. cbn [cfgS clS].
  destruct k; try discriminate. cbn [isV kT] in *.
  destruct (bchk p g2 && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
  destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
  assert (EB : bres Iv = 1 \/ bres Iv = 3).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [discriminate|left; reflexivity|discriminate|right; reflexivity|lia]. }
  assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
  assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
  rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
  set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
  assert (FIN : forall Hd' q' F cb (X : list ps), s1 = (KE, Hd', q', F - Z.of_N (6 * LpN p))%Z -> cb <= 6 * Lp p ->
            (forall l n r, exists n', cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK KE Hd X l n' ([S0]^^(bres Iv) *> r) /\
                                      n' + cl KE Hd X + bres Iv = n + cl KE Hd W + N.to_nat G) ->
            (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
               forall l n r, cfgK KE Hd X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                             cfgK KE Hd' Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)) ->
            forall l n r, exists W' G' n', Rep s1 W' G' /\
              cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
              n' + clS s1 W' + N.to_nat G' + length (fbL p g) = n + cl KE Hd W + N.to_nat G + length (fzBL p (Nb + g))).
  { intros Hd' q' F cb X -> Hcb R LAW. rewrite ER.
    exact (fin_stepC KE Hd Iv W G KE Hd' q' F (6 * Lp p) cb X (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _
             (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r) R Hcb LAW). }
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct ((1 <=? Z.of_nat q) && (4 * (Z.of_nat (bres Iv) - 1) <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 10 <=? 8 * p4 q)
              && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
    destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    assert (LAW : exists h' Z kk c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
              (Eh [h'] Z + Z.of_nat c = -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z /\ c <= 4 * (mf q + 1) + 32 * q + 8 /\
              forall l n r, cfgK KE [] X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                            cfgK KE [h'] Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)).
    { destruct EB as [EB|EB]; rewrite EB in *.
      - destruct (frozen_tE_g1_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia.
      - destruct (frozen_tE_g3_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia. }
    destruct LAW as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], q, -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - Z.of_N (6 * LpN p))%Z).
    { destruct (0 <=? -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. reflexivity.
      - destruct (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
        rewrite D1 by lia. reflexivity. }
    apply (FIN [h'] q (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 32 * q + 8) X ES ltac:(lia)).
    + intros l n r. apply R.
    + exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. exact RL.
  - destruct ((Z.of_nat hd <=? 1) && (4 * (Z.of_nat (bres Iv) - 1) <=? lval [hd] q Iv)
              && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 14 <=? 8 * p4 q * (Z.of_nat hd + 1))
              && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 12 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
    destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    apply (FIN [] (S q) (-2 * Iv - 4 + 8 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 12 * q + 12) X (eq_sym HV) ltac:(lia)).
    + intros l n r. apply R.
    + destruct EB as [EB|EB]; rewrite EB in *.
      * destruct (frozen_tE_g1_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exact RL.
      * destruct (frozen_tE_g3_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exact RL.
Qed.
Theorem vfrzXC_ok s p g2 s1 : vfrzX s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pX s p))) (Db *> [S0]^^(N.to_nat (g2 - bnX s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pX s p) (N.to_nat (g2 - bnX s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vfrzX in HV. cbv zeta in HV. unfold pX, bnX. cbn [kOf].
  destruct k; cbn [isV].
  -  exact (vfrzC_ok _ p g2 s1 HV W G HR).
  -
    cbn [cfgS clS kT isV] in *.
    destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
    apply Nat.eqb_eq in CO. destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 36 <=? 8 * p4 q)
                && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 + 6 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g3_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s1 = (K1, [h'], q, -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { destruct (0 <=? -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [] Iv W G K1 [h'] q (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 32 * q + 8) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g3_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (ES : s1 = (K1, [], S q, -2 * Iv - 34 + 8 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [hd] Iv W G K1 [] (S q) (-2 * Iv - 34 + 8 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 12 * q + 12) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
  -
    cbn [cfgS clS kT isV] in *.
    destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
    apply Nat.eqb_eq in CO. destruct (bchkV_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneedV p) + N.to_nat (g2 - bneedV p)) by lia.
    assert (ER : Z.of_N (6 * LpN (p - 1)) = Z.of_nat (6 * Lp (p - 1))) by (rewrite LpN_eq; lia).
    assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
    rewrite dts_dtsN, Eg.
    change (trainR (dts (p - 1)) (Db *> [S0]^^(N.to_nat (g2 - bneedV p)) *> ?r)) with (fbehind (p - 1) (N.to_nat (g2 - bneedV p)) r).
    set (g := N.to_nat (g2 - bneedV p)) in *. set (Nb := N.to_nat (bneedV p)) in *.
    assert (Hp' : 2 <= p - 1) by lia.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((2 <=? Z.of_nat q) && (12 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mvnZ (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? 4 * p4 q)
                && (4 * (mvnZ (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 3 <=? Z.of_N (6 * LpN (p - 1))))%Z eqn:C; [|discriminate]. bools.
      replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia. rewrite mvn_Z in *.
      destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      rewrite CO in *.
      destruct (frozen_V_g1_law_nil (p - 1) Y Hp' EY Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [h'] Z + Z.of_nat c = (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv - 1 + 2 * 4 ^ Z.of_nat q = 2 * (Eh [h'] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (LZ : length Z = q - 1) by lia.
      assert (ES : s1 = (KE, [h'], (q - 1)%nat, (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
      { destruct (0 <=? (- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mvn (2 * q - 1) q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct ((- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * (Z.of_nat q - 1))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [] Iv W G KE [h'] (q - 1) ((- Iv - 1 + 2 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp (p - 1) - 3) (4 * (mvn (2 * q - 1) q + 1) + 32 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (12 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mvnZ (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mvnZ (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 3 <=? Z.of_N (6 * LpN (p - 1))))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mvn_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      rewrite CO in *.
      destruct (frozen_V_g1_law_hd (p - 1) Y Hp' EY Nb g HN hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [] Z + Z.of_nat c = (- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv - 1 + 4 * 4 ^ Z.of_nat q = 2 * (Eh [] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (ES : s1 = (KE, [], q, (- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [hd] Iv W G KE [] q ((- Iv - 1 + 4 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp (p - 1) - 3) (4 * (mvn (2 * q) q + 1) + 12 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
        split; [exact EF2|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
Qed.
Definition olen1 (o : sobj) : nat :=
  match o with
  | OA gs g => tlenN gs + (15 + N.to_nat g)
  | OB p g2 => length (fzBL p (N.to_nat g2))
  | OT hs g => tlenN hs + (14 + N.to_nat g)
  end.
Fixpoint olen (os : list sobj) : nat := match os with [] => 0 | o :: t => olen1 o + olen t end.
Theorem vobjXC_ok s o s' : vobjX s o = Some s' -> StepOKC s (fun r => objsV [o] r) (olen1 o) s'.
Proof.
  intro H. destruct o as [gs g|p g2|hs g]; cbn [vobjX vobj objsV olen1] in *.
  - destruct (vtrain s gs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok gs s s1 E1) (vendC_ok s1 true g s' H)).
  - destruct (vfrzX s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pX s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pX s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnX s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzXC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. lia.
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok hs s s1 E1) (vendC_ok s1 false g s' H)).
Qed.
Theorem sweep_lawC os : forall s s', vsweepX s os = Some s' -> StepOKC s (objsV os) (olen os) s'.
Proof.
  induction os as [|o t IH]; intros s s' H; cbn [vsweepX] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [olen]; lia].
  - destruct (vobjX s o) as [s1|] eqn:E; [|discriminate].
    pose proof (StepOKC_trans s _ _ s1 _ _ s' (vobjXC_ok s o s1 E) (IH s1 s' H)) as B.
    intros W G HR l n r. destruct (B W G HR l n r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split; [|exact Q2].
    destruct o; exact R2.
Qed.
