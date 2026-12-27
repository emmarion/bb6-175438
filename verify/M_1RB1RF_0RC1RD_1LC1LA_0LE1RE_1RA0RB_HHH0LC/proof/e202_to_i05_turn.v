(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c1_to_e25_sim c3_to_d28_climb d31_to_e16_pi e101_to_e121_lev e105_to_e107_skel e105_to_e707_train
 e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e17_to_f74_low e22_to_e122_dig e22_to_e55_even e27_to_e28_merge
 e48_to_e88_norm e54_to_e121_law e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e76_to_e121_irr e83_to_e89_tokj e84_to_e714_step e84_to_zq_form
 e93_to_e612_life m1_to_m2_reent.
From L3 Require lin3f07_parent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e202_path.
Import Individual62 lin3e201_law lin3e201_apply.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition at_B n g r :=
 lin3e51_wakef.fzB (front (t0 n)) ([S1] *> [S0]^^g *> r).
End lin3e202_path.

Module lin3f07_class.
Import Znumtheory Zpow_facts lin3r_rules lin3r_round lin3k_phi lin3d25_train lin3d38_level0 lin3e17_val lin3e25_body lin3e72_ind lin3c3_marker
 lin3e84_seq lin3e96_ind lin3b1_jump lin3e91_chain lin3e107_cfold lin3e112_cls lin3e112_join lin3e91_irr lin3e121_irr lin3e121_ind lin3e51_blife
 lin3e60_c0 lin3e23_body lin3e51_wakef lin3f07_parent lin3e93_sweep.
Local Open Scope nat_scope.
Definition tailX (q g:nat) (rr:side) : side :=
 retS (lin3e51_blife.dstk (q-1)) (rs [T0] ([S1] *> [S0]^^g *> rr)).
Lemma tailX_train q g rr : 1<=q ->
 mk6 *> [S0]^^0 *> tailX q g rr=
 trainR (map N.to_nat (lin3e17_val.dtsN q)) (lin3e50_btrain.Db *> [S0]^^g *> rr).
Proof.
 intro Hq. unfold tailX. rewrite lin3e60_c0.dts_dtsN. replace q with (S (q-1)) at 2 by lia.
 exact (lin3e60_c0.tail_train (q-1) _).
Qed.
Lemma Fin_tailX q g rr : lin3e25_body.Fin rr -> lin3e25_body.Fin (tailX q g rr).
Proof.
 intro F. apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app.
 apply (lin3e25_body.Fin_app [S1]). apply lin3e25_body.Fin_pow. exact F.
Qed.
Theorem pinch_irr_tail n a q g rr :
 IrrL n a (FarE 1 q g) -> lin3e25_body.Fin rr ->
 exists gd:nat,Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q) /\
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK n))
   ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^0 *> tailX q g rr)) -[tm]->+
 DthAt (S n) (Z.to_N (Fb1I (S (S n)) (seqL (S n)) (Fb0of n a) (dtsN q))) true gd
   (lin3e51_wakef.fzB (PbS n q) ([S1] *> [S0]^^(N.to_nat (Z.to_N (Z.of_nat g-costS n a q))) *> rr)).
Proof.
 intros HI HF. destruct HI as (Hc & Hq4 & Hsz & HF4 & Hmod & Hcost).
 pose proof (pinch_seq n a 0 (tailX q g rr) Hc (Fin_tailX q g rr HF)) as R0.
 rewrite (tailX_train q g rr ltac:(lia)) in R0 at 2.
 assert (Hcost':(costS n a q<=Z.of_N (N.of_nat g))%Z) by (rewrite nat_N_Z;exact Hcost).
 assert (Eg':Z.to_nat (Z.of_N (N.of_nat g)-costS n a q)=N.to_nat (Z.to_N (Z.of_nat g-costS n a q)))
   by (rewrite nat_N_Z;lia).
 destruct (Nat.even n) eqn:En.
 - assert (Ho:Nat.odd (S n)=true) by (rewrite Nat.odd_succ;exact En).
   destruct (irrL_seq_even (S n) (Fb0of n a) q (N.of_nat g) _ Ho HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Ei (S n) _ gd _ (evS_f n En)). unfold DthE,Fb0of. exact RR.
 - assert (He:Nat.even (S n)=true) by exact (evS_t n En).
   destruct (irrL_seq_odd (S n) (Fb0of n a) q (N.of_nat g) _ He HF4 Hmod Hq4 Hsz Hcost' HF) as (gd & Eg & R).
   rewrite Nat2N.id,Eg' in R. unfold Fb0of in R. pose proof (progress_trans _ _ _ _ R0 R) as RR.
   exists gd. split;[exact Eg|].
   rewrite (DthAt_Oi (S n) _ gd _ He). unfold DthO,Fb0of. exact RR.
Qed.
Definition ggR m Fb (len:nat) (st:sst) : Z :=
 (Z.of_nat (2+clS (scE m Fb) (WcE m)+GE m Fb+len)+endGap st-3+kEB m Fb
  -21-8*Z.of_nat (Lp (qE m))-4*Z.of_nat (qE m))%Z.
End lin3f07_class.

Module lin3f10_guard.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e35_kap lin3e707_train lin3e714_reserve lin3e93_sweep.
Local Open Scope Z_scope.
Definition rOK r := 1<=r<=r.
Lemma bounds_r r X k h q b s :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X k h q b s ->
 exists m,Mg s m /\ BQ q<=m /\ lin3xs6_rel.dn r*zl s<=lin3xs6_rel.nu r*(m-keep k X).
Proof. intros (R0 & _). exact (lin3xs6_rel.boundsF r X k h q b s R0). Qed.
Theorem marker_r r X k h q b s g :
 rOK r -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q b s ->
 mkGc k b q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X k h (S q) (rN g) d.
Proof.
 intros R0 A Q K F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vmk_mgR k Hd q I g m ltac:(lia) M B
    (Z.le_trans _ _ _ (mkGc_ok k b _ q R) L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|]. destruct k;[reflexivity|reflexivity|contradiction].
 - eexists. split;[exact H|].
   unfold mkR,mkM,keep in *. destruct k;[| |contradiction];cbn [isV] in *;
    exact (lin3xs6_rel.marker_marginF _ _ _ _ _ _ (proj1 R0) A U D C).
Qed.
Theorem end_r r X k h q s g k' h' q' :
 rOK r -> 64<=X -> (64<=q)%nat -> k<>KV -> margin r X k h q 2 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 kend (k,h,q,2%nat) true (rN g)=Some (k',h',q',rN g) ->
 exists d,vend s true g=Some d /\ margin r X k' h' q' (rN g) d.
Proof.
 intros R0 A Q K F L U T.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 destruct (vend_mg k Hd q I true g m ltac:(lia) M B L
   (kend_law _ _ _ _ _ _ _ _ T R)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vend_sk;[exact E|exact F|exact T].
 - eexists. split;[exact H|].
   assert (T1:keep k' X<=256*X) by (unfold keep;destruct (isV k');lia).
   unfold endM,endR in *. unfold keep in C.
   destruct k;[| |contradiction];cbn [isV] in *;
    [exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 64 _ (proj1 R0) A U T1 ltac:(lia) D C)|
     exact (lin3xs6_rel.end_marginF _ _ _ _ _ _ 32 _ (proj1 R0) A U T1 ltac:(lia) D C)].
Qed.
Theorem unwrap_r r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 1 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\
 margin r X K1 (flipH h) (if Nat.eqb h 1 then q else q-1)%nat (4+rN g mod 2) d.
Proof.
 intros R0 A Q F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 assert (J:bres I=1%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=1*zl (KV,Hd,q,I)) in D.
   change (lin3xs6_rel.dn r*zl (KV,Hd,q,I)<=lin3xs6_rel.nu r*(m-256*X)) in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m/2-Z.of_N g-4-32*X)).
   destruct R0 as (R0 & _). lin3xs6_rel.resc.
Qed.
Definition snugR r k := margin r (p4 (PK k)).
Lemma snug_r k j h q b s : snug k j h q b s -> snugR 8 k j h q b s.
Proof. apply margin_start. Qed.
Lemma snugR_mono r r' k j h q b s :
 1<=r<=r' -> snugR r k j h q b s -> snugR r' k j h q b s.
Proof. exact (lin3xs6_rel.marginF_mono r r' (p4 (PK k)) j h q b s). Qed.
End lin3f10_guard.

Module lin3f10_train.
Import lin3e105_skel lin3e111_int lin3e123_tg lin3e0_fastphi lin3e35_kap lin3e707_cost lin3e17_val lin3e707_token lin3e707_train lin3f10_guard
 lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma broad_read_r r k j h q b s g :
 rOK r -> 3<=k -> 64<=q<=ceiling k -> j<>KV -> snugR r k j h q b s ->
 broad k g -> exists d,vmk s g=Some d /\ snugR r k j h (S q) (rN g) d.
Proof.
 intros R0 K (Q & U) J F (L & H).
 destruct (large_scale k K) as (A & B & C).
 apply (marker_r r) with (b:=b);try assumption;try lia.
 pose proof (small_cost (P0K k) q ltac:(lia) U).
 unfold mkGc. destruct j,b as [|[|[|[|[|b]]]]];lia.
Qed.
Theorem broad_train_r r k j h gs g :
 rOK r -> 3<=k -> j<>KV -> Forall (broad k) gs -> broad k g ->
 forall q b s,64<=q -> q+length gs+1<=ceiling k ->
 snugR r k j h q b s ->
 exists d,vtrain s (gs++[g])=Some d /\ snugR r k j h (q+length gs+1) (rN g) d.
Proof.
 intros R0 K J L G. induction L as [|x xs X L IH];intros q b s Q U F;cbn [length] in *.
 - destruct (broad_read_r r k j h q b s _ R0 K ltac:(lia) J F G) as (d & E & D).
   exists d. cbn [app vtrain]. rewrite E. replace (q+0+1) with (S q) by lia. auto.
 - destruct (broad_read_r r k j h q b s _ R0 K ltac:(lia) J F X) as (d & E & D).
   cbn [app vtrain]. rewrite E.
   replace (q+S (length xs)+1) with (S q+length xs+1) by lia.
   exact (IH (S q) _ _ ltac:(lia) ltac:(lia) D).
Qed.
Lemma six_read_r r k j h q s p :
 rOK r -> 3<=k -> 64<=q -> j<>KV -> snugR r k j h q 2 s -> p<=PK k ->
 exists d,vmk s (6*LpF p)%N=Some d /\ snugR r k j h (S q) 2 d.
Proof.
 intros R0 K Q J F P.
 pose proof (large_scale k K). destruct (six_bound _ _ P) as (L & U).
 assert (G:(mkGc j 2 q<=Z.of_N (6*LpF p))%Z).
 { destruct j;[exact (N2Z.is_nonneg _)|exact L|contradiction]. }
 pose proof (marker_r r (p4 (PK k)) j h q 2 s (6*LpF p)%N R0 ltac:(lia) Q J F G U) as V.
 rewrite six_res in V. exact V.
Qed.
Theorem units_read_r r k j h p :
 rOK r -> 3<=k -> j<>KV -> p<=PK k ->
 forall q s,64<=q -> snugR r k j h q 2 s ->
 exists d,vtrain s (dtsN p)=Some d /\ snugR r k j h (q+p) 2 d.
Proof.
 intros R0 K J. induction p as [|p IH];intros P q s Q F.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (six_read_r r k j h q s p R0 K Q J F ltac:(lia)) as (u & E & U).
   cbn [dtsN vtrain]. rewrite E. replace (q+S p) with (S q+p) by lia.
   exact (IH ltac:(lia) (S q) _ ltac:(lia) U).
Qed.
End lin3f10_train.

Module lin3f77_gap.
Import Individual62 lin3k_phi lin3e93_sweep lin3e107_cfold lin3e111_marg lin3e112_cls lin3e112_join lin3e121_ind lin3e91_chain lin3e714_reserve
 lin3f07_parent lin3f07_class lin3f10_guard.
Local Open Scope Z_scope.
Lemma p4_pos q : 0 < p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
Lemma p4_next q : p4 (S q) = 4 * p4 q.
Proof. rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma endGap_high_cap r X kd hd y b st :
  lin3xs6_rel.rOK r -> 0 <= X -> lin3xs6_rel.margin r X kd hd y b st -> endGap st <= 8 * p4 y.
Proof.
  intros R HX (F & m & M & B). destruct st as [[[k Hd] q] Iv].
  cbn in F. destruct F as (-> & _ & -> & _).
  assert (K : 0 <= keep kd X) by (unfold keep; destruct (isV kd); lia).
  pose proof (p4_pos y) as P. pose proof (p4_next y) as S4.
  unfold lin3xs6_rel.rOK in R. unfold zl in B. unfold Mg in M.
  destruct Hd as [|h [|h2 t]].
  - assert (Mp : 0 < m - keep kd X) by nia.
    destruct kd; cbn [endGap]; lia.
  - destruct M as (Hh & M).
    assert (Mp : 0 < m - keep kd X) by nia.
    assert (Hn : 0 <= Z.of_nat h * (4 * p4 y)) by nia.
    destruct kd; cbn [endGap lin3e136_fs.tofs]; rewrite S4; lia.
  - contradiction.
Qed.
Lemma endGap_high r X kd hd y b st :
  rOK r -> 0 <= X -> lin3e714_reserve.margin r X kd hd y b st -> endGap st <= 8 * p4 y.
Proof. intros (R & _) HX F. exact (endGap_high_cap 1073741824 X kd hd y b st ltac:(unfold lin3xs6_rel.rOK;lia) HX (lin3xs6_rel.marginF_cap r X kd hd y b st R F)). Qed.
Definition entryK (m : nat) : Z :=
  let u := lin3e91_chain.Fb1R m in
  Z.of_nat (2 + clS (scE m u) (WcE m) + GE m u) - 3 + kEB m u
  - 21 - 8 * Z.of_nat (Lp (qE m)) - 4 * Z.of_nat (qE m) - costL m u.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
Lemma gap_split m len st :
  ggR m (lin3e91_chain.Fb1R m) len st - costL m (lin3e91_chain.Fb1R m)
  = Z.of_nat len + endGap st + entryK m.
Proof.
  unfold ggR, entryK. cbv zeta. rewrite Nat2Z.inj_add. ring.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e93_sweep.p4
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
Lemma tonat_pos (G : nat) D : G = Z.to_nat D -> 0 < Z.of_nat G -> Z.of_nat G = D.
Proof. lia. Qed.
End lin3f77_gap.

Module lin3i05_turn.
Import lin3e93_sweep lin3e105_skel lin3e111_marg lin3e714_reserve lin3f10_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem turn_v r X h q s g :
 rOK r -> 64<=X -> (64<=q)%nat -> margin r X KV h q 3 s ->
 BQ q<=Z.of_N g -> Z.of_N g<=64*X ->
 exists d,vmk s g=Some d /\ margin r X KE h q (rN g) d.
Proof.
 intros R0 A Q F L U.
 destruct (bounds_r _ _ _ _ _ _ _ R0 A Q F) as (m & M & B & C).
 destruct F as (F & _). destruct s as [[[j Hd] p] I].
 pose proof F as (-> & _ & -> & R).
 assert (J:bres I=3%nat) by (unfold bokP in R;lia).
 destruct (vmk_mgR KV Hd q I g m ltac:(lia) M B
    ltac:(rewrite J;exact L)) as (d & E & H & D).
 exists d. split;[exact E|]. split.
 - eapply vmk_sk;[exact E|exact F|reflexivity].
 - eexists. split;[exact H|].
   rewrite J in D |- *. change (2*zl d=2*zl (KV,Hd,q,I)) in D.
   change (lin3xs6_rel.dn r*zl (KV,Hd,q,I)<=lin3xs6_rel.nu r*(m-256*X)) in C.
   change (lin3xs6_rel.dn r*zl d<=lin3xs6_rel.nu r*(m-Z.of_N g-17-32*X)).
   destruct R0 as (R0 & _). lin3xs6_rel.resc.
Qed.
Local Open Scope nat_scope.
End lin3i05_turn.
