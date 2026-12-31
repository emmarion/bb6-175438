(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e131_to_f79_base d18_to_d26_hand e101_to_e106_link e101_to_i18_meter e107_to_e472_return e109_to_e112_eb e112_to_e216_room e122_to_i44_rear
 e17_to_e54_endl e136_to_e608_balance e22_to_e57_ev e25_to_e67_next e50_to_e87_run e56_to_e84_odd e59_to_f07_parent e74_to_e96_ind e98_to_e106_ev
 e93_to_e191_boundary b2_to_d1_level2 e52_to_e52_e2 c1_to_s8_bor.
From L3 Require lin3b1_jump lin3e16_child lin3f40_gap lin3s7_blk lin3e82_word.
Import ListNotations.
From L3 Require lin3h94_tail.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f28_entry.
Import lin3r_rules lin3r_round lin3k_phi lin3e84_seq lin3e91_sweep lin3e107_cfold lin3e112_cls lin3e112_join
 lin3f07_parent lin3e136_fs lin3e93_sweep lin3f40_gap lin3d24_leftend lin3e101_root lin3e123_tg lin3e136_gap lin3e196_num
 lin3e196_contact lin3d25_train lin3d28_dd.
Local Open Scope nat_scope.
(* The gap that the parent leaves of own blanks of the child: it adds or takes at most C. *)
Lemma parent_share m own : let C:=p4 (3*qE m+6) in Nat.even m=false -> (C<=own)%Z ->
 exists gg,Z.of_nat gg=(own+Z.of_nat (3+clS (scE m) (WcE m)+GE m)+12*Z.of_nat (qE m)-4*LamL m-8*Z.of_nat (Lp (qE m)))%Z /\
  (own-C<=Z.of_nat gg<=own+C)%Z.
Proof.
 intros C Em Hc. unfold C in *. clear C. destruct (seq_ratio m) as (Q0 & _ & _ & _ & _ & Rg). rewrite Nat.even_succ,<-Nat.negb_even,Em in Rg. cbn [negb] in Rg.
 destruct (eb_seq m Em) as (_ & _ & L & U). cbv zeta in Q0,Rg,L,U.
 assert (Cl:(clS (scE m) (WcE m)<=9*qE m+20)%nat).
 { cbn [clS]. rewrite lin3e136_gap.cl_P by (discriminate || reflexivity).
   pose proof (lin3s9_fresh.cellsW_le (WcE m)) as Cw. rewrite lin3s7_blk.blkN_length in *. cbn [lin3e82_word.hc].
   assert (T:(lin3b1_jump.tlen (kT K1)<=8)%nat) by (cbn;lia). clear - Cw T. lia. }
 pose proof (p4_Lp (qE m)) as LQ. pose proof (lin3e216_room.compare_p4 (S (qE m)+5) (3*qE m+6) ltac:(lia)) as P.
 rewrite p4plus in P. change (p4 5) with 1024%Z in P. rewrite fourS,p4_eq in P,LQ.
 eexists (Z.to_nat _). rewrite Z2Nat.id;[split;[reflexivity|]|];clear - Hc Q0 Rg L U Cl P LQ;lia.
Qed.
(* The child reads what lies behind it to the blank tape, and its parent dies in front of what it leaves. The next level
   starts in front of the same tape, and the gap there is that of the child up to C. *)
Theorem child_gap m obj (len:nat) (st:sst) d rr : let C:=p4 (3*qE m+7) in let own:=(Z.of_nat len+endGap st)%Z in
 Nat.even m=false -> lin3e25_body.Fin (obj 0inf) -> lin3f79_base.StepOKL (scE m) obj len st -> endOK st -> (C<=own)%Z ->
 endTail st=[S0]^^d *> rr -> lin3e25_body.Fin rr ->
 exists dst h,leftC m (obj 0inf) -[tm]->+ dst /\ (own-C<=Z.of_nat h<=own+C+Z.of_nat d)%Z /\ DeathGap m h rr dst.
Proof.
 intros C own Em HX HS HE Hcost Tape Fin. unfold C in *. clear C.
 replace (3*qE m+7) with (S (3*qE m+6)) in * by lia. rewrite fourS in *. set (C:=p4 (3*qE m+6)) in *.
 pose proof (four_pos (3*qE m+6)) as Hc0. fold C in Hc0.
 destruct (parent_share m own Em ltac:(fold C;clear -Hcost Hc0;lia)) as (gg & Eg0 & Band). fold C in Band.
 destruct (eb_seq m Em) as (F & Mod & L & _). cbv zeta in F,Mod,L.
 pose proof (lin3e112_eb.pow4_lin (qE m)) as PL.
 set (q:=qE m) in *. set (a:=gapC m).
 assert (EI:landingAt m a=(LamL m-4*4^Z.of_nat q-3*Z.of_nat q-3)%Z).
 { unfold landingAt,a,gapC. change (sizeC m) with q.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold lin3e106_ev.LamE. lia. }
 assert (Hq:64<=q) by (pose proof (lin3e123_ea.lp_seq_ge m);unfold q;lia).
 pose proof (BQ_small q ltac:(lia)) as Big. pose proof (BQ_ge q) as Bg. rewrite p4_eq in Big.
 assert (F0:(0<=lin3e16_child.FF (2*lin3e56_memo.lp (lin3e72_ind.seqL m)+4))%Z) by (unfold lin3e16_child.FF;apply Z.pow_nonneg;lia).
 destruct (child_rep m a _ Em (Fin_fzrest q _ (lin3e25_body.Fin_app [S1] _ (lin3e25_body.Fin_pow (lin3e58_hand.hcost q) _ (lin3e25_body.Fin_pow (GE m) _ HX))))
   ltac:(unfold a,gapC;lia) ltac:(change (sizeC m) with q;lia)) as (W & n & G & HRep & Cnt & R0).
 change (sizeC m) with q in HRep,Cnt.
 set (CC:=(Z.of_nat (2+clS (scE m) (WcE m)+GE m+len)+endGap st)%Z).
 assert (Eg1:Z.of_nat gg=(CC+1+12*Z.of_nat q-4*LamL m-8*Z.of_nat (Lp q))%Z) by (rewrite Eg0;unfold own,CC,q;clear;lia).
 assert (CC0:(1<=CC)%Z) by (unfold CC,own in *;clear -Hcost Hc0;lia). clear Eg0.
 pose proof (wc_word m:lin3k_phi.regP [0] (WcE m)=enc (phiO (q-1) (2*Lp (q-1)-3))) as EW.
 assert (P2:p4 (S (S q))=(16*4^Z.of_nat q)%Z) by (rewrite !fourS,p4_eq;lia).
 destruct (parent_dies q _ W G q (scE m) obj len st (WcE m) (N.of_nat (GE m)) n (ls 0inf (map N.to_nat (pinchK m)++KA))
   (Z.to_nat (CC-1)) gg ltac:(lia) HRep) as (X & R1 & EX).
 - rewrite EI. unfold bres. clear -Mod. unfold q. lia.
 - lia.
 - lia.
 - intros l r. cbn [cfgS]. rewrite cfgK_P by discriminate. rewrite EW. reflexivity.
 - exact (wc_rep m).
 - exact HS.
 - exact HE.
 - rewrite Nat2N.id. fold CC. clear -CC0. lia.
 - clear -Eg1 EI P2 CC0. lia.
 - rewrite Nat2N.id in R1.
   pose proof (lin3h84_ice.ice_walk X (map N.to_nat (pinchK m)) (6*Lp q) (train Short q gg (endTail st))) as R2.
   assert (HXa:X-2=N.to_nat (aEBN m)) by (fold q;rewrite Nat2Z.inj_succ,Z.pow_succ_r,EI in Cnt by lia;rewrite P2,EI in EX;clear -Cnt EX;lia).
   destruct (start_gap m (gg+d) rr Em Fin ltac:(change (C<=Z.of_nat (gg+d))%Z;clear -Hcost Band Hc0;lia)) as (dst & h & R3 & Hh & Gap).
   change (Z.of_nat (gg+d)-C<=Z.of_nat h<=Z.of_nat (gg+d))%Z in Hh.
   exists dst,h. split.
   + eapply progress_trans;[exact R0|]. eapply progress_trans;[exact R1|]. eapply progress_trans;[apply R2;[lia|apply pinchK_ge2]|].
     rewrite HXa,Tape,<-train_zeros. exact R3.
   + split;[clear -Hh Band Hc0;lia|exact Gap].
Qed.
End lin3f28_entry.
