(* The gap in front of the next level is the gap of the child up to a small share of the parent. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require line_gap level_kind.
From L3 Require Import frozen_word level_wake parent_dies wake_level_end.
Import ListNotations.
Import machine_rules sweep_tape register_round level_death level_gaps level_wake parent_dies register_end register_state line_gap margin_small
 register_end pinch_register raw_register wake_level_count.
Local Open Scope nat_scope.
(* The gap that the parent leaves of own blanks of the child: it adds or takes at most C. *)
Lemma parent_share m own c : let C:=p4 (3*qE m+6) in Nat.even m=false -> (C<=own)%Z -> c<=9*qE m+20 ->
 exists gg,Z.of_nat gg=(own+Z.of_nat (4+c+GE m)-4*(childV m+4*p4 (qE m))-12-8*Z.of_nat (Lp (qE m)))%Z /\
  (own-C<=Z.of_nat gg<=own+C)%Z.
Proof.
 intros C Em Hc Cl. unfold C in *. clear C. destruct (seq_ratio m) as (Q0 & _ & _ & _ & _ & Rg).
 rewrite Nat.even_succ,<-Nat.negb_even,Em in Rg. cbn [negb] in Rg.
 destruct (eb_seq m Em) as (_ & _ & L). cbv zeta in Q0,Rg,L.
 pose proof (Lp_Z (qE m)) as LQ. pose proof (register_size.compare_p4 (S (qE m)+5) (3*qE m+6) ltac:(lia)) as P.
 rewrite p4plus in P. change (p4 5) with 1024%Z in P. rewrite fourS in P,LQ.
 eexists (Z.to_nat _). rewrite Z2Nat.id;[split;[reflexivity|]|];clear - Hc Q0 Rg L Cl P LQ;lia.
Qed.
(* The child reads what lies behind it to the blank tape, and its parent dies in front of what it leaves. The next level
   starts in front of the same tape, and the gap there is that of the child up to C. *)
Theorem child_gap m obj (len:nat) (st:sst) rr : let C:=p4 (3*qE m+7) in let own:=(Z.of_nat len+endGap st)%Z in
 Nat.even m=false -> reading_step.StepOKL (scE m) obj len st -> endOK st -> (C<=own)%Z ->
 endTail st 0inf=rr -> exists dst h,leftC m (obj 0inf) -[tm]->+ dst /\ (own-C<=Z.of_nat h<=own+C)%Z /\ DeathGap m h rr dst.
Proof.
 intros C own Em HS HE Hcost Tape. unfold C in *. clear C.
 replace (3*qE m+7) with (S (3*qE m+6)) in * by lia. rewrite fourS in *. set (C:=p4 (3*qE m+6)) in *.
 pose proof (four_pos (3*qE m+6)) as Hc0. fold C in Hc0.
 destruct (wc_rep m) as (Wc & HRc & Cl & Small).
 destruct (parent_share m own _ Em ltac:(fold C;clear -Hcost Hc0;lia) Cl) as (gg & Eg0 & Band). fold C in Band.
 destruct (eb_seq m Em) as (F & Mod & L). cbv zeta in F,Mod,L.
 pose proof (register_size.pow4_lin (qE m)) as PL.
 set (q:=qE m) in *. set (a:=gapC m) in *. set (T:=wake_level_count.landingAt (S m) a) in *.
 assert (Hq:64<=q) by (pose proof (counter_level.counter_level_numbers.lev_pa (S m));pose proof (counter_level.counter_level_numbers.lev_am (S m));unfold q;lia).
 pose proof (BQ_small q ltac:(lia)) as Big. pose proof (BQ_ge q) as Bg.
 assert (F0:(0<=child_behind_parent.FF (2*register_late.lp (S m)+4))%Z) by exact (Z.lt_le_incl _ _ (four_pos _)).
 destruct (child_rep m a ([S1] *> rs (T1 :: frozen_word.fzr q) ([S1] *> [S0]^^(frozen_first_round.hcost q) *> [S0]^^(GE m) *> obj 0inf)) Em
   ltac:(unfold a;lia)) as (W & n & G & HRep & Cnt & R0).
 fold q T in HRep,Cnt.
 set (CC:=(Z.of_nat (2+clS (scE m) Wc+GE m+len)+endGap st)%Z).
 assert (Eg1:Z.of_nat gg=(CC-10-4*(T+4*p4 q)-8*Z.of_nat (Lp q))%Z) by (rewrite Eg0;unfold own,CC,q;clear;lia).
 assert (CC0:(1<=CC)%Z) by (unfold CC,own in *;clear -Hcost Hc0;lia). clear Eg0.
 assert (P2:p4 (S (S q))=(16*p4 q)%Z) by (rewrite !fourS;lia).
 destruct (parent_dies q _ W G q (scE m) obj len st Wc (N.of_nat (GE m)) n (register_view.pile (pinchK m))
   (Z.to_nat CC) gg ltac:(lia) HRep) as (X & R1 & EX).
 - unfold bres. clear -Mod. lia.
 - lia.
 - clear -L Big Bg. lia.
 - intros l r. apply Small.
 - exact HRc.
 - exact HS.
 - exact HE.
 - rewrite Nat2N.id. fold CC. clear -CC0. lia.
 - clear -Eg1 P2 CC0. lia.
 - rewrite Nat2N.id,Tape in R1.
   assert (HXa:X-2=N.to_nat (aEBN m)) by (unfold aEBN;fold q a T;rewrite fourS in Cnt;rewrite P2 in EX;clear -Cnt EX;lia).
   destruct (start_gap m gg rr Em ltac:(change (C<=Z.of_nat gg)%Z;clear -Hcost Band Hc0;lia)) as (dst & h & R3 & Hh & Gap).
   change (Z.of_nat gg-C<=Z.of_nat h<=Z.of_nat gg)%Z in Hh.
   exists dst,h. split.
   + unfold leftC,frozen_word.fzB. fold q a. eapply progress_trans;[exact R0|]. eapply progress_trans;[exact R1|]. eapply progress_trans;[exact (walk_left_end.leftend_ret_frame (pinchK m) _)|].
     rewrite HXa. exact R3.
   + split;[clear -Hh Band Hc0;lia|exact Gap].
Qed.
