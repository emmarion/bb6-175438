(* lin3xs6_z_v19_ctwo: lin3v19_ctwo WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3v19_ctwo. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1s lin3e112_join lin3e137_cnt lin3e20_zone lin3e213_train lin3e216_room lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e223_token lin3e227_relay lin3e331_unit lin3e332_append lin3e35_kap lin3e368_origin lin3e37_lean lin3e478_moves lin3e671_law lin3e696_law lin3e699_guard lin3e700_space lin3e705_end lin3e706_join lin3e706_single lin3e707_cost lin3e707_token lin3e707_train lin3e709_walk lin3e712_rest lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e787_seed lin3e787_stop lin3e787_visit lin3e93_sweep lin3f01_guard lin3f01_site lin3f02_site lin3f10_entry lin3xs6_z_f10_entry lin3f10_guard lin3xs6_z_f10_guard lin3f11_child lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3f13_dead lin3xs6_z_f13_dead lin3f14_child lin3xs6_z_f14_child lin3f14_dead lin3xs6_z_f14_dead lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3f18_sweep lin3f19_count lin3f79_base lin3f80_f12_size lin3xs6_z_f80_f12_size lin3f80_f17_row lin3xs6_z_f80_f17_row lin3h96_gap lin3i05_series lin3i05_turn lin3xs6_z_i05_turn lin3i09_gate lin3i09_last lin3k_phi lin3v19_seed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e696_law lin3e671_law lin3e712_rest lin3e787_visit lin3e37_lean lin3e108_l1s lin3e137_cnt lin3e223_token lin3e223_cycle lin3e223_place lin3e221_blocks lin3e368_origin lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop lin3e699_guard lin3f01_site lin3f01_guard lin3e93_sweep.
From L3 Require Import lin3e478_moves lin3e705_end lin3e706_single lin3e706_join lin3e709_walk lin3e331_unit lin3e332_append lin3f01_site lin3f01_guard lin3f02_site lin3e707_train lin3e112_join lin3f10_guard lin3xs6_z_f10_guard lin3f10_entry lin3xs6_z_f10_entry lin3f11_walk lin3xs6_z_f11_walk lin3f12_gap lin3xs6_z_f12_gap lin3e714_reserve lin3xs6_z_e714_reserve lin3e707_cost lin3e213_train lin3e216_room lin3f13_dead lin3xs6_z_f13_dead lin3f14_dead lin3xs6_z_f14_dead lin3f14_child lin3xs6_z_f14_child lin3e716_iter lin3e787_seed lin3e787_visit lin3e714_train lin3xs6_z_e714_train lin3e707_token lin3f11_child lin3f16_older lin3xs6_z_f16_older lin3f17_row lin3xs6_z_f17_row lin3e696_law lin3f18_sweep lin3e93_sweep.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3v19_ctwo.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Theorem child_gap_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists d w c obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len d /\ afterM 17 k b w c d /\
  (c=2 \/ b=true /\ c=4) /\
  w+2+(if b then 2 else 0)=PK k+4+u*(PK k+3)+t+offM false u /\
  2*PK k+5<=w /\ 1<=t /\ 1<=u /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den R 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar TD Pay.
 destruct (four_single n K4) as (Ev & Lc). fold m in Ev,Lc.
 destruct (lin3i05_series.two_series n q rear h a t g R Room Room2 Stop Ar TD Pay) as (Ser & T1 & Sm & U1).
 fold m k u in Ser,Sm,U1.
 assert (Hg:g=N.of_nat (6*Lp (PK k))).
 { destruct TD as (_ & s & mm & _ & TDm). cbv zeta in TDm. tauto. }
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct (child_entry m Fb ltac:(unfold k,level in K7;unfold m;lia) Ev Lc) as (d0 & P & D0).
 change (S m+2) with k in P,D0.
 assert (Ts:tailSeed m=1) by (unfold tailSeed;rewrite Ev,Lc;reflexivity).
 rewrite Ts in *.
 destruct (large_scale k K) as (Big & _).
 assert (R0:rOK 17) by (unfold rOK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (C:PK k+4+u*(PK k+3)+t+1+offM false u<=lin3e707_train.ceiling k+(1+1)).
 { unfold PK,lin3e707_train.ceiling. rewrite Nat.pow_2_r.
   assert (u<=P0K k) by lia. assert (t<=P0K k) by lia.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) H). nia. }
 destruct (lin3xs6_z_f80_f12_size.series_walkS 17 k g t _ u _ R0 K Ser false (PK k+4) d0
   ltac:(unfold PK;lia) C D0) as (d1 & w & xs & obj & len & Step & Lv & W0 & Bx & _ & I & Eq).
 fold b in Lv.
 assert (PKb:422<=PK k) by (unfold PK;lia).
 destruct (gap_six 17 k b w xs d1 R0 K ltac:(lia) ltac:(lia) Bx Lv) as (d & V & Af).
 rewrite <-Hg in V.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ P)
   (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Step (lin3f79_base.vtrainC_okL _ _ _ V))) as Run.
 exists d. do 4 eexists. split;[exact Run|]. split;[exact Af|].
 split.
 { unfold resM. rewrite (proj2 (last_gap k K)). destruct b;[destruct xs|];auto. }
 split;[destruct b;lia|]. split;[destruct b;lia|].
 split;[exact T1|]. split;[exact U1|]. split;[exact Sm|].
 assert (J:finalPlan n h<>[]).
 { unfold finalPlan. intro X. apply (f_equal (@length _)) in X.
   rewrite plan_length in X. discriminate. }
 unfold incoming,rearRuns. fold k. change (S m+2) with k.
 rewrite (reset_G k g _ J),(Eq R),!markers. reflexivity.
Qed.
Theorem child_dead_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 gates k (20+8*q+8) (S (S (3+2*q))) ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  (if b then margin 18 (p4 (upperP k)) KE 0 w 3 e else margin 18 (p4 (upperP k)) KV 0 w 3 e) /\
  w+(if b then 2 else 0)=2*PK k+5+u*(PK k+3)+t+offM false u /\
  1<=t /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den (trailRuns (previousGaps k q) rear) 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Stop Ar Gt En U4 TD Pay.
 destruct (child_gap_two n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar TD Pay)
   as (d0 & w0 & c & obj & len & Run & Af & Cc & Sz & Wl & T1 & U1 & Sm & I).
 fold m k u b in Run,Af,Cc,Sz,Wl,I,Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 assert (K:3<=k) by lia.
 destruct TD as (_ & s & mm & CD & TDm). cbv zeta in TDm. fold k in CD,TDm.
 destruct TDm as (_ & _ & _ & HR).
 destruct (lin3h96_gap.crossing_gap k _ _ s mm K Gt En CD) as ((Wlo & Whi) & Wr).
 assert (Ej:firstIndex false (18+4*q)=nextEight (20+8*q+8)) by (unfold firstIndex,origin,nextEight;lia).
 assert (Ed:3+2*(q+2)=twoExtra (S (S (3+2*q)))) by (unfold twoExtra;lia).
 rewrite Ej,Ed in HR.
 set (wd:=lowerGap k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) (bigToken s mm)) in *.
 destruct (large_scale k K) as (Big & B1 & B2).
 assert (PKb:422<=PK k) by (unfold PK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1b:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 assert (C:w0+PK k+1<=lin3e707_train.ceiling k).
 { unfold PK,lin3e707_train.ceiling in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1b). destruct b;nia. }
 pose proof (small_cost (P0K k) (w0+PK k) ltac:(lia) ltac:(unfold lin3e707_train.ceiling in C;lia)) as V.
 assert (Up:(p4 (PK k)<=p4 (upperP k))%Z).
 { apply compare_p4. unfold upperP,Pnx. lia. }
 assert (Y64:(64<=p4 (upperP k))%Z) by lia.
 assert (R17:rOK 17) by (unfold rOK;lia).
 assert (R18:rOK (17+1)) by (unfold rOK;lia).
 destruct (dead_lift 17 k b w0 c (N.of_nat wd) (p4 (upperP k)) d0 R17 R18
   K ltac:(unfold PK in Wl;lia) C ltac:(tauto) Y64
   (lift_ok 17 (upperP k) (w0+PK k) R17 ltac:(unfold upperP,Pnx;destruct b;lia))
   ltac:(rewrite nat_N_Z;lia) Af) as (e & E & Me).
 rewrite Wr in Me. change (17+1)%Z with 18%Z in Me.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.word_lawL _ _ _ _ E)) as Run2.
 exists e,(w0+PK k+3). do 2 eexists. split;[exact Run2|].
 split;[destruct b;exact Me|].
 split;[destruct b;lia|]. split;[exact T1|]. split;[exact Sm|].
 rewrite I,HR,dead_render. reflexivity.
Qed.
Theorem child_older_two n q rear h a t g R Fb :
 let m:=S n in let k:=level n in let u:=turnsLeft m h in
 let b:=lastSide false u in
 7<=k -> k mod 4=0 -> partialSpace n q -> 2*(18+4*q)+12<=cntA m false ->
 lastTurn k=q -> chooseStop k q=CrossTwo -> tailArith k q CrossTwo ->
 4<=u ->
 tailData n q rear CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists e w obj len,
  lin3f79_base.StepOKL (scE m Fb) obj len e /\
  margin 19 (p4 (upperP k)) KE 0 w 3 e /\
  w+(if b then 2 else 1)=2*PK k+5+u*(PK k+3)+t+offM false u+length (previousGaps k q) /\
  length (previousGaps k q)<=q/2 /\ 1<=t /\ 2*t+2*u<=cntA m false+2 /\
  incoming m (tailSeed m+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den rear 0inf).
Proof.
 intros m k u b K7 K4 Room Room2 Last Stop Ar U4 TD Pay.
 assert (Gt:gates k (20+8*q+8) (S (S (3+2*q)))) by (rewrite <-Last;exact (lin3i09_gate.gates_last k K7)).
 assert (En:enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q))))).
 { rewrite <-Last. apply (lin3i09_gate.enables_two k K7). rewrite Last. exact Stop. }
 destruct (child_dead_two n q rear h a t g R Fb K7 K4 Room Room2 Stop Ar Gt En U4 TD Pay)
   as (e0 & w0 & obj & len & Run & Mg & Sz & T1 & Sm & I).
 fold m k u b in Run,Mg,Sz,I,Sm.
 pose proof (count_small n) as Cs. fold m k in Cs.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (PKb:422<=PK k) by (unfold PK;lia).
 assert (OM:offM false u<=2) by (unfold offM;destruct (Nat.even u);lia).
 assert (U1:u<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=u*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (older_count k q K7) as Oc.
 pose proof (last_small k) as Ls. rewrite Last in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & Tg).
 assert (Pos:0<length (previousGaps k q)).
 { rewrite Len. apply (lin3i09_last.two_marker k q K7 Last).
   unfold chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;
     try discriminate). lia. }
 set (P:=upperP k) in *.
 assert (P128:128<=P) by (unfold P,upperP,Pnx,PK;lia).
 assert (W64:64<=w0) by (unfold PK in *;destruct b;lia).
 assert (WL:w0+length (previousGaps k q)<=limit P).
 { unfold limit,P,upperP,Pnx,PK in *. rewrite Nat.pow_2_r.
   pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1). destruct b;nia. }
 assert (R18:rOK 18) by (unfold rOK;lia).
 assert (R19:rOK 19) by (unfold rOK;lia).
 assert (Lf:(lin3xs6_rel.liftR 18 (p4 P) w0)).
 { apply (lift_ok 18 P w0 R18). unfold P,upperP,Pnx. destruct b;lia. }
 pose proof (four_pos P) as Fp.
 assert (Y64:(64<=p4 P)%Z) by (apply big_price;exact P128).
 assert (Mg19:if b then margin 19 (p4 P) KE 0 w0 3 e0 else margin 19 (p4 P) KV 0 w0 3 e0).
 { destruct b;exact (lift_reserve 18 (p4 P) (p4 P) _ _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) Lf Mg). }
 assert (Tail:exists e,vtrain e0 (previousGaps k q)=Some e /\
   margin 19 (p4 P) KE 0 (w0+length (previousGaps k q)-(if b then 0 else 1)) 3 e).
 { destruct b.
   - destruct (tagged_train 19 P KE 0 (previousGaps k q) ltac:(lia) P128 ltac:(discriminate) Tg w0 e0 W64 WL Mg19)
       as (e & E & Me).
     exists e. split;[exact E|]. rewrite Nat.sub_0_r. exact Me.
   - destruct (previousGaps k q) as [|g0 gs] eqn:EG;[cbn [length] in Pos;lia|].
     pose proof (Forall_inv Tg) as ((Lo & Hi) & R3). pose proof (Forall_inv_tail Tg) as Tg2.
     cbn [length] in WL.
     pose proof (small_cost P w0 P128 ltac:(unfold limit in WL;lia)) as Sc.
     destruct (lin3xs6_z_i05_turn.turn_v 19 (p4 P) 0 w0 e0 g0 R19 Y64 W64 Mg19 ltac:(lia) Hi) as (d & Vd & Md).
     rewrite R3 in Md.
     destruct (tagged_train 19 P KE 0 gs ltac:(lia) P128 ltac:(discriminate) Tg2 w0 d W64 ltac:(lia) Md)
       as (e & E & Me).
     exists e. split;[cbn [vtrain];rewrite Vd;exact E|].
     cbn [length]. replace (w0+S (length gs)-1) with (w0+length gs) by lia. exact Me. }
 destruct Tail as (e & E & Me).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.vtrainC_okL _ _ _ E)) as Run2.
 exists e,(w0+length (previousGaps k q)-(if b then 0 else 1)). do 2 eexists. split;[exact Run2|].
 split;[exact Me|]. split;[destruct b;lia|]. split;[exact Oc|]. split;[exact T1|]. split;[exact Sm|].
 rewrite I,trailRuns_den,markers. reflexivity.
Qed.
Theorem child_at_seed_two n U h a t g R Fb u m base :
 let m':=S n in let k:=level n in let q:=lastTurn k in let uu:=turnsLeft m' h in
 let b:=lastSide false uu in let P:=upperP k in
 7<=k -> k mod 4=0 ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> 4<=uu ->
 rootCase k (lin3e671_law.rootDate k) -> seedGap k ->
 seedAt k U=(u,m,base) ->
 tailData n q (lastRear k U) CrossTwo h a t g R -> (L6K k<=g)%N ->
 exists e y obj len,
  lin3f79_base.StepOKL (scE m' Fb) obj len e /\
  rowAt 19 P false y 3 e /\
  y+(if b then 2 else 1)=2*PK k+5+uu*(PK k+3)+t+offM false uu+S (q-u)*(P+3)+m /\
  1<=t /\ 2*t+2*uu<=cntA m' false+2 /\ m<=P0K k /\
  lin3e671_law.rootDate k<=u /\ u<q /\ seedCase k u m /\
  incoming m' (tailSeed m'+1) (trlG k g (finalPlan n h)) (rearRuns n h a t g R) 0inf
   =obj (den base 0inf).
Proof.
 intros m' k q uu b P K7 K4 Stop Ar U4 Choice Gap Seed TD Pay.
 destruct (lin3v19_seed.seed_sweep_two k U u m base K7 Stop Choice Gap Seed) as (Root & Lt & Mb & Sw).
 fold q in Lt,Sw.
 destruct (child_older_two n q (lastRear k U) h a t g R Fb K7 K4 (room_to_cross n K7) (lin3f19_count.rows_count n K7)
   eq_refl Stop Ar U4 TD Pay) as (e0 & w & o1 & l1 & Run & Mg & Sz & Oc & T1 & Sm & I).
 fold m' k q uu b P in Run,Mg,Sz,Oc,I,Sm.
 pose proof (count_small n) as Cs. fold m' k in Cs.
 destruct (large_scale k ltac:(lia)) as (Big & _).
 assert (OM:offM false uu<=2) by (unfold offM;destruct (Nat.even uu);lia).
 assert (U1:uu<=P0K k) by lia. assert (U2:t<=P0K k) by lia.
 assert (Mu4:4*(PK k+3)<=uu*(PK k+3)) by (apply Nat.mul_le_mono_r;exact U4).
 pose proof (last_small k) as Ls. fold q in Ls.
 assert (Q2:q/2<=q) by (apply Nat.div_le_upper_bound;lia).
 assert (Tq:S (q-u)<=P0K k+1) by lia.
 destruct (lin3e715_saved.saved_gaps k q K7) as (Len & _). cbv zeta in Len.
 destruct (lin3xs6_z_f80_f17_row.rewind_c 19 k u m (S (q-u)) ltac:(lia) K7 Root Sw false w e0
   ltac:(unfold PK in *;destruct b;lia)
   ltac:(fold P;unfold limit,P,upperP,Pnx,PK in *;rewrite Nat.pow_2_r;
         pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) U1);
         pose proof (Nat.mul_le_mono_r _ _ (4*(2*P0K k+2)+8+3) Tq);destruct b;nia) Mg)
   as (o2 & l2 & e & y & Path & Rw & Y & I2).
 fold P in Rw,Y,I2. cbn [savedCount] in Y.
 replace (u+(q-u)) with q in Y by lia.
 exists e,y. do 2 eexists.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|]. split;[exact Rw|].
 split;[fold q in Len;destruct b;lia|]. split;[exact T1|]. split;[exact Sm|]. split;[exact Mb|].
 split;[exact Root|]. split;[exact Lt|].
 split;[exact (seed_cases k U u m base Choice Seed)|].
 rewrite I. unfold lastRear. rewrite Seed. fold q. rewrite I2. reflexivity.
Qed.
