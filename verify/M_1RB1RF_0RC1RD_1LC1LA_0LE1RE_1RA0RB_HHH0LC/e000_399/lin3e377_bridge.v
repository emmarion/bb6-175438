From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e228_loop lin3e227_relay lin3e223_cycle lin3e221_loop lin3e255_run lin3e236_push lin3e236_turns lin3e137_cnt lin3e368_origin lin3e228_two lin3e25_body lin3e36_res lin3r_rules lin3e372_entry lin3e368_opening lin3e374_dates lin3e375_entry lin3e375_size lin3e238_guard lin3e238_cross lin3e376_scalar lin3e376_carry lin3e376_guards.
Import ListNotations.
From L3 Require Import lin3e377_exit lin3e377_return lin3e377_guard lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition onReturn n l y g r src :=
 let ka:=level n in let irr:=branch n in
 let k:=pairsB irr 2 4 in let i:=indexB irr 2 4 in let t:=waitB irr 2 4 in
 let d:=balanceAt ka i t in let h:=placedGap ka d 2 y in
 let u:=incoming3 ka d 2 in
 exists xs a mid, length xs=4 /\ allows3 ka (lam3*u+kap3K ka)%Z /\
 src -[tm]->+ mid /\
 restored n irr (k+28) (i+32) (t+8) l xs a h u irr (middleSize n) g r mid.
Definition entryOne n l y g r c :=
 let ka:=level n in let p:=middleSize n in
 (p4 p<=Z.of_nat y<=120*p4 p)%Z /\ (needFar (branch n) (even4 ka) p<=Z.of_nat g)%Z /\
 exists Rt rs, length rs=2 /\ rearIn (branch n) p g r=den Rt 0inf /\ freshState n l Rt rs y c.
Theorem through_contact n l y g r c : initialTests n -> Fin r -> entryOne n l y g r c ->
 onReturn n l y g r c.
Proof.
 intros Test F (Price & Paid & Rt & rs & Len & Tail & Row).
 pose proof (date_four_guards _ Test) as (G & J0 & W0).
 destruct (carry_both n (branch n) (pairsB (branch n) 2 4) (indexB (branch n) 2 4) (waitB (branch n) 2 4)
   l Rt rs y (middleSize n) c ltac:(intro X;rewrite X in Len;discriminate)
   ltac:(rewrite Len;lia) ltac:(rewrite Len;exact G) (middle_room n) Price J0 W0 (proj2 Test) Row)
   as (a & mid & (Ready & _ & Count & _ & _ & Sync & _) & _ & U & Full & Stop & Move).
 pose proof Row as (_ & _ & I0 & _ & Id & _).
 set (ka:=level n) in *. set (irr:=branch n) in *.
 set (k:=pairsB irr 2 4) in *. set (i:=indexB irr 2 4) in *. set (t:=waitB irr 2 4) in *.
 pose proof (second_guards n Test) as (_ & J & W).
 pose proof (shift_one n rs y Test Len Ready) as A.
 rewrite Len in U,Stop,Count. rewrite <-Tail in Stop.
 set (xs:=after3 ka i t rs y) in *.
 change (length xs=4) in Count.
 assert (I1:i0K ka+4<=firstIndex irr (k+28)) by (unfold firstIndex in *;lia).
 assert (Id1:relayIndex irr (k+28) (thrice nextEight (i+32))) by
    (unfold relayIndex,firstIndex,thrice,twice,nextEight in *;lia).
 assert (Space:2*fourMore (k+28)<=cntA (S n) irr).
 { change (2*(k+32)<=cntA (S n) irr) in J. unfold fourMore. lia. }
 assert (Win:window ka (thrice nextEight (i+32)) (thrice twoExtra (t+8)) 2).
 { replace (thrice nextEight (i+32)) with (i+8*7) by (unfold thrice,twice,nextEight;lia).
   replace (thrice twoExtra (t+8)) with (t+2*7) by (unfold thrice,twice,twoExtra;lia).
   exact (window_tail ka i t 2 7 (window_shrink _ _ _ _ 9 W ltac:(lia) ltac:(lia)) (le_n _)). }
 exists xs,(N.to_nat a),mid. split;[exact Count|].
 split;[fold ka irr;fold i t;rewrite U;exact A|]. split;[exact Move|].
 exact (restore_both n irr (k+28) (i+32) (t+8) l xs (N.to_nat a) _ _ irr (middleSize n) g r mid
   I1 Id1 Space Win ltac:(intro E;rewrite E in Count;discriminate) Full Sync
   (reentry_scale n) Paid F Stop).
Qed.
