From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e283_age lin3e289_lower lin3e259_index lin3e263_age lin3e283_test lin3e389_date lin3e390_bits lin3e285_index lin3e305_rate lin3e263_rule.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition start3 m := 48+64*m.
Definition bits3 m := (2800+128*Z.of_nat m)%Z.
Definition extra3 m := 20+4*m.
Ltac clock_parts x :=
 pose proof (Nat.div_mod x 4 ltac:(lia));pose proof (Nat.mod_upper_bound x 4 ltac:(lia)).
Lemma phase3 m : synced 2 highMode (start3 m) 63.
Proof.
 change (ready_date highMode (start3 m) /\
   ready_date (over highMode) (age highMode (start3 m)) /\
   clockAt (age (over highMode) (age highMode (start3 m)))+3<4).
 unfold ready_date,age,clockAt,start3.
 change (lost highMode) with 0. change (lost (over highMode)) with 3.
 clock_parts (48+64*m). clock_parts ((48+64*m)/4-0).
 clock_parts (((48+64*m)/4-0)/4-3). repeat split;lia.
Qed.
Lemma request3 m d f g e : appendRow [d;f;g] e highMode (start3 m+63)<>[].
Proof.
 set (Q:=start3 m+63).
 assert (A:fullAt Q=true /\ fullAt (age highMode Q)=true /\
     fullAt (age (over highMode) (age highMode Q))=true).
 { unfold fullAt,clockAt,age,Q,start3.
   change (lost highMode) with 0. change (lost (over highMode)) with 3.
   clock_parts (48+64*m+63). clock_parts ((48+64*m+63)/4-0).
   clock_parts (((48+64*m+63)/4-0)/4-3).
   repeat split;apply Nat.eqb_eq;lia. }
 destruct A as (H & J & K). cbn [appendRow]. rewrite H,J,K. discriminate.
Qed.
Lemma cover3 m : covers 0 2 highMode (start3 m) 63 (bits3 m) /\
 covers 0 2 highMode (start3 m) 64 (bits3 m).
Proof.
 unfold bits3,start3. cbn [covers].
 change (depth_unit 0) with 1%Z. change (depth_unit 1) with 4%Z. change (depth_unit 2) with 16%Z.
 unfold age. change (lost highMode) with 0. change (lost (over highMode)) with 3.
 cbv beta iota zeta delta [highMode over source older countAt markerAt].
 replace ((48+64*m)/4-0) with (12+16*m)
   by (replace (64*m) with (16*m*4) by lia;rewrite Nat.div_add by lia;change (48/4) with 12;lia).
 replace ((12+16*m)/4-3) with (4*m)
   by (replace (16*m) with (4*m*4) by lia;rewrite Nat.div_add by lia;change (12/4) with 3;lia).
 change (8/4) with 2. change (2/4) with 0. change (63/4) with 15.
 change (15/4) with 3. change (64/4) with 16. change (16/4) with 4.
 repeat split;try exact I;
 repeat match goal with
 | |- context [?x / 2] =>
    let H:=fresh in pose proof (Nat.div_mod x 2 ltac:(lia)) as H;
    pose proof (Nat.mod_upper_bound x 2 ltac:(lia)); let a:=fresh in set (a:=x/2) in *; clearbody a
 end;lia.
Qed.
Lemma rate3 m : (bits3 m+1<=35*Z.of_nat (63-1+extra3 m))%Z.
Proof. unfold bits3,extra3. lia. Qed.
