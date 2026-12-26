From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e221_loop lin3e224_guard lin3e224_cross lin3e225_short lin3e225_born lin3d0_closure lin3e225_resume lin3e225_path lin3e225_five lin3e218_return lin3e354_rear lin3e353_low lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem opening_sum n a d y v g h D A t c W r u b :
 let ka:=level n in let p:=childP n in let B:=upperMass ka d y in
 let G:=backGap n a v g h in
 low_res ka -> upperOK ka d -> (196*p4 (depth n)<=Z.of_nat G)%Z ->
 collisionData (qHigh ka) D B p A t c ->
 Z.of_nat r=(Z.of_nat G-chargeChild p c)%Z ->
 3+t+rl (enc (2::dg W))=B+6 ->
 ((Z.of_nat u+Z.of_nat b) mod 4=(Z.of_nat (3+t+rl (enc (2%nat::dg W)))+Z.of_nat r) mod 4)%Z ->
 ((Z.of_nat u+Z.of_nat b) mod 4=(Z.of_nat y+Z.of_nat h) mod 4)%Z.
Proof.
 intros ka p B G Res OK High (_ & _ & _ & _ & _ & Born & _) Fee Width Sum.
 pose proof (incoming_mod ka d y ltac:(unfold ka,level;lia) Res OK) as Mass. fold B in Mass.
 assert (Pos:0<G) by (pose proof (four_pos (depth n));lia).
 pose proof (after_fee (depth n) (outputV n a v g) h c r Born Pos Fee) as Gap.
 rewrite Width in Sum. clear - Sum Mass Gap. lia.
Qed.
