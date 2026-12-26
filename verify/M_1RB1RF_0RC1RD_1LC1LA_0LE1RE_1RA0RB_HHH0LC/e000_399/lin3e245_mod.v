From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e35_wok lin3e37_winc.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma front_mod ka b c d :
 (3<=ka)%nat ->
 b mod mZ (ka+7)=c3h ka -> c mod mZ (ka+7)=c3h ka ->
 hitY (front3 ka) b c d mod mZ (ka+7)=
 (-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7).
Proof.
 intros K B C. set (m:=mZ (ka+7)) in *.
 pose proof (P_ka ka K) as P. assert (H:0<m) by apply mZ_pos.
 destruct (pow_divide ka K 4 (Z.of_nat (S (ka+7))) (Z.of_nat (front3 ka))
   ltac:(unfold front3,upperP,Pnx;lia)) as (u & E).
 change (4^Z.of_nat (front3 ka)=u*m) in E.
 pose proof (Z.div_mod b m ltac:(lia)) as J.
 pose proof (Z.div_mod c m ltac:(lia)) as L. rewrite B in J. rewrite C in L.
 unfold hitY. rewrite E.
 replace (u*m*(32+128*(d-b))-15*Z.of_nat (front3 ka)-26-b-4*c) with
  (-15*Z.of_nat (front3 ka)-26-5*c3h ka+
    (u*(32+128*(d-b))-b/m-4*(c/m))*m) by nia.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
