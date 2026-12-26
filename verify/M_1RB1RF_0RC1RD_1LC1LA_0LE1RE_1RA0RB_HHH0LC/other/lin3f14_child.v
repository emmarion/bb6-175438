From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e213_pair lin3f10_guard lin3e714_reserve lin3e213_train lin3e216_room lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lift_ok r a w : rOK r -> a+34<=w -> (r*(r+1)*(256*p4 a)<=2*p4 w)%Z.
Proof.
 intros R H. pose proof (compare_p4 (a+34) w H) as C. rewrite p4_addZ in C.
 pose proof (four_pos a) as A. unfold rOK in R.
 assert (E:p4 34=295147905179352825856%Z) by (vm_compute;reflexivity). rewrite E in C.
 assert (B:(r*(r+1)<=1073741824*1073741825)%Z) by nia. nia.
Qed.
Definition deadM r k (b:bool) q :=
 if b then margin r (p4 (sizeM k)) KE 0 q 3 else margin r (p4 (sizeM k)) KV 0 q 3.
