From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone lin3e35_kap lin3e359_end lin3e359_scale lin3e209_supply lin3e236_deposit lin3e238_cross.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma even_size ka : Z.of_nat (even4 ka)=(64*Z.of_nat (P0K ka)+148)%Z.
Proof. unfold even4,front3,upperP,Pnx,PK. lia. Qed.
Lemma opening_sizes :
 Z.of_nat (even4 5)=502356%Z /\ Z.of_nat (even4 6)=2009684%Z.
Proof.
 rewrite !even_size. split.
 - rewrite P0K_5. vm_compute. reflexivity.
 - pose proof scale_six as H. unfold next_size,end_size,tsize in H. lia.
Qed.
