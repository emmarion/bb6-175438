From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e472_room lin3e698_second lin3e724_law lin3e725_space lin3e727_after lin3e728_ends.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay lin3e668_law.finalCall.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e221_loop lin3e724_law.
Local Open Scope nat_scope.
Local Opaque twoSize.
From L3 Require Import lin3e725_space.
Local Open Scope nat_scope.
Local Opaque lin3e716_iter.rearAfter.
From L3 Require Import lin3e472_room lin3e698_second lin3e727_after lin3e728_ends.
Local Open Scope nat_scope.
Lemma two_swept_size : Z.of_nat (afterTwo 3 3484 3391)=555956617%Z.
Proof.
 unfold afterTwo,secondTurns. change (level 3) with 7.
 rewrite (proj1 second_seven),final_call_seven.
 change (S (844-840)) with 5. change (840/2) with 420.
 unfold upperP,Pnx,PK. pose proof size_second_seven. pose proof seven_level. lia.
Qed.
