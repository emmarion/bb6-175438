From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e233_mark lin3e292_room lin3e619_width lin3e605_split lin3e605_dispatch lin3e584_plan.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextChild k := S (Pnx (PL k 5)).
Definition rearWidth bare j e := S (farSize bare j+S e).
Local Opaque altitude P0K.
Lemma ratio_again k :
 100*P0K k+100<=altitude k 1.
Proof.
 pose proof (headroom k) as E. cbn [PL] in E. unfold Pnx,PK in E. lia.
Qed.
Theorem rear_band k bare j gd :
 let h:=rearWidth bare j (altitude k 1) in let c:=nextChild k in
 inRange k bare j gd ->
 scales3 c (h-2) /\ separation c (h-1) /\ separation c (h-2) /\ separation c h.
Proof.
 intros h c (_ & _ & A & B & D). pose proof (ratio_again k).
 pose proof (headroom k). unfold c,h,nextChild,rearWidth,Pnx,scales3,separation. lia.
Qed.
