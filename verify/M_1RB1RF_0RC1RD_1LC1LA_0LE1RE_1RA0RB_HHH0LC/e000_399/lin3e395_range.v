From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e51_sweepv lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e111_item lin3e130_cy lin3e123_tg lin3e123_chk lin3e395_class lin3e395_five lin3e395_pieces lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma combined p xs ss its gs g :
 (64<=N.to_nat p)%nat -> forallb (item_check p) xs=true ->
 forallb (segment_check p) ss=true -> limit xs ss<=65536 ->
 Forall2 inItB its (map toIt xs) -> segsOK gs (map toSeg ss) ->
 Z.of_N g<=2*p4 (N.to_nat p) ->
 Z.of_nat (ilen (its++[XO (OA gs g)]))<=65536*p4 (N.to_nat p).
Proof.
 intros L T U C F S0 G.
 pose proof (items_size p xs its ltac:(lia) T F).
 pose proof (segments_size p ss gs ltac:(lia) U S0).
 pose proof (linear_p4 (N.to_nat p) ltac:(lia)).
 apply Z.le_trans with (limit xs ss*p4 (N.to_nat p));[|apply Z.mul_le_mono_nonneg_r;lia].
 rewrite ilen_app. cbn [ilen ilen1 olen1]. rewrite !Nat2Z.inj_add. unfold limit. nia.
Qed.
