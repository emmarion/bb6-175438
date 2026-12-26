From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e111_item lin3e130_cy lin3e123_tg lin3e123_chk lin3e395_class lin3e472_room lin3e213_train lin3e458_defs lin3e459_render lin3e459_join lin3e458_shape lin3e457_open lin3e457_read lin3e331_pack lin3e331_read lin3e9_inv lin3b2_rle lin3e92_inv lin3e604_length lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cheap xs := andb (forallb (item_check 262914490%N) xs)
 (Z.leb (weights xs) 1048576).
Definition charge := (1048576*p4 finalQ)%Z.
Local Opaque p4.
Lemma cap_piece p xs its : 5<=N.to_nat p ->
 andb (forallb (item_check p) xs) (Z.leb (weights xs) 1048576)=true ->
 Forall2 inItB its (List.map toIt xs) ->
 (Z.of_nat (ilen its)<=1048576*p4 (N.to_nat p))%Z.
Proof.
 intros L H F. apply Bool.andb_true_iff in H as [T W]. apply Z.leb_le in W.
 pose proof (items_size p xs its L T F). pose proof (four_pos (N.to_nat p)).
 eapply Z.le_trans;[eassumption|]. apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Lemma under_charge xs its : cheap xs=true ->
 Forall2 inItB its (List.map toIt xs) -> (Z.of_nat (ilen its)<=charge)%Z.
Proof.
 exact (cap_piece 262914490%N xs its ltac:(lia)).
Qed.
Lemma small_first : cheap first6=true.
Proof. vm_compute. reflexivity. Qed.
Local Opaque emitted6 entryGap frontGap first6 letters.
Lemma read_price its R :
 at_row6 R=itemsV its (trailR (pending6 entryGap) (den R 0inf)) ->
 (Z.of_nat (ilen its)<=charge)%Z.
Proof.
 intro H. destruct rendered6 as (ks & P & X).
 assert (E:at_row6 R=itemsV (letters ks) (trailR (pending6 entryGap) (den R 0inf))).
 { unfold at_row6. rewrite (read_full 6 7842 4 frontGap _ ltac:(lia) ltac:(unfold expOK;vm_compute;discriminate)).
   exact (pack_ok 6 emitted6 _ _ _ R P). }
 rewrite H in E. unfold pending6 in E.
 apply same_length in E. rewrite E. exact (under_charge _ _ small_first (matches _ _ X)).
Qed.
