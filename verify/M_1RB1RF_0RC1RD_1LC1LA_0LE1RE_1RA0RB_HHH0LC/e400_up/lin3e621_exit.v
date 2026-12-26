From BusyCoq Require Helper TM.
From L3 Require lin3b2_rle lin3c3_marker lin3e213_train lin3e214_end lin3e216_room lin3e233_mark lin3e233_train lin3e25_body lin3e366_train lin3e401_scale lin3e409_rows lin3e476_step lin3e53_q3 lin3e584_plan lin3e59_chain lin3e605_split lin3e612_all lin3e613_leaf lin3e619_select lin3e620_death lin3e620_drop lin3e620_marker lin3e621_frozen lin3e93_sweep lin3r_round lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3e476_step lin3e233_mark lin3e366_train lin3e401_scale lin3e233_train lin3e584_plan.
Import ListNotations.
From L3 Require Import lin3e409_rows lin3b2_rle lin3c3_marker lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT lin3e525_bridge.freeAt.
From L3 Require Import lin3e59_chain lin3r_round lin3e53_q3 lin3e216_room lin3e612_all lin3e613_leaf lin3e620_drop lin3e620_marker lin3e620_death lin3e621_frozen lin3e25_body lin3w_wipe lin3e213_train lin3e619_select lin3e214_end.
Local Open Scope nat_scope.
Definition exitForm l v r dst :=
 (exists tail, r=mk6 *> tail /\ dst=lin3w_wipe.CHr l [2;v+2] [Tp] tail) \/
 dst=lin3w_wipe.CHr l [] (repeat Tp (S v)) r.
Definition exitBand u e v :=
 (p4 (u+e)<=Z.of_nat v<=512*p4 (u+e))%Z.
Lemma band_limit u e v i j :
 i<=u+e -> u+e<=j ->
 (p4 j<=Z.of_nat v<=512*p4 i)%Z -> exitBand u e v.
Proof.
 intros A B H. pose proof (compare_p4 _ _ A). pose proof (compare_p4 _ _ B).
 unfold exitBand. lia.
Qed.
Lemma band_payment k u v : exitBand u (altitude k 1) v -> boundedPayment k u v.
Proof.
 intros [A B]. split;[exact A|]. rewrite p4plus.
 change (p4 16) with 4294967296%Z. pose proof (four_pos (u+altitude k 1)). lia.
Qed.
Theorem all_payments bare u q e b c l a G :
 let z:=sizeD q (e-2) in let p:=farSize bare u in let r:=snd (exitRear bare u z (b mod 4)) in
 64<=u-2 -> scales3 q (e-2) -> far_scale z p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 fundedDrop q e b (right_at bare u) c l a G ->
 Fin r /\ exists v dst, 1<=v /\ exitBand u z v /\ c -[tm]->+ dst /\ exitForm l v r dst.
Proof.
 intros z p r U Scale Size Top D. unfold r,exitRear.
 destruct (Nat.eqb_spec (b mod 4) (if bare then 0 else 1)) as [Case|Case].
 - destruct (death_token bare u q e b c l a G Scale ltac:(lia) Size Top Case D)
    as (X & Path & Low & L & H).
   split;[apply finite_after|]. exists (X-2). eexists. split;[lia|]. split.
   + fold z p in L,H. pose proof (four_pos (p+S z)).
     apply (band_limit _ _ _ (p+S z) (S (S (p+S z))));try (unfold p,farSize;destruct bare;lia).
     rewrite Nat2Z.inj_sub by lia. lia.
   + split;[exact Path|]. left. eexists. split;[reflexivity|].
     replace (X-2+2) with X by lia. reflexivity.
 - destruct bare.
   + destruct (sized_train u q e b c l a G U Scale Size Top Case D) as (v & [L H] & Path).
     split;[apply lin3e53_q3.Fin_fzV|].
     exists v. eexists. split;[pose proof (four_pos (S (S (paySize u (b mod 4)+z))));fold z in L;lia|].
     split.
     * eapply band_limit;[| |exact (conj L H)];unfold paySize;destruct (Nat.eqb (b mod 4) 1);unfold z;lia.
     * split;[exact Path|]. right. reflexivity.
   + destruct (capped_marker u q e b c l a G Scale ltac:(lia) Size Top Case D)
       as (v & Path & Low & L & H).
     split;[apply lin3e59_chain.Fin_fzB;exists (@nil run);reflexivity|].
     exists v. eexists. split;[exact Low|]. split.
     * fold z p in L,H. pose proof (four_pos (p+S z)).
       apply (band_limit _ _ _ (p+S z) (S (p+S z)));try (unfold p,farSize;lia). lia.
     * split;[exact Path|]. right. reflexivity.
Qed.
