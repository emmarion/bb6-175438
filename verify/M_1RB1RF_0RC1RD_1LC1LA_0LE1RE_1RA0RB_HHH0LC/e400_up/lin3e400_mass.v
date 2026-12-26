From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3r20_round lin3e190_merge lin3e191_boundary lin3e194_cut lin3e399_vo lin3e399_stop lin3e399_mod lin3e400_high lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e213_train lin3e203_ret lin3e394_guard lin3e394_odd lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition high_contact q e b r dst :=
 let p:=e-2 in let z:=sizeD q p in let F:=FVO z in
 exists I j l,
 let U:=vOffset z (valueD p I-Z.of_nat b) in
 let s:=stopAt F U in let h:=b mod 4 in
 let B:=j+trainMass (S (S p))+14+b in
 lin3e233_middle.middle q I /\
 (LpN z+1<s<=maxSN F /\ hdF F s=0 /\ 1<=rrF F s<LpN z)%N /\
 cutoff F s h U /\ usedFN F s 1=4%N /\
 dst=scene F s l (B-(cellsFN F s+h)) h r.
Theorem cross_contact q e b r src left a m G :
 scales3 q (e-2) ->
 (power e<=Z.of_nat b<=p4 (z3 q (e-2)))%Z ->
 after_db q e b r src left a m G ->
 exists dst, src -[tm]->* dst /\ high_contact q e b r dst.
Proof.
 intros Scale (Fund & Top) (X & _ & Mid & Before).
 destruct Before as (W & n & g & RepW & Eq & Room & (Lo & Hi) & Bal).
 set (p:=e-2) in *. set (z:=sizeD q p) in *.
 set (I:=atOdd q a G) in *.
 pose proof (large_offset _ _ _ _ Scale Mid Top) as Big.
 fold z in Big.
 assert (A:1<=z) by (unfold z,sizeD;lia).
 set (B:=full KV [0] W n g).
 assert (D:data KV [0] z (valueD p I-Z.of_nat b)%Z B W n g).
 { destruct (drop_guard q e b g _ Scale Fund Room Lo) as (Linear & Sum & _).
   fold p z in Linear,Sum.
   destruct RepW as (Ne & Len & Head & Val).
   unfold Eh in Val. cbn [hv] in Val.
   split;[exact Ne|]. split;[exact Head|]. split;[exact Len|].
   unfold room. rewrite Len. split;[split;lia|split;[lia|reflexivity]]. }
 destruct (positive_V z (valueD p I-Z.of_nat b)%Z _ W n g left r A ltac:(clear - Big;lia) D)
    as (dst & Run & Stop).
 pose proof (head_zero _ _ _ _ _ _ Big Stop) as (J & Head & Rho).
 pose proof (contact_residue _ _ _ _ _ _ _ _ A Stop) as Res.
 destruct Stop as (Cut & (_ & Max) & _ & Cost & _ & Hit).
 rewrite Res in Hit,Cut.
 exists dst. split;[rewrite Eq;exact Run|].
 match type of Bal with (_=Z.of_nat (?j+trainMass _+14)+_)%Z =>
  exists I,j,left end.
 split;[exact Mid|]. split;[exact (conj (conj J Max) (conj Head Rho))|].
 split;[exact Cut|]. split;[exact Cost|].
 rewrite Hit. unfold B,full. fold p z I. f_equal. f_equal. clear - Bal. lia.
Qed.
