From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e626_leaf lin3e213_train lin3e277_rows lin3e279_rows lin3e292_choose lin3e293_unwind lin3e422_light lin3e624_vsend lin3e625_rows lin3e628_bound lin3e628_space.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wide_receipt_limits ds ss r s n l R c p :
 let q:=child_size ds in let I:=leafReading ds ss r in let o:=parity I in
 wide_separation q p -> light_rows ds ss r -> stopped_rows ds ss r s n l R c ->
 fst (receipt ds ss r p)=o /\ fst (Vreceipt ds ss r p)=o /\
 (Z.of_N (snd (receipt ds ss r p)-2)<=8192*p4 (p+q))%Z /\
 (Z.of_N (snd (Vreceipt ds ss r p)-2)<=8192*p4 (p+q))%Z.
Proof.
 intros q I o A L T.
 destruct (leaf_receipts _ _ _ _ _ _ _ _ p L T) as (B & M & H & E & F).
 rewrite E,F. cbn [fst snd]. fold q I o.
 split;[reflexivity|]. split;[reflexivity|].
 pose proof (wide_B_cap o q p I B A M H).
 pose proof (wide_V_cap o q p I B A M H).
 pose proof (four_pos (p+q)). unfold vReturn. fold o. lia.
Qed.
