From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3b2_rle lin3e111_item lin3e123_tg lin3e123_chk lin3e130_cy lin3e467_exit lin3e469_join lin3e469_plan lin3e338_segment.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma get_two base rest : last_record6 base rest -> SectionR last6 base rest.
Proof.
 intros (R & v & u & src & dst & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H).
 exact H.
Qed.
Definition last_credit rest total :=
 exists base z its, last_record6 base rest /\ word_credit base z /\
 den base 0inf=itemsV its (den rest 0inf) /\
 Forall2 inItB its (map toIt last6) /\ total=(z+Z.of_nat (ilen its))%Z.
