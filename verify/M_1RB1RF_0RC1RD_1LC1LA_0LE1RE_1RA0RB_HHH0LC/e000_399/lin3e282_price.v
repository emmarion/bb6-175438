From BusyCoq Require BB62 Helper Individual62.
From L3 Require lin3b2_rle lin3e20_asc lin3e213_contact lin3e230_cost lin3e233_middle lin3e247_paid lin3e247_value lin3e249_fall lin3e249_guard lin3e249_room lin3e250_token lin3e279_rows lin3e279_suffix lin3e41_tow lin3e93_sweep lin3e9_inv lin3m2_ahalf lin3r_round.
From L3 Require Import lin3e233_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e213_contact lin3e247_paid lin3e249_guard lin3e249_room lin3e249_fall lin3e247_value lin3e41_tow lin3e279_suffix lin3e230_cost.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_asc lin3e9_inv lin3e279_rows lin3e250_token lin3m2_ahalf lin3e93_sweep.
Local Open Scope nat_scope.
Lemma frozen_prefix f i j :
 [S0]^^i *> WOv f *> 0inf=[S0]^^j *> WOv f *> 0inf -> i=j.
Proof.
 revert j. induction i as [|i IH];intros [|j] H.
 - reflexivity.
 - discriminate H.
 - discriminate H.
 - injection H as T. f_equal. exact (IH j T).
Qed.
Lemma walk_unique l l' xs a a' R f :
 WOv f *> 0inf=den R 0inf ->
 overflow5 l f a=Walk l' xs a' R -> a=a'.
Proof.
 intros E H. unfold overflow5,Walk in H. rewrite <-E in H.
 injection H as H1 H2. apply N2Nat.inj.
 exact (frozen_prefix f _ _ H2).
Qed.
Local Opaque lin3e34_tr.B0of lin3e9_unit.KR thirdGap lin3e258_forecast.forecast token5 final5 overflow5 size5.
Theorem sent_price ds ss r s m l p b v dst :
 let q:=child_size ds in let f:=size5 q p in
 train_room q p b v -> sent_rows ds ss r s m l p b v dst ->
 exists L a, dst=overflow5 L (final5 (v+f)) a /\ (p4 (v+f)<=Z.of_N (a-2))%Z.
Proof.
 revert ss r s m l. induction ds as [|d t IH];intros ss r s m l q f H T;[contradiction|].
 destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
 destruct T as (Bs & u & n & _ & _ & _ & T).
 destruct t as [|e t].
 - destruct T as (_ & _ & M & W & Z & w & X & _ & _ & _ & _ & a & _ & U & E).
   exists (ls l (btoks Bs)),a. split;[exact E|].
   destruct H as (D & H & _ & B). set (I:=atOdd q u (Z.to_N (thirdGap (dP d) gf))) in *.
   assert (J:within5 f (value f (debt5 q p I b))).
   { unfold value,debt5. fold f. rewrite Z.sub_add. exact (signal_band q p I b D M B). }
   exact (token5_large f v _ _ a H J U).
 - exact (IH _ _ _ _ _ H T).
Qed.
