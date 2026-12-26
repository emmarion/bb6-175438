From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e550_first lin3e626_clock lin3e635_stream lin3e637_depth.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e639_limit lin3e617_path.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma scale_clock ds z j :
 length ds=S (S (S z)) ->
 (Z.of_nat (clockAt ds j)+3=64*4^Z.of_nat z*(Z.of_nat j+3))%Z.
Proof.
 intro L. pose proof (f_equal Z.of_nat (caller_clock ds j)) as H.
 rewrite L,!Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in H.
 change (Z.of_nat 4) with 4%Z in H. change (Z.of_nat 3) with 3%Z in H.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in H by lia. nia.
Qed.
Lemma window_upper k z a D x m :
 k=z+a+7 -> length D=S (S (S z)) -> firstPrice k x -> clockAt D m<=x ->
 match a with 0=>m<11 | S b=>m<parent_age 3 (horizon b 11) end.
Proof.
 intros K L X C.
 assert (E:(4^Z.of_nat k=4^Z.of_nat z*4^Z.of_nat a*16384)%Z).
 { rewrite K,!Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
 assert (P:(1<=4^Z.of_nat z)%Z) by (apply (Z.pow_le_mono_r 4 0);lia).
 pose proof (scale_clock D z m L) as B.
 assert (U:(Z.of_nat (clockAt D m)+3<864*4^Z.of_nat z*4^Z.of_nat a)%Z).
 { apply Z.nle_gt. intro H.
   exact (Nat.lt_irrefl x (Nat.lt_le_trans _ _ _ (refuse_age k x (clockAt D m)
     ltac:(lia) X ltac:(nia)) C)). }
 destruct a as [|b].
 - change (4^Z.of_nat 0)%Z with 1%Z in U. nia.
 - pose proof (f_equal Z.of_nat (horizon_exact b 11)) as T.
   rewrite !Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_pow,Nat2Z.inj_add in T.
   change (Z.of_nat 4) with 4%Z in T. change (Z.of_nat 11) with 11%Z in T.
   change (Z.of_nat 3) with 3%Z in T.
   assert (R:(1<=4^Z.of_nat b)%Z) by (apply (Z.pow_le_mono_r 4 0);lia).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in U by lia.
   unfold parent_age. nia.
Qed.
