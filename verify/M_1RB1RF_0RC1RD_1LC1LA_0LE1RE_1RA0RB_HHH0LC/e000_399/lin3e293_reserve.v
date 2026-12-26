From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e227_room lin3e279_rows lin3e282_row lin3e38_lvl lin3e41_tow lin3e42_fast lin3e93_sweep.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e41_tow lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e279_rows lin3e20_zone lin3e227_room lin3e282_row lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e34_tr.B0of lin3e35_kap.PK.
Lemma direct_size d p a :
 let P:=dP d in let f:=S (Pnx P) in
 LvD d -> RegA P -> (p4 (p+f)<=Z.of_N (a-2))%Z -> reserve d a.
Proof.
 intros P f D A B. apply large_B0;[exact A| |].
 - destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & U & _). lia.
 - assert (Q:S (S (S (S (S (S (P+P))))))<=p+f) by (unfold f,Pnx;lia).
   pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
   pose proof (four_pos P). fold P. nia.
Qed.
Local Opaque lin3e247_paid.size5 Pnx.
Theorem direct_top d t ka i p a :
 3<=ka -> dP d=PL ka i -> TowD (d::t) ->
 (p4 (p+child_size (d::t))<=Z.of_N (a-2))%Z ->
 top_reserve (d::t) a.
Proof.
 revert d i. induction t as [|e t IH];intros d i K E D B.
 - refine (direct_size d p a (proj1 D) _ B).
   rewrite E. exact (regA_PL ka i K).
 - refine (IH e (S i) K _ (proj2 (proj2 D)) B).
   rewrite (proj1 (proj1 (proj2 D))),E. reflexivity.
Qed.
