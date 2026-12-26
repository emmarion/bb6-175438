From BusyCoq Require BB62 Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3m2_ahalf lin3e233_train lin3e233_end lin3e233_mark lin3e233_middle lin3e247_paid lin3e366_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition final_val q p I b :=
 (-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma room_after q p I b W Z v :
 let f:=sizeD q p in let V:=final_val q p I b in let g:=N.to_nat Z+(b-paid4 p) in
 scales3 q p -> middle q I -> (16*p4 f<=Z.of_nat b)%Z ->
 Rep (after3 q p I (paid4 p)) W Z ->
 data KE [] f V (full KE [] W v g) W v g /\
 (8*p4 f<=base f-V-Z.of_nat (cOv f))%Z.
Proof.
 intros f V g A M H (X & L & _ & E).
 destruct (train3_range q p I A M) as (_ & B & J).
 destruct (end3_price q p A) as (_ & D).
 set (z:=z3 q p) in *.
 change (length W=f) in L.
 change (Eh [] W=(-32*train3 p I-48+128*p4 z-Z.of_nat (paid4 p)+Z.of_N Z)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 assert (F:f=S (S (S z))) by reflexivity.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 pose proof (paid4_eq p) as U.
 assert (R:(p4 f=64*p4 z)%Z) by (rewrite F,!fourS;lia).
 pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 unfold final_val in V. fold z in V.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact L|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
Definition bare f (l:side) a := l {{C}}> [S1] *> [S0]^^(N.to_nat a) *> WOv f *> 0inf.
