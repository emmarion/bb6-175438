From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e213_contact lin3e249_end lin3m2_ahalf lin3e190_merge lin3e38_lvk lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition blank5 z := Z.to_nat (p4 z).
Definition extra5 z := 64*blank5 z.
Definition final5 z := 2+z.
Definition net5 z J := (endV5 z J-65*p4 z)%Z.
Lemma blank5_eq z : Z.of_nat (blank5 z)=p4 z.
Proof. unfold blank5. pose proof (four_pos z). lia. Qed.
Lemma room5 z J W G v :
 let f:=final5 z in let V:=net5 z J in let g:=N.to_nat G+extra5 z in
 10<=z -> (p4 z<=32*J /\ 2*J<=7*p4 z)%Z ->
 Rep (out5 z J (blank5 z)) W G ->
 data KE [] f V (full KE [] W v g) W v g /\
 (V+Z.of_nat (cOv f)<=base f)%Z.
Proof.
 intros f V g K (L & U) (X & A & _ & E).
 change (length W=f) in A.
 change (Eh [] W=(endV5 z J-Z.of_nat (blank5 z)+Z.of_N G)%Z) in E.
 unfold Eh in E. change (hv []) with 0%Z in E. rewrite Z.mul_0_l,Z.sub_0_r in E.
 pose proof (lin3e38_lvk.p4_lin z ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (blank5_eq z). pose proof (base_range f) as C. pose proof (proj1 (cOv_spec f)) as O.
 assert (F:f=2+z) by reflexivity.
 unfold net5 in V. unfold endV5 in V,E. unfold extra5 in g.
 split.
 - split;[exact X|]. split;[reflexivity|]. split;[exact A|].
   split;[unfold room,g;lia|]. split;[unfold g,V;lia|reflexivity].
 - unfold V. lia.
Qed.
