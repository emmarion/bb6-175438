From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e503_price lin3e503_base lin3e15_psi lin3e28_merge.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition single_land P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in
 r mod 4=3 /\ 9*N.of_nat P+111<=r /\
 (0<=Y<2*4^Z.of_nat (S P))%Z /\ y mod 16=8 /\ solvent y 1 0 (P-1).
Lemma one_price y k :
 okG (above_base y 1 k++[pB]) <-> solvent y 1 0 k.
Proof.
 pose proof (enough_iff y 1 0 k [pB] eq_refl) as E.
 change (Z.of_N 0) with 0%Z in E. rewrite <-E.
 split.
 - intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C). rewrite C. reflexivity.
 - destruct (okGS _) as [[l s]|] eqn:C;[intro;exact (proj1 (okGS_ok _ _ _ C))|discriminate].
Qed.
Lemma one_out y k : okG (above_base y 1 k++[pB]) ->
 okG (above_base y 1 k++[pB;pB]).
Proof.
 intro H. destruct (lin3e28_merge.okGS_complete _ H) as (l & s & C).
 pose proof (follows y 1 k [pB] [pB;pB] ltac:(vm_compute;split;discriminate)) as M.
 rewrite C in M. destruct (okGS (above_base y 1 k++[pB;pB])) as [[a b]|] eqn:D.
 - exact (proj1 (okGS_ok _ _ _ D)).
 - contradiction.
Qed.
Lemma one_split y P : (1<=P)%nat -> y mod 16=8 ->
 lowW y P=above_base y 1 (P-1)++[pB].
Proof.
 intros H R. replace P with (1+(P-1))%nat at 1 by lia.
 rewrite base_split,(lin3r20_jumpc.lowW_mod y 1).
 change (4^N.of_nat 2) with 16. rewrite R. reflexivity.
Qed.
Lemma one_join y P u : (1<=P)%nat -> y mod 4=0 ->
 lowW y P=u++[pB] -> y mod 16=8 /\ u=above_base y 1 (P-1).
Proof.
 intros H M E.
 assert (R:y mod 16=8).
 { pose proof (Tv_lowW y 1) as T.
   change (4^N.of_nat 2) with 16 in T.
   replace P with (P-1+1)%nat in E by lia. rewrite lowW_app in E.
   assert (A:lowW y 1=[pB]).
   { pose proof (f_equal (@length ps) E) as L.
     rewrite !length_app,!lowW_length in L. change (length [pB]) with 1%nat in L.
     assert (D:length u=(P-1)%nat) by lia.
     apply (f_equal (skipn (P-1))) in E.
     rewrite !skipn_app,lowW_length,D,Nat.sub_diag,!skipn_all2 in E
       by (rewrite ?lowW_length;lia).
     rewrite (skipn_all2 (n:=(P-1)%nat) u ltac:(lia)) in E. exact E. }
   rewrite A,M in T. change (Tv [pB]) with 8 in T. lia. }
 split;[exact R|]. rewrite (one_split _ _ H R) in E. symmetry. exact (app_inv_tail _ _ _ E).
Qed.
