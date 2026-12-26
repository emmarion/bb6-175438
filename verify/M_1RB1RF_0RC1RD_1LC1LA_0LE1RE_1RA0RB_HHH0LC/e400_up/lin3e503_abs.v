From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3r20_round lin3r20_jumpc lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e17_abs lin3e503_price.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition inside P (T:Z) :=
 (0<=T)%Z /\ Z.to_N T mod 4=0 /\ Z.to_N T<4^N.of_nat (S P).
Definition normal P T := inside P T /\ solvent (Z.to_N T) 0 0 P.
Definition alternate P T :=
 let U:=(T+4)%Z in inside P U /\ Z.to_N U mod 64=32 /\ solvent (Z.to_N U) 2 8 (P-2).
Lemma inside_test P T : tchk P T=true <-> inside P T.
Proof. unfold tchk,inside. rewrite !andb_true_iff,Z.leb_le,N.eqb_eq,N.ltb_lt. tauto. Qed.
Lemma normal_test P T :
 (tchk P T && isS (okGS (lowW (Z.to_N T) P))=true <-> normal P T).
Proof.
 unfold normal. rewrite andb_true_iff,inside_test.
 replace (lowW (Z.to_N T) P) with (above_base (Z.to_N T) 0 P++[]) by (symmetry;apply (base_split _ 0 P)).
 rewrite (enough_iff _ 0 0 P [] eq_refl). reflexivity.
Qed.
Lemma last_two y : y mod 4=0 -> (lowW y 2=[pB;pD] <-> y mod 64=32).
Proof.
 intro F. split.
 - intro H. pose proof (Tv_lowW y 2) as T. rewrite H,F,N.add_0_r in T. exact (eq_sym T).
 - intro H. rewrite lowW_mod. change (4^N.of_nat 3) with 64. rewrite H. reflexivity.
Qed.
Lemma low_two y : exists a b, lowW y 2=[a;b].
Proof. eexists. eexists. reflexivity. Qed.
Lemma alt_test P T : (2<=P)%nat ->
 let u:=lowW (Z.to_N (T+4)) P in
 (tchk P (T+4) && isDb (lastP u) && isBb (lastP (removelast u)) &&
    isS (okGS (removelast (removelast u)++[pB;pDp]))=true <-> alternate P T).
Proof.
 intros H u. unfold alternate,u. rewrite !andb_true_iff,inside_test.
 set (y:=Z.to_N (T+4)). destruct (low_two y) as (a & b & E).
 replace (lowW y P) with (lowW y (2+(P-2))) by (f_equal;lia).
 rewrite base_split,E. set (v:=above_base y 2 (P-2)).
 replace (v++[a;b]) with ((v++[a])++[b]) by (rewrite <-app_assoc;reflexivity).
 rewrite !lastP_app,!removelast_last,lastP_app.
 unfold v. rewrite (enough_iff _ 2 8 _ [pB;pDp] eq_refl).
 assert (D:isDb b=true /\ isBb a=true <-> [a;b]=[pB;pD]).
 { destruct a,b;cbn;intuition congruence. }
 split.
 - intros (((A & B) & C) & F). split;[exact A|]. split;[|exact F].
   apply (proj1 (last_two y (proj1 (proj2 A)))). rewrite E. apply D. auto.
 - intros (A & B & F). apply (proj2 (last_two y (proj1 (proj2 A)))) in B.
   rewrite E in B. apply D in B. tauto.
Qed.
Theorem absorb_exact P T : (2<=P)%nat ->
 ((exists w,landF P T=Some w) <-> normal P T \/ alternate P T).
Proof.
 intro H. rewrite <-(normal_test P T),<-(alt_test P T H). cbv zeta.
 unfold landF. rewrite !lowW_fast. cbv zeta.
 destruct (_ && _)%bool;[split;[auto|intro;eexists;reflexivity]|].
 destruct (_ && _)%bool;[split;[auto|intro;eexists;reflexivity]|].
 split;[intros [w E]|intros [E|E]];discriminate.
Qed.
