From L3 Require lin3e0_fastphi.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e216_room lin3e233_middle lin3e233_word lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition scales3 (q p:nat) := (10<=p /\ p+4<=q<=2*p)%nat.
Definition firstValue I p :=
 4*I+(if Nat.even (bres I) then 4 else 28)-(2*p4 (S (S p))-2).
Lemma spread3 q p : scales3 q p ->
 100*Z.of_nat p<=p4 p /\ 100*Z.of_nat q<=p4 q /\ 256*p4 p<=p4 q.
Proof.
 intros (H & E).
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as J.
 rewrite !fourS in J. split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|].
 split;[rewrite p4_eq;apply lin3e38_lvk.p4_lin;lia|lia].
Qed.
Lemma mark3 q p I :
 scales3 q p -> middle q I ->
 vmk (firstOdd q I) (6*lin3e0_fastphi.LpF (S p))=Some (firstOdd (S q) (firstValue I p)).
Proof.
 intros H (A & B).
 destruct (spread3 _ _ H) as (P & Q & U). destruct H as (H & J).
 destruct (bres_spec I) as (a & _ & R).
 set (L:=lval [0%nat] q I).
 assert (W:I<=L<=I+3) by (unfold L,lval;change (hv [0%nat]) with 0;lia).
 set (G:=2*p4 (S (S p))-2).
 assert (Y:48*Z.of_nat q+40<=G) by (unfold G;rewrite !fourS;lia).
 assert (E:Z.of_N (6*lin3e0_fastphi.LpF (S p))=G) by (unfold G;rewrite p4_eq;apply sixLz).
 assert (V: L+8<=p4 (S q)) by (rewrite fourS;lia).
 unfold firstOdd,vmk,firstValue. cbv zeta. fold L G. rewrite E.
 destruct (bres I) as [|[|[|[|b]]]];try lia.
 all: repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end; reflexivity.
Qed.
Lemma mark3_result q p I : scales3 q p -> middle q I ->
 bres (firstValue I p)=2%nat /\ p4 q<=firstValue I p /\ firstValue I p<=9*p4 q.
Proof.
 intros H (A & B). destruct (spread3 _ _ H) as (P & Q & U).
 unfold firstValue. split.
 - apply bres2. rewrite !fourS.
   destruct (Nat.even (bres I)).
   + replace (- (4*I+4-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-2)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
   + replace (- (4*I+28-(2*(4*(4*p4 p))-2))) with (2+(8*p4 p-I-8)*4) by ring.
     rewrite Z_mod_plus_full. reflexivity.
 - destruct H as (H & J). rewrite !fourS. destruct (Nat.even (bres I));lia.
Qed.
