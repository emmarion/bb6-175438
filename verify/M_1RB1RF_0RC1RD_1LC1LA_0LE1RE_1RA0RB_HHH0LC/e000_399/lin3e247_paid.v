From BusyCoq Require BB62 Helper TM.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e221_loop lin3e233_mark lin3e233_train lin3e233_middle lin3e243_rear lin3e245_fire lin3e197_span.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e246_phase lin3e246_stop lin3e247_train lin3e82_tok lin3e247_move lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition paid4 p:=Z.to_nat (p4 p).
Lemma paid4_eq p : Z.of_nat (paid4 p)=p4 p.
Proof. unfold paid4. rewrite Z2Nat.id;[reflexivity|pose proof (four_pos p);lia]. Qed.
Definition rest5 p b r := [S0]^^(b-paid4 p) *> r.
Theorem sweep_paid4 n N k i t m l r a w b tail c :
 let ka:=level n in let q:=fourthSize ka in let p:=span4 n in
 (p4 p<=Z.of_nat b)%Z ->
 FourthState ka N k i t m l r a w (stoppedOdd q (lin3e243_rear.far3 n b tail) c) ->
 exists dst, c -[tm]->* dst /\
 FourthState ka N k i t m l r a w (swept4 q p (paid4 p) (rest5 p b tail) dst).
Proof.
 intros ka q p H.
 replace (lin3e243_rear.far3 n b tail) with
   (lin3e243_rear.far3 n (paid4 p) (rest5 p b tail)).
 - exact (sweep4 n N k i t m l r a w _ _ c (Z.eq_le_incl _ _ (eq_sym (paid4_eq p)))).
 - unfold lin3e243_rear.far3,lin3e197_span.behind,rest5. rewrite <-zsplit.
   replace (paid4 p+(b-paid4 p)) with b by (pose proof (paid4_eq p);lia). reflexivity.
Qed.
Definition size5 q p:=3+z3 q p.
Definition signal5 q p I b:=(-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b)%Z.
Lemma signal_band q p I b :
 let f:=size5 q p in let V:=signal5 q p I b in
 scales3 q p -> lin3e233_middle.middle q I -> (Z.of_nat b<=p4 (z3 q p))%Z ->
 (p4 f<=3*V /\ 16*V<=31*p4 f)%Z.
Proof.
 intros f V A M H.
 destruct (train3_range q p I A M) as (_ & B & J).
 set (z:=z3 q p) in *.
 assert (K:5<=z) by (unfold z,z3;destruct A;lia).
 pose proof (lin3e38_lvk.p4_lin z K) as T. rewrite <-p4_eq in T.
 assert (R:(p4 f=64*p4 z)%Z) by (change (p4 (S (S (S z)))=64*p4 z)%Z;rewrite !fourS;lia).
 unfold signal5 in V. fold z in V. lia.
Qed.
