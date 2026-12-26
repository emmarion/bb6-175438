From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_pure lin3e302_positive lin3e302_rise lin3e305_poly.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mu_growth l n : 2<=l ->
 muL l^Z.of_nat n<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intro L. rewrite Z.pow_mul_r,<-Z.pow_mul_l by lia.
 apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma prev_marker l n : 2<=l -> (0<n)%nat ->
 muL l^Z.of_nat (n-1)*l<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intros L K. eapply Z.le_trans;[|apply mu_growth;assumption].
 replace (muL l^Z.of_nat n) with (muL l^Z.of_nat (n-1)*muL l).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg|];unfold muL;lia.
 - replace (Z.of_nat n) with (Z.succ (Z.of_nat (n-1))) by lia.
   rewrite Z.pow_succ_r by lia. ring.
Qed.
Local Opaque factor lamNext.
Lemma weight_bound P l n V :
 2<=l -> (0<n)%nat -> 0<=V ->
 let x:=4^Z.of_nat P in let L:=lamNext l in
 upward P l n V*l<=2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V.
Proof.
 intros H N U x L. pose proof (lamNext_ge l H) as A. fold L in A.
 assert (Q:0<L*l^Z.of_nat n) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ Q)).
 rewrite Z.mul_assoc.
 assert (F:L*l^Z.of_nat n*upward P l n V<=factor P l*muL l^Z.of_nat (n-1)*V).
 { unfold upward. apply Z.mul_div_le;exact Q. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[lia|exact F]|].
 replace (factor P l*muL l^Z.of_nat (n-1)*V*l) with
   (factor P l*(muL l^Z.of_nat (n-1)*l)*V) by ring.
 replace (L*l^Z.of_nat n*(2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V)) with
   (2^30*x^3*l^3*L^2*(2^(2*Z.of_nat n)*l^Z.of_nat n)*V) by ring.
 apply Z.mul_le_mono_nonneg_r;[assumption|]. apply Z.mul_le_mono_nonneg.
 - pose proof (factor_pos P l H);lia.
 - exact (factor_bound P l H).
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;unfold muL|];lia.
 - exact (prev_marker l n H N).
Qed.
