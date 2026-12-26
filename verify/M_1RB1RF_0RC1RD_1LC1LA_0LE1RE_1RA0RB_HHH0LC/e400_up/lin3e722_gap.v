From L3 Require lin3e20_zone lin3e27_merge lin3e42_fast lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque p4.
Lemma paid_band A L p O b c :
 1000000<=A -> 3*L=4*A-1 -> 0<=p -> 12*p+4<=4*A ->
 128*(A*A)<=O<=1024*(A*A) ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A ->
 let g:=(128*A+1)*b+O in
 0<=g /\ A<=g-4+4*c-(24*L-9*p-4)-(8*L-3*p-4)<=2048*(A*A).
Proof.
 intros B E F H L0 J M N C g.
 assert (0<=A*b) by nia. assert (4*(A*b)<=A*A) by nia.
 assert (1000000*A<=A*A) by nia. unfold g. split;lia.
Qed.
Lemma og_digit P : RegA P -> (P mod 4=0)%nat ->
 OGc (S P) (KR P) true mod 4=2.
Proof.
 intros R D. rewrite <-(OGf_eq P R). unfold OGf,PEf.
 apply Nat.mod_divide in D;[|lia]. destruct D as [z ->]. lia.
Qed.
Lemma paid_space P : (128<=P)%nat ->
 2048*(p4 P*p4 P)<=p4 (Pnx P).
Proof.
 intro L. rewrite !p4_eq. change 2048 with (2*4^5).
 rewrite <-Z.mul_assoc, <-!Z.pow_add_r by lia.
 assert (A:0<=4^(5+(Z.of_nat P+Z.of_nat P))) by (apply Z.pow_nonneg;lia).
 assert (4^(5+(Z.of_nat P+Z.of_nat P)+1)<=4^Z.of_nat (Pnx P)) by
   (apply Z.pow_le_mono_r;unfold Pnx;lia).
 rewrite Z.pow_add_r in H by lia. lia.
Qed.
