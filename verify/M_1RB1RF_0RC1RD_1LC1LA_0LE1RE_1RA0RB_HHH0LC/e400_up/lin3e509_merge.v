From L3 Require lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e115_entry lin3e92_inv lin3e27_merge lin3e35_size lin3e9_unit lin3e9_inv lin3e493_land lin3e28_free lin3e503_direct lin3e506_merge lin3e506_land lin3e508_land lin3e509_window.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem uniform_merge ka i j :
 (20<=ka)%nat -> (2<=j)%nat -> (2*j+8<=i<=12*ka)%nat -> (3*j<=i)%nat ->
 lowerMerge ka i j.
Proof.
 intros B J I L. assert (K:(3<=ka)%nat) by lia.
 set (P:=PK ka). set (t:=remT ka i j).
 destruct (early_data ka i j ltac:(lia) J ltac:(lia)) as (_ & [G _] & _ & A).
 fold P t in G. assert (T:0<=t) by lia.
 assert (HP:(1<=P)%nat) by (unfold P,PK;lia).
 pose proof (proj2 (lower_iff P _ HP) (uniform_lower ka i j B J I L)) as Land.
 destruct (e9_child P HP _ Land) as (Hs & _ & U0 & Hb & _).
 fold t in Hs,U0,Hb. rewrite Z2N.id in U0,Hb by exact T.
 rewrite <-(KR_KU _ HP) in U0.
 set (s:=exS P (Z.to_N t)) in *. set (n:=exN P (Z.to_N t)) in *.
 assert (U:3*Z.of_N s+Z.of_N n=KR P-3*t) by (clear - U0;lia).
 destruct (lower_window ka i j B J I L) as [h Win]. fold P t in Win.
 unfold bandR in A. apply Z.leb_le in A. fold P t in A.
 pose proof (hhbc_K ka K) as Hh. pose proof (D0_K ka K) as ED.
 fold P in Hh,ED.
 assert (S1 : psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 +
    Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P)) < KR P - 4*t).
 { clear - Hh A. lia. }
 assert (S3:0<=2*4^Z.of_nat (S P)-(KR P+Cw (S P) true)+Z.of_N (6*LpN P-6)+4*t<=4^Z.of_nat P)
   by (rewrite ED;clear - T A;lia).
 assert (L6:(6<=6*LpN P-4)%N) by (pose proof (hl_K ka K);unfold P;lia).
 assert (E:Z.of_N (bOf (S P) s)+(6*Z.of_N (LpN P)-4-Z.of_N (6*LpN P-4))=KR P-4*t)
    by (clear - L6 Hb;lia).
 destruct (mergeB_trail true P (ka+4) h s n (KR P) t (t mod mZ h)
   Hs Hb U S1 S3 eq_refl ltac:(rewrite ED;exact Win))
   as (q & rho & m & EM & _).
 rewrite <-Hb in S1.
 apply (proj1 (paid_test P s n (6*LpN P-4) (KR P) t (12*Z.of_nat P+16)
    ltac:(unfold P,PK,P0K;lia) Hs L6 ltac:(symmetry;exact ED) E S1)).
 exists q,rho,m. exact EM.
Qed.
