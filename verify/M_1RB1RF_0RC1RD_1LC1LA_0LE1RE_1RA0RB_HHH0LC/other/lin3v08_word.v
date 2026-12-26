From L3 Require lin3f14_gap lin3v07_zero.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e35_kap lin3e35_hcr lin3e39_sz lin3e51_wakef lin3e98_real lin3e98_frz0 lin3e126_foldz.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Theorem short_cells ka : 3<=ka -> fzcl (2*PK ka+2)=7*(2*PK ka+2)+10.
Proof.
 intro K. destruct (chP ka K) as (_ & K1 & _). set (p:=2*PK ka+2).
 assert (E:kapG 1 (S p)=(N.of_nat (S p)-1)%N).
 { replace (S p) with (2*PK ka+3) by (unfold p;lia). exact K1. }
 pose proof (LpN_lin p) as D.
 change (kapG 1 (1+p)=(N.of_nat (S p)-1)%N) in E.
 rewrite kapG_split in E by lia.
 change (1+kapG 2 p=N.of_nat (S p)-1)%N in E.
 rewrite LpN_eq in D.
 pose proof (fz_cells p ltac:(lia)) as V. rewrite fzcl_eq. lia.
Qed.
Local Open Scope Z_scope.
Theorem short_word_cost ka :
 (3<=ka)%nat ->
 let p:=(2*PK ka+2)%nat in let XX:=4^Z.of_nat (PK ka)*4^Z.of_nat (PK ka) in
 (N.of_nat (fzcl p)<=?8*LpF (p-1)+4*N.of_nat p+12)%N=true /\
 0<=Z.of_N (bneedG p)<=43*XX /\ Z.of_N (bneedG p) mod 4=0 /\
 0<=Z.of_N (lin3v07_zero.bnE p)<=171*XX /\ Z.of_N (lin3v07_zero.bnE p) mod 4=0.
Proof.
 intros K p XX.
 pose proof (short_cells ka K) as C. fold p in C.
 pose proof (lin3f14_gap.scale_four ka K) as M4.
 assert (Md:exists z,Z.of_nat (PK ka)=4*z).
 { apply Nat.mod_divide in M4;[|lia]. destruct M4 as [z E]. exists (Z.of_nat z). lia. }
 destruct Md as [z Md].
 pose proof (pow4_L (p-1)) as L1. pose proof (pow4_L p) as L2.
 replace (Z.of_nat (S (p-1))) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+2) in L1 by (unfold p;lia).
 replace (Z.of_nat (S p)) with (Z.of_nat (PK ka)+Z.of_nat (PK ka)+3) in L2 by (unfold p;lia).
 rewrite !Z.pow_add_r in L1,L2 by lia. change (4^2) with 16 in L1. change (4^3) with 64 in L2.
 fold XX in L1,L2.
 pose proof (LpN_lin (p-1)) as D1.
 assert (Ep:Z.of_nat p=2*Z.of_nat (PK ka)+2) by (unfold p;lia).
 assert (B1:Z.of_N (bneedG p)=8*Z.of_N (LpN (p-1))+2-3*Z.of_nat p).
 { unfold bneedG. rewrite C,LpF_eq. lia. }
 assert (B2:Z.of_N (lin3v07_zero.bnE p)=8*Z.of_N (LpN p)+2-3*Z.of_nat p).
 { unfold lin3v07_zero.bnE. pose proof (frz_room0 p) as F. rewrite <-fzcl_eq,C in F.
   rewrite LpN_eq. lia. }
 assert (P1:(1<=p)%nat) by (unfold p;lia).
 pose proof (LpN_lin p) as D2.
 split;[apply N.leb_le;rewrite C,LpF_eq;lia|].
 split;[lia|]. split.
 { rewrite B1. replace (8*Z.of_N (LpN (p-1))+2-3*Z.of_nat p) with ((2*Z.of_N (LpN (p-1))-1-6*z)*4) by lia.
   apply Z.mod_mul. lia. }
 split;[lia|].
 rewrite B2. replace (8*Z.of_N (LpN p)+2-3*Z.of_nat p) with ((2*Z.of_N (LpN p)-1-6*z)*4) by lia.
 apply Z.mod_mul. lia.
Qed.
