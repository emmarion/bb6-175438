From L3 Require lin3b1_jump lin3e0_fastphi lin3e105_skel lin3e123_chk lin3e123_tg lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e714_train lin3e723_intro lin3e724_save lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e20_zone lin3e35_hcr lin3e51_wakef lin3e105_skel lin3e123_chk lin3e123_tg lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_intro lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e724_save lin3e93_sweep.
Local Open Scope Z_scope.
Lemma spare_cost P :
 (128<=P)%nat -> let p:=(2*P+3)%nat in
 p4 p<=Z.of_N (6*LpN p)<=Z.of_N (bneed p) /\
 2*Z.of_N (bneed p)<=p4 (Pnx P).
Proof.
 intros L p.
 rewrite bneed_Z,N2Z.inj_mul,LpF_eq. change (Z.of_N 6) with 6.
 pose proof (pow4_L p) as E. rewrite <-p4_eq,p4S' in E.
 pose proof (big_price p ltac:(unfold p;lia)) as A.
 assert (U:2*(Z.of_nat p+2)<=p4 p).
 { pose proof (pow4_grow p ltac:(unfold p;lia)).
   pose proof (Z.pow_le_mono_r  (Z.of_nat p+2) 1 4 ltac:(lia) ltac:(lia)).
   change (2^43) with 8796093022208 in *. rewrite Z.pow_1_r in *. lia. }
 assert (C:64*p4 p<=p4 (Pnx P)).
 { change 64 with (4^3). rewrite !p4_eq,<-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;unfold Pnx,p;lia. }
 lia.
Qed.
Lemma full_cost P g :
 (128<=P)%nat -> (P mod 4=0)%nat -> priceB P g -> residueB P g=3%nat ->
 let p:=(2*P+3)%nat in
 (bneed p<=g)%N /\ p4 p<=Z.of_N (g-bneed p)<=64*p4 (Pnx P) /\ rN (g-bneed p)%N=3%nat.
Proof.
 intros L D A B p. destruct (spare_cost P L) as [[U V] H]. fold p in U,V,H.
 destruct (cost_frozen P D) as [F T]. unfold priceB in A.
 assert (J:Z.of_N (frozenCost P)<=Z.of_N (bneed p)).
 { unfold frozenCost. fold p. rewrite bneed_Z,bneedV_Z by (unfold p;lia).
   assert (Z0:Z.of_N (LpF (p-1))<=Z.of_N (LpF p)).
   { rewrite !LpF_eq. pose proof (pow4_L (p-1)). pose proof (pow4_L p).
     pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (p-1))) (Z.of_nat (S p)) ltac:(lia) ltac:(lia)). lia. }
   lia. }
 assert (Q:0<p4 p) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 split;[lia|]. split;[lia|].
 assert (I:Z.of_N (bneed p) mod 4=0).
 { rewrite bneed_Z. apply Nat.mod_divide in D;[|lia]. destruct D as [v D].
   unfold p. lia. }
 unfold residueB,rN in *. apply (f_equal Z.of_nat) in B. apply Nat2Z.inj.
 rewrite N_nat_Z,N2Z.inj_mod in B|-*. change (Z.of_N 4) with 4 in B|-*. lia.
Qed.
