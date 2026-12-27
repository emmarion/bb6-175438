(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e229_to_e302_slope e252_to_e391_range e290_to_e549_weight e30_to_e40_chk e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e305_room.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e39_inst lin3e39_sz lin3e41_fin lin3e42_fast lin3e238_formula lin3e213_train lin3e40_w4
 lin3e304_many lin3e93_sweep.
Lemma cost_all P :
 RegA P -> 4+CONL P=18*Z.of_nat P+17-64*4^Z.of_nat P.
Proof.
 intros (R & S0a & T). pose proof (CON_R P R S0a T) as C.
 assert (D:4^Z.of_nat (S (2*P+4))=4*4^Z.of_nat (S (2*P+3))).
 { replace (2*P+4)%nat with (S (2*P+3)) by lia. rewrite <- !p4_eq. apply fourS. }
 rewrite D in C. rewrite <- (p4_eq (S P)), fourS, p4_eq in C. lia.
Qed.
Lemma wide_size P : RegSz P -> 2*(12*Z.of_nat P+16)<=4^Z.of_nat P.
Proof.
 intros [H _]. assert (F:forall n, (4<=n)%nat -> 2*(12*Z.of_nat n+16)<=4^Z.of_nat n).
 { intros n L. induction L.
   - change (2*(12*4+16)<=256). lia.
   - rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 apply F. lia.
Qed.
Local Opaque kap2K kapLv CONL PL lamT.
Lemma kap_all ka i : (3<=ka)%nat -> 0<=kapT ka i.
Proof.
 intro K. induction i as [|i IH].
 - change (0<=kap2K ka). pose proof (kap_positive ka K). lia.
 - rewrite kapT_S. set (P:=PL ka (S i)). set (l:=lamT i).
   pose proof (regA_PL ka (S i) K) as R. fold P in R.
   pose proof (cost_all P R). pose proof (wide_size P (proj1 R)).
   pose proof (kapLv_form l (kapT ka i) P 0) as B.
   assert (L:2<=l) by apply lamT_ge.
   rewrite Z.mul_0_r,Z.add_0_r in B. rewrite B.
   apply Z.mul_nonneg_nonneg.
   + unfold muL. apply Z.mul_nonneg_nonneg;nia.
   + assert (0-4-CONL P>=0) by lia. nia.
Qed.
Definition row_scale ka i := lamT i * 4^Z.of_nat (PL ka (S i)).
Theorem threshold_room ka i : (3<=ka)%nat -> row_scale ka i < 16*threshold ka i.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka (S i) K))) as R.
 pose proof (kap_all ka i K) as C. pose proof (lamT_ge i) as L.
 unfold row_scale,threshold,vL.
 set (x:=4^_) in *. set (y:=12*_+16) in *.
 assert (B:x<8*((x-y)/4+1)) by lia.
 assert (0<=x) by lia. nia.
Qed.
End lin3e305_room.

Module lin3e311_small.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e305_weight lin3e302_test.
Local Opaque lamT row_scale threshold.
Theorem price_small ka i n a V E b :
 (3<=ka)%nat -> 0<=V -> 0<=b -> lamT i <= 2^b ->
 4+2*Z.of_nat n+b*Z.of_nat a<=E ->
 2^E*V<=row_scale ka i ->
 fits_weight (lamT i) (threshold ka i) V n a.
Proof.
 intros K H B D U W. pose proof (threshold_room ka i K) as T.
 pose proof (lamT_ge i) as L. set (l:=lamT i) in *.
 set (p:=2*Z.of_nat n) in *. set (q:=b*Z.of_nat a) in *.
 assert (P:0<=p) by (unfold p;lia). assert (Q:0<=q) by (unfold q;nia).
 assert (Y:2^p*2^q*V<threshold ka i).
 { assert (G:2^4*(2^p*2^q*V)<=row_scale ka i).
   { rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia.
     eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact H|apply Z.pow_le_mono_r;lia]. }
   change (2^4) with 16 in G. lia. }
 unfold fits_weight. rewrite Z.mul_assoc.
 eapply Z.le_lt_trans with ((2^p*l^Z.of_nat n)*2^q*V).
 - apply Z.mul_le_mono_nonneg_r;[exact H|].
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;unfold muL;lia.
   + exact (mu_growth l n L).
   + apply Z.pow_nonneg;lia.
   + unfold q. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia.
 - replace (2^p*l^Z.of_nat n*2^q*V) with (l^Z.of_nat n*(2^p*2^q*V)) by ring.
   apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y].
Qed.
End lin3e311_small.
