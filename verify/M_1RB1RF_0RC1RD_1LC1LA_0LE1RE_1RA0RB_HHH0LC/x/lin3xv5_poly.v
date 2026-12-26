From L3 Require lin3d25_window lin3e714_train lin3e715_saved lin3f27_link lin3s6_kd lin3x05_wide.
From L3 Require lin3x93_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
Local Open Scope Z_scope.
(* lin3xv5_poly (lin3xv5, 2026-12-25): the three arithmetic steps of lin3x93_wide behind the C = 1 mod 4 slot, with the price bound 2x <= 11 * 4^P widened to x <= 6 * 4^P.
   The step lin3x93_wide.wide_bandW (the token of slot 3) is NOT widened here: its margin is used up near 11/2.  Proofs are those of lin3x93_wide with the new bound. *)
Definition widePriceV P x := (0<=x /\ x<=6*4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma wide_W_V P x : lin3x93_wide.widePriceW P x -> widePriceV P x.
Proof. intros (A & B & C). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)). split;[exact A|split;[lia|exact C]]. Qed.
Lemma wide_saved_polyV A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> b<=6*A -> 0<=a -> 4*a<=A ->
 16384*(A*A)<=Y -> 0<=h<=512*(A*A) -> 5*Y<=4*z<=128*Y ->
 let g:=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4) in
 0<=g /\ Y<=g-4-(128*A*b+E-(-(14*p+36)))-4-h<=64*Y.
Proof.
 intros H U V J B F D M L0 W S0 C Z0 g.
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) M).
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) D).
 pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold g. split;lia.
Qed.
Lemma wide_middleV P x :
 RegA P -> (P mod 4=0)%nat -> widePriceV P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (A_big _ H) as L. unfold priceA,middleFee.
 assert (C:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by lia. change (4^8) with 65536.
   pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(lia) ltac:(lia)). nia. }
 set (A:=4^Z.of_nat P) in *.
 assert (E:0<=A*x /\ A*x<=6*(A*A)) by nia.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Theorem wide_savedV P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> widePriceV P b ->
 lin3x93_wide.richTokenW P z ->
 let g:=save P (Z.to_N z) a b in
 priceB P g /\ residueB P g=3%nat.
Proof.
 intros R D (A & X & _) (B & H & _) (Z0 & V) g.
 pose proof (proj1 R) as L. pose proof (proj1 L) as W.
 destruct (cost_frozen P D) as [Cost Digit].
 assert (U:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by lia. change (4^8) with 65536.
   pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). nia. }
 destruct (wide_saved_polyV _ _ _ _ _ b a _ _ _ (A_big _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (L_A _ L) (og_full P R) (OGPE_R _ L) B H A X U Cost Z0) as [F E].
 pose proof (A_big _ L). assert (0<p4 (Pnx P)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 assert (T:Z.of_N g=z-4+4*a-KR P-tollL P-4-
   (128*4^Z.of_nat P*b+PEc (S P) (KR P) true-psiE0f P)-4).
 { unfold g,save,hold,gz. rewrite <-(psiE0f_eq P R),<-(cOv4_eq P R).
   rewrite (Z2N.id z) by lia. unfold tollL.
   assert (K:0<=z-4+4*a-KR P-(lin3d25_window.UoN P+lin3s6_kd.KdC P)).
   { rewrite (KR_R P L),(UK_R P L). exact F. }
   rewrite (Z2N.id _ K). apply Z2N.id.
   rewrite (KR_R P L) at 1. rewrite (UK_R P L). unfold psiE0f. lia. }
 unfold tollL in T. rewrite (KR_R P L) in T at 1. rewrite (UK_R P L) in T. unfold psiE0f in T.
 split;[unfold priceB;lia|].
 assert (M:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
 apply Nat2Z.inj. unfold residueB,rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4.
 apply Nat.mod_divide in D;[|lia]. destruct D as [w D].
 pose proof (f_equal Z.of_nat D) as N. rewrite Nat2Z.inj_mul in N.
 change (Z.of_nat 4) with 4 in N. lia.
Qed.
