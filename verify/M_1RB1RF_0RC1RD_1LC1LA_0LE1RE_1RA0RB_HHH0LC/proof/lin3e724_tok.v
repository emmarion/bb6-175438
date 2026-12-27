From L3 Require Import e105_to_e107_skel e17_to_f74_low e184_to_e227_upper e229_to_e302_slope e232_to_e493_land e27_to_e28_merge e27_to_xv8_fall
 e30_to_e40_chk e39_to_e365_tight e39_to_w08_pow e448_to_f23_slots e713_to_e722_cap e714_to_x04_gap.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3e9_unit lin3e9_inv lin3e16_child lin3e229_hit lin3e724_poly lin3e93_sweep.
Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e105_skel lin3e724_poly
 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma next_y P :
 16*p4 (Pnx P)=FF (pc3 P)*FF (pc3 P).
Proof.
 rewrite p4_eq. change 16 with (4^2). unfold FF,pc3.
 rewrite <-!Z.pow_add_r by lia. f_equal. unfold Pnx. lia.
Qed.
Lemma gold P b c :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 Z.of_N (train_cost P b c)=hitCost P b c /\ Z.of_N (train_cost P b c) mod 4=1.
Proof.
 intros R M B C. pose proof (good_fee _ _ _ R M B C) as [_ D].
 pose proof (proj1 R) as L. pose proof (A_big P L) as Size.
 destruct B as (B & U & _). destruct C as (C & V & _).
 destruct (paid_band _ _ _ _ b c (A_big P L) (L_A _ L) (Nat2Z.is_nonneg P)
   (n_A _ L) (og_full P R) B U C V) as [J H].
 split.
 - unfold train_cost,hitCost,gz,tollL. rewrite (Z2N.id _ J).
   rewrite (KR_R _ L) in H|-*. rewrite (UK_R _ L). lia.
 - change (rN (train_cost P b c)=1%nat) in D. unfold rN in D.
   change (Z.of_N (train_cost P b c) mod Z.of_N 4=1). rewrite <-N2Z.inj_mod. lia.
Qed.
Definition richToken P v := 4*p4 (Pnx P)<=v<=32*p4 (Pnx P) /\ v mod 4=3.
Theorem returned_band P b c x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 earlyPrice P x -> richToken P (token P x (train_cost P b c)-2).
Proof.
 intros R M B C X. set (g:=train_cost P b c).
 destruct (gold _ _ _ R M B C) as [Eq Digit]. fold g in Eq,Digit.
 pose proof (proj1 R) as L. pose proof (A_big P L) as A.
 destruct B as (B & U & _). destruct C as (C & V & _). destruct X as (X & W & S0).
 unfold hitCost,tollL in Eq. rewrite (KR_R _ L) in Eq at 2. rewrite (UK_R _ L) in Eq.
 destruct (token_inputs _ _ _ _ _ _ _ _ _ A (Nat2Z.is_nonneg P) (n_A _ L) (L_A _ L)
   (og_full P R) (OGPE_R _ L) B U C V X W Eq) as (Low & High & Size).
 assert (E:15*(token P x g-2-4)=yield3 P x g).
 { replace (token P x g-2-4) with (token P x g-6) by lia. exact (proj1 (exact_fees P x g)). }
 unfold yield3,price3,CD in E. fold (pc3 P) in E.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in E by (unfold pc3;lia).
 split.
 - exact (token_poly (4^Z.of_nat P*4^Z.of_nat P) _ _ _ _ _ _ ltac:(clear - A;nia) (third_ff P) Size Low High (next_y P) E).
 - assert (F:FF (pc3 P) mod 4=0) by (rewrite third_ff;(clear;lia)).
   assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;(clear;lia)).
   exact (token_res _ _ _ _ _ _ _ _ F S0 (og_digit P R M) D Digit E).
Qed.
