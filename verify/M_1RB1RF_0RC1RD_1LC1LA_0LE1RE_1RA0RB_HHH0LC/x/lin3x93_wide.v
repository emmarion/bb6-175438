From L3 Require lin3d25_window lin3e714_train lin3e715_saved lin3f27_link lin3s6_kd lin3x05_wide.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
Local Open Scope Z_scope.
Definition widePriceW P x := (0<=x /\ 2*x<=11*4^Z.of_nat P /\ x mod 4=3)%Z.
Definition richTokenW P v := (5*p4 (Pnx P)<=4*v<=128*p4 (Pnx P) /\ v mod 4=3)%Z.
Lemma wide_inputsW A p L O E b c x G :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 4*b<=A -> 0<=c -> 4*c<=A -> 0<=x -> 2*x<=11*A ->
 G=(128*A+1)*b+O-4+4*c-(24*L-9*p-4)-(8*L-3*p-4) ->
 let w:=A*A in
 -64*w<=128*A*x+E-(G-4)<=705*w /\
 0<=(128*A+1)*x+O-3-(128*A*x+E)+(G-4)<=2048*w /\
 1000*(2*p+3+3)<=w.
Proof.
 intros A0 U V L0 B D X Y J K T H Eq w.
 assert (1000000*A<=A*A) by nia.
 pose proof (Z.mul_nonneg_nonneg A b ltac:(lia) X). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Y).
 pose proof (Z.mul_nonneg_nonneg A x ltac:(lia) T). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) H).
 unfold w. repeat split;lia.
Qed.
Lemma wide_polyW w f p r d y G :
 100<=w -> f=1024*w -> 0<=p -> 1000*(p+3)<=w -> -64*w<=r<=705*w -> 0<=d<=2048*w ->
 16*y=f*f ->
 15*(G-4)=22*f^2-120*(p+3)*(f+1)-127-30*f*r+15*d+5*(2*f+12*p+55) ->
 5*y<=4*G<=128*y.
Proof.
 intros W F P0 P R D Y H. subst f.
 assert (C:0<=w) by lia.
 pose proof (Z.mul_le_mono_nonneg_r _ _ w C W).
 pose proof (Z.mul_le_mono_nonneg_r _ _ w C (proj1 R)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ w C (proj2 R)).
 pose proof (Z.mul_le_mono_nonneg_r _ _ w C P).
 pose proof (Z.mul_nonneg_nonneg p w P0 C).
 assert (E1:(1024*w)^2=1048576*(w*w)) by ring.
 assert (E2:30*(1024*w)*r=30720*(r*w)) by ring.
 assert (E3:120*(p+3)*(1024*w+1)=122880*((p+3)*w)+120*(p+3)) by ring.
 assert (E4:(1024*w)*(1024*w)=1048576*(w*w)) by ring.
 rewrite E1,E2,E3 in H. rewrite E4 in Y.
 replace ((p+3)*w) with (p*w+3*w) in * by ring.
 split;lia.
Qed.
Lemma wide_saved_polyW A p L O E b a Y h z :
 1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 ->
 128*(A*A)<=O<=1024*(A*A) -> O-E=8*L+11*p+42 ->
 0<=b -> 2*b<=11*A -> 0<=a -> 4*a<=A ->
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
Theorem wide_bandW P b c x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P b -> earlyPrice P c ->
 widePriceW P x -> richTokenW P (token P x (train_cost P b c)-2).
Proof.
 intros R M B C X. set (g:=train_cost P b c).
 destruct (gold _ _ _ R M B C) as [Eq Digit]. fold g in Eq,Digit.
 pose proof (proj1 R) as L. pose proof (A_big P L) as A.
 destruct B as (B & U & _). destruct C as (C & V & _). destruct X as (X & W & S0).
 unfold hitCost,tollL in Eq. rewrite (KR_R _ L) in Eq at 2. rewrite (UK_R _ L) in Eq.
 destruct (wide_inputsW _ _ _ _ _ _ _ _ _ A (Nat2Z.is_nonneg P) (n_A _ L) (L_A _ L)
   (og_full P R) (OGPE_R _ L) B U C V X W Eq) as (Low & High & Size).
 assert (E:15*(token P x g-2-4)=yield3 P x g).
 { replace (token P x g-2-4) with (token P x g-6) by lia. exact (proj1 (exact_fees P x g)). }
 unfold yield3,price3,CD in E. fold (pc3 P) in E.
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in E by (unfold pc3;lia).
 split.
 - exact (wide_polyW (4^Z.of_nat P*4^Z.of_nat P) _ (2*Z.of_nat P+3) _ _ _ _ ltac:(clear - A;nia) (third_ff P) ltac:(lia) Size Low High (next_y P) E).
 - assert (F:FF (pc3 P) mod 4=0) by (rewrite third_ff;lia).
   assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;lia).
   exact (token_res _ _ _ _ _ _ _ _ F S0 (og_digit P R M) D Digit E).
Qed.
Lemma rich_taggedW P v : richTokenW P v -> lin3e715_saved.taggedGap (Pnx P) (Z.to_N v).
Proof.
 intros ((A & B) & M). pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 assert (V:(0<=v)%Z) by lia.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by exact V. lia.
 - assert (E:(Z.to_N v mod 4=3)%N).
   { apply N2Z.inj. rewrite N2Z.inj_mod. rewrite Z2N.id by exact V. exact M. }
   unfold lin3e105_skel.rN. rewrite E. reflexivity.
Qed.
Lemma rich_richW P v : richToken P v -> richTokenW P v.
Proof. intros ((A & B) & M). pose proof (lin3f27_link.p4_nonneg (Pnx P)). split;[lia|exact M]. Qed.
Lemma wide_widePriceW P x : lin3x05_wide.widePrice P x -> widePriceW P x.
Proof. intros (A & B & C). split;[exact A|split;[lia|exact C]]. Qed.
Lemma wide_middleW P x :
 RegA P -> (P mod 4=0)%nat -> widePriceW P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (A_big _ H) as L. unfold priceA,middleFee.
 assert (C:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by lia. change (4^8) with 65536.
   pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(lia) ltac:(lia)). nia. }
 set (A:=4^Z.of_nat P) in *.
 assert (E:0<=A*x /\ 2*(A*x)<=11*(A*A)) by nia.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Theorem wide_savedW P a b z :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P a -> widePriceW P b ->
 richTokenW P z ->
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
 destruct (wide_saved_polyW _ _ _ _ _ b a _ _ _ (A_big _ L) (Nat2Z.is_nonneg P)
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
