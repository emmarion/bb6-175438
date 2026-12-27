(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 c3_to_d28_climb d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound
 e131_to_f44_vnil e16_to_e16_chk e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e246_to_i25_sizes e267_to_e581_range e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e39_to_e365_tight e39_to_w08_pow
 e424_to_e581_prices e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e516_to_e715_compare e51_to_e111_item e558_to_h89_step
 e565_to_exv_law e648_to_x93_return e652_to_i37_row e687_to_x04_spent e713_to_e722_cap e714_to_x04_gap e725_space_to_space e735_band_to_full
 e74_to_e196_spill e83_to_e89_tokj e84_to_e714_step f17_to_h93_rows m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e735_fee.
Import lin3e9_unit lin3e20_zone lin3e42_fast lin3e105_skel lin3e111_marg lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e722_place
 lin3e727_six lin3e27_merge lin3e38_sz lin3e722_cap lin3e722_gap lin3e722_price lin3e735_full lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend lin3e131_foldw.vfrzW lin3e131_foldw.frz1F p4 vtrain BQ.
Definition middleFee P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Lemma middle_price P x :
 RegA P -> (P mod 4=0)%nat -> earlyPrice P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (paid_space P ltac:(pose proof (proj1 H);lia)) as C.
 pose proof (A_big _ H) as L. rewrite p4_eq in C. unfold priceA,middleFee.
 set (A:=4^Z.of_nat P) in *.
 assert (E:0<=A*x /\ 4*(A*x)<=A*A) by nia.
 assert (J:A<=(128*A+1)*x+OGc (S P) (KR P) true<=p4 (Pnx P)) by nia.
 split.
 - rewrite Z2N.id by lia. rewrite p4_eq. exact J.
 - apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia.
   change (Z.of_N 4) with 4. replace ((128*A+1)*x) with (128*(A*x)+x) by ring. lia.
Qed.
Local Open Scope nat_scope.
End lin3e735_fee.

Module lin3e735_only.
Import lin3e20_zone lin3e42_fast lin3e714_reserve lin3e714_train lin3e723_intro lin3e731_render lin3e722_place lin3e727_six lin3e41_tow lin3e565_pass
 lin3e565_seed lin3e565_tail lin3e566_core lin3e570_row lin3e570_slots lin3e570_block lin3e722_price lin3e724_tok lin3e724_save lin3e729_quiet
 lin3e729_caller lin3e735_fee lin3e735_full lin3e136_foldv lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend lin3e257_div.token lin3e271_full.train_cost lin3e554_source.initialUpper lin3e653_start.horizonX
 lin3e671_law.rootDate vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength p4 lin3e111_marg.BQ Nat.add Nat.mul Nat.pow Nat.sub
 Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi
 lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowIn lin3b1_jump.LpN
 lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate
 lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL lin3e270_range.span lin3e584_row.profile.
Lemma just_two d r h G :
 h mod 4=1 ->
 advanceFields d r h 2 (h/2,G,None,None)=
 (S (h/2),middleFee (dP d) (rowPrice d r (S h)),None,Some (savedAt d r h G)).
Proof.
 intro D. assert (N:S h/2=S (h/2)).
 { pose proof (Nat.div_mod h 4 ltac:(lia)).
   pose proof (Nat.div_mod h 2 ltac:(lia)). pose proof (Nat.mod_upper_bound h 2 ltac:(lia)).
   pose proof (Nat.div_mod (S h) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia)). lia. }
 unfold savedAt,rowPrice. rewrite N. reflexivity.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3e573_order.valueAt lin3e570_row.rowIn lin3b1_jump.LpN lin3e27_geo.vL lin3e27_geo.lam2 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK
 lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ lin3e516_order.odd_at lin3e38_lvl.PL
 lin3e270_range.span lin3e584_row.profile.
Definition fivePaid d r h :=
 forall i,h<i<h+6 -> earlyPrice (dP d) (rowPrice d r i).
Lemma middle_paid d r h :
 let P:=dP d in
 RegA P -> P mod 4=0 -> fivePaid d r h ->
 priceA P (middleFee P (rowPrice d r (S (h+4)))) /\
 priceB P (savedAt d r (h+4) (keptAt d r h)) /\
 residueB P (savedAt d r (h+4) (keptAt d r h))=3.
Proof.
 intros P R D Pay. split.
 - exact (middle_price P _ R D (Pay (S (h+4)) ltac:(lia))).
 - pose proof (returned_band P _ _ _ R D (Pay (S h) ltac:(lia))
      (Pay (S (S h)) ltac:(lia)) (Pay (h+3) ltac:(lia))) as B.
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   exact (saved_price P _ _ _ R D (Pay (h+4) ltac:(lia)) (Pay (S (h+4)) ltac:(lia)) B).
Qed.
End lin3e735_only.

Module lin3e735_read.
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e42_fast lin3e96_ind lin3e608_fold lin3e714_train lin3e41_tow lin3e565_seed lin3e565_tail
 lin3e566_core lin3e570_row lin3e570_block lin3e725_tag lin3e727_object lin3e38_sz lin3e729_row lin3e735_train lin3e735_full lin3e136_foldv
 lin3e735_only lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX vmk vend lin3e257_div.token lin3e271_full.train_cost lin3e554_source.initialUpper lin3e653_start.horizonX
 lin3e671_law.rootDate vtrain lin3e566_law.thirdValue rowFund lin3e653_start.horizonY thirdLength p4 lin3e111_marg.BQ rowPrice lin3e729_slots.oldSlots.
Lemma marker_room d :
 RegA (dP d) -> (4*dM d<=4^Z.of_nat (dP d))%Z -> (dM d<=AP (dP d))%Z.
Proof.
 intros [L _] D. rewrite (AP_R _ L).
 pose proof (A_big _ L). pose proof (L_A _ L). pose proof (n_A _ L). lia.
Qed.
End lin3e735_read.

Module lin3x93_wide.
Import List lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro
 lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
Local Open Scope Z_scope.
Local Opaque p4.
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
 replace (Z.of_nat (pc3 P)) with (2*Z.of_nat P+3) in E by (unfold pc3;(clear;lia)).
 split.
 - exact (wide_polyW (4^Z.of_nat P*4^Z.of_nat P) _ (2*Z.of_nat P+3) _ _ _ _ ltac:(clear - A;nia) (third_ff P) ltac:(lia) Size Low High (next_y P) E).
 - assert (F:FF (pc3 P) mod 4=0) by (rewrite third_ff;lia).
   assert (D:PEc (S P) (KR P) true mod 4=0) by (rewrite <-(PEf_eq P R);unfold PEf;(clear;lia)).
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
End lin3x93_wide.

Module lin3xv5_poly.
(* the three arithmetic steps of lin3x93_wide behind the C = 1 mod 4 slot, with the price bound 2x <= 11 * 4^P widened to x <= 6 * 4^P.
   The step lin3x93_wide.wide_bandW (the token of slot 3) is not widened here: its margin is used up near 11/2. *)
Import List lin3e9_unit lin3e9_inv lin3e16_child lin3e20_zone lin3e27_merge lin3e27_law lin3e38_sz lin3e39_sz lin3e42_fast lin3e227_upper lin3e229_hit
 lin3e237_value lin3e238_poly lin3e257_div lin3e271_full lin3e288_reserve lin3e722_cap lin3e722_gap lin3e722_price lin3e722_place lin3e723_intro
 lin3e105_skel lin3e724_tok lin3e724_save lin3e735_fee lin3e93_sweep lin3e724_poly.
Local Open Scope Z_scope.
Local Opaque p4.
Definition widePriceV P x := (0<=x /\ x<=6*4^Z.of_nat P /\ x mod 4=3)%Z.
Lemma wide_middleV P x :
 RegA P -> (P mod 4=0)%nat -> widePriceV P x -> priceA P (middleFee P x).
Proof.
 intros R D [B [U M]]. pose proof (proj1 R) as H.
 pose proof (og_full P R) as O. pose proof (og_digit P R D) as T.
 pose proof (A_big _ H) as L. unfold priceA,middleFee.
 assert (C:16384*(4^Z.of_nat P*4^Z.of_nat P)<=p4 (Pnx P)).
 { rewrite p4_eq. unfold Pnx. replace (Z.of_nat (4*P+8)) with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8)) by lia.
   rewrite !Z.pow_add_r by (clear;lia). change (4^8) with 65536.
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
 intros R D A (B & H & _) Z0. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as F.
 exact (save_wide P a b z R D A ltac:(clear - B H F;lia) Z0).
Qed.
End lin3xv5_poly.
