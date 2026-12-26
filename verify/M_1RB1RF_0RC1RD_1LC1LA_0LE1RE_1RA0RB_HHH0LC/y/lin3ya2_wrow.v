(* lin3ya2_wrow: THE ROW TESTS IN LOGARITHMS (lin3xt5_row) FOR ANY WIDTH of the base lin3ya0, any precision p <= width-2 and dates of any size.  New here: over4 and over20 (odd rows and their floor), underA, cap5 (a Carry row, row two at a zero second visit) and cap4 (arrival at a Carry in row three).
   Each test ..L l=true gives the test of the base on the entry whose brackets l holds.  Written by work/lin3ya2/mkw.py from lin3xt5_row; new tests by hand. *)
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require lin3w08_pow lin3w48_fast lin3xg8_pow lin3ya0_width lin3ya0_z_w48_fast lin3ya0_z_ex6u_fast lin3ya0_z_xe2_test lin3ya0_z_xe6_ap lin3ya3_z_xt3_floorodd.
From L3 Require Import lin3w48_pow lin3w48_c_w11_tests lin3w48_fast lin3xt5_log lin3xt5_row lin3ya0_z_w48_pow lin3ya0_z_w48_c_w11_tests lin3ya0_z_w48_fast lin3ya2_wlog.
Import ListNotations.
Local Open Scope Z_scope.
Definition c257 : Z := Eval vm_compute in cU (257,0).
Definition c262145 : Z := Eval vm_compute in cU (262145,0).
Definition c491400 : Z := Eval vm_compute in cD (491400,0).
Definition c11 : Z := Eval vm_compute in cD (11,0).
Definition c4095m : Z := Eval vm_compute in cD (4095*16336,6).
Definition cunder : Z := Eval vm_compute in cD (360360*16336,0).
Definition cband : Z := Eval vm_compute in cU ((8*2^20+4)*16336,0).
Definition cnine : Z := Eval vm_compute in cD (9*16336,0).
Section Prec.
Context {wdt:lin3ya0_width.Width}.
(* the two cap tests on an entry; cap5W is lin3ya0_z_xi2_num.cap5T there (lin3ya2_wtab.cap5_e), cap4W has no copy in the base (old one: lin3xu0_cap.cap4E) *)
Definition cap5W (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (2,0) (mulU (gUe e U I) (eKU e))) (mulD (11,0) (eTD e)).
Definition cap4W (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (2,0) (mulU (gUe e U I) (eKU e))) (mulD (8,0) (eTD e)).
(* the number tests of row two of a line on an entry: forms of lin3ya0_z_xb7_cap.capGZ, lin3ya0_z_xf4_cap.underGZ, lin3ya0_z_xk6_cap.bandZ *)
Definition capGW (c:Z) (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (1,12) (mulU (gUe e U I) (eKU e))) (mulD (4095*16336,c) (eTD e)).
Definition underGW (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (61440,0) (mulU (gUe e U I) (eKU e))) (mulD (360360*16336,0) (eTD e)).
Definition bandOW (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU ((8*2^20+4)*16336,0) (eTU e)) (mulD (1,20) (mulD (gDe e U I) (eKL e))).
Definition bandUW (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (1,0) (mulU (gUe e U I) (eKU e))) (mulD (9*16336,0) (eTD e)).
Variable p : Z.
Hypothesis p_low0 : 140<=p.
Local Lemma p_low : 130<=p. Proof. lia. Qed.
Hypothesis p_high : p+2<=baseW.
Local Notation P := (2^p).
Local Notation Q := (2^(p-20)).
Local Notation E := (Er p).
Local Notation E3 := (Er p 3).
Local Notation up := (up p).
Local Notation dn := (dn p).
Local Notation up_mul := (up_mul p p_low p_high).
Local Notation dn_mul := (dn_mul p p_low p_high).
Lemma split_P : P=1048576*Q. Proof. change 1048576 with (2^20). rewrite <-Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma Q_pos : 0<Q. Proof. apply Z.pow_pos_nonneg;lia. Qed.
Lemma up_scale n R f : P=Z.pos n*R -> 0<=R -> pos f -> up f (bU n f*R).
Proof.
 intros EP R0 H. split;[exact H|]. pose proof (bU_ok n f H) as B. pose proof (val_pos f H) as V.
 assert (C:0<=bU n f).
 { destruct (Z.lt_ge_cases (bU n f) 0) as [L|L];[|exact L]. exfalso. rewrite (Z.pow_neg_r 2 _ L) in B. pose proof (Z.pow_pos_nonneg (val f) (Z.pos n) ltac:(lia) ltac:(lia)). lia. }
 rewrite EP,Z.pow_mul_r,(Z.pow_mul_r 2) by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B].
Qed.
Lemma dn_scale n R f : P=Z.pos n*R -> 0<=R -> pos f -> dn f (bD n f*R).
Proof.
 intros EP R0 H. split;[exact H|]. destruct (bD_ok n f H) as (C & B).
 rewrite Z.max_r by (apply Z.mul_nonneg_nonneg;assumption). rewrite EP,Z.pow_mul_r,(Z.pow_mul_r _ (Z.pos n)) by lia. apply Z.pow_le_mono_l. split;[apply Z.pow_nonneg;lia|exact B].
Qed.
Lemma up_small f c : pos f -> c=cU f -> up f (c*Q).
Proof. intros H ->. unfold cU. exact (up_scale 1048576 Q f split_P (Z.lt_le_incl _ _ Q_pos) H). Qed.
Lemma dn_small f c : pos f -> c=cD f -> dn f (c*Q).
Proof. intros H ->. unfold cD. exact (dn_scale 1048576 Q f split_P (Z.lt_le_incl _ _ Q_pos) H). Qed.
Lemma leZ_sum f1 f2 g1 g2 a1 a2 b1 b2 : up f1 a1 -> up f2 a2 -> dn g1 b1 -> dn g2 b2 -> a1+a2+1<=b1+b2-1 -> lin3ya0_z_w48_fast.leZ (mulU f1 f2) (mulD g1 g2)=true.
Proof. intros A B C D L. exact (leZ_log p p_low p_high _ _ _ _ _ _ (up_mul _ _ _ _ A B) (dn_mul _ _ _ _ C D) (proj1 A) (proj1 B) (proj1 C) (proj1 D) L). Qed.
Definition good (e:ent) (l:lent) : Prop :=
 up (eMU e) (lMU l) /\ up (eLU e) (lLU l) /\ dn (eMD e) (lMD l) /\ dn (eLD e) (lLD l) /\ up (eKU e) (lKU l) /\ dn (eKL e) (lKL l) /\ dn (eTD e) (lTD l) /\ up (eTU e) (lTU l).
Definition gUL (l:lent) (U I:Z) : Z := lLU l*U+((lMU l-lLU l-P*2)*I+P*2*I)+2*E (Z.log2 U)+1.
Definition gDL (l:lent) (U I:Z) : Z := lLD l*U+((lMD l-lLD l-P*2)*I+P*2*I)-2*E (Z.log2 U)-1.
Definition inU (U I:Z) : bool := (0<=?U) &&& (0<=?I) &&& (I<=?U).
Definition safeL (l:lent) (H:Z) : bool := inU H (H/2) &&& (c4097*Q+(gUL l H (H/2)+lKU l+1)+1<=?P*10+lTD l-1).
Definition zeroL (l:lent) (U:Z) : bool := (0<=?U) &&& (P*12+(lLU l*U+E (Z.log2 U)+lKU l+1)+1<=?c4095*Q+lTD l-1).
Definition highL (l:lent) (U I:Z) : bool := inU U I &&& (P*4+lTU l+1<=?gDL l U I+lKL l-1).
Definition overL (l:lent) (U I:Z) : bool := inU U I &&& (P+lTU l+1<=?gDL l U I+lKL l-1).
Definition underL (l:lent) (U I:Z) : bool := inU U I &&& (c61440*Q+(gUL l U I+lKU l+1)+1<=?c360360*Q+lTD l-1).
Definition over3L (l:lent) (U I:Z) : bool := inU U I &&& (c5*Q+lTU l+1<=?P*4+(gDL l U I+lKL l-1)-1).
Definition tollL (l:lent) (U I:Z) : bool := inU U I &&& (c32771*Q+lTU l+1<=?c3072*Q+(gDL l U I+lKL l-1)-1).
Definition tightL (l:lent) (U I:Z) : bool := inU U I &&& (c5*Q+(gUL l U I+lKU l+1)+1<=?c16336*Q+lTD l-1).
Definition highLL (l:lent) (U I:Z) : bool := inU U I &&& (c16336u*Q+lTU l+1<=?gDL l U I+lKL l-1).
Definition zeroLL (l:lent) (U:Z) : bool := (0<=?U) &&& (P*12+(lLU l*U+E (Z.log2 U)+lKU l+1)+1<=?c4095l*Q+lTD l-1).
Definition over4L (l:lent) (U I:Z) : bool := inU U I &&& (c257*Q+lTU l+1<=?P*10+(gDL l U I+lKL l-1)-1).
Definition over20L (l:lent) (U I:Z) : bool := inU U I &&& (c262145*Q+lTU l+1<=?P*20+(gDL l U I+lKL l-1)-1).
Definition underAL (l:lent) (U I:Z) : bool := inU U I &&& (c61440*Q+(gUL l U I+lKU l+1)+1<=?c491400*Q+lTD l-1).
Definition cap5L (l:lent) (U I:Z) : bool := inU U I &&& (P*1+(gUL l U I+lKU l+1)+1<=?c11*Q+lTD l-1).
Definition cap4L (l:lent) (U I:Z) : bool := inU U I &&& (P*1+(gUL l U I+lKU l+1)+1<=?P*3+lTD l-1).
Definition capG3L (l:lent) (U I:Z) : bool := inU U I &&& (P*12+(gUL l U I+lKU l+1)+1<=?c4095l*Q+lTD l-1).
Definition capG6L (l:lent) (U I:Z) : bool := inU U I &&& (P*12+(gUL l U I+lKU l+1)+1<=?c4095m*Q+lTD l-1).
Definition underGL (l:lent) (U I:Z) : bool := inU U I &&& (c61440*Q+(gUL l U I+lKU l+1)+1<=?cunder*Q+lTD l-1).
Definition bandOL (l:lent) (U I:Z) : bool := inU U I &&& (cband*Q+lTU l+1<=?P*20+(gDL l U I+lKL l-1)-1).
Definition bandUL (l:lent) (U I:Z) : bool := inU U I &&& (P*0+(gUL l U I+lKU l+1)+1<=?cnine*Q+lTD l-1).
Definition cornL (j:nat) (l l2:lent) (U I X:Z) : bool := inU U I &&&
 (P*39+((7*lLU l+E3)+(gUL l2 U I+((lMU l+(3*lLU l+E3)+1)+lKU l+1)+1)+1)+1<=?c16336*Q+(P*(36+16*Z.of_nat j)+P*X-1)-1).
Lemma inU_ok U I : inU U I=true -> 0<=I<=U /\ 0<=U /\ Z.log2 I<=Z.log2 U /\ Z.log2 (U-I)<=Z.log2 U.
Proof.
 unfold inU. intro H. destruct (Z.leb_spec 0 U) as [F|F];[|discriminate]. destruct (Z.leb_spec 0 I) as [A|A];[|discriminate]. apply Z.leb_le in H.
 pose proof (Z.log2_le_mono I U H). pose proof (Z.log2_le_mono (U-I) U ltac:(lia)). lia.
Qed.
Lemma two_nn a : 0<=a -> up (1,a) (P*a) /\ dn (1,a) (P*a).
Proof. intro A. rewrite Z.mul_comm. split;[exact (up_two p p_low a A)|exact (dn_two p p_low a A)]. Qed.
Lemma two_val f n : pos f -> 0<=n -> val f=2^n -> up f (P*n) /\ dn f (P*n).
Proof. intros O N V. pose proof (P_nn p p_low) as PP. split;(split;[exact O|]);rewrite V,<-Z.pow_mul_r by lia;[|rewrite Z.max_r by (apply Z.mul_nonneg_nonneg;lia)];apply Z.pow_le_mono_r;lia. Qed.
Section Tests.
Variables (e:ent) (l:lent).
Hypothesis G : good e l.
Lemma up_g U I : inU U I=true -> up (gUe e U I) (gUL l U I).
Proof.
 intro H. destruct (inU_ok U I H) as (R & N & B & C). destruct G as (M & L & _). unfold gUe.
 refine (up_mono p p_low _ _ _ (up_mul _ _ _ _ (up_zp p p_low _ _ I _ ltac:(lia) B M) (up_zp p p_low _ _ (U-I) _ ltac:(lia) C L)) _). unfold gUL. ring_simplify. lia.
Qed.
Lemma dn_g U I : inU U I=true -> dn (gDe e U I) (gDL l U I).
Proof.
 intro H. destruct (inU_ok U I H) as (R & N & B & C). destruct G as (_ & _ & M & L & _). unfold gDe.
 refine (dn_mono p p_low _ _ _ (dn_mul _ _ _ _ (dn_zp p p_low _ _ I _ ltac:(lia) B M) (dn_zp p p_low _ _ (U-I) _ ltac:(lia) C L)) _). unfold gDL. ring_simplify. lia.
Qed.
Ltac both H A := match type of H with (?a &&& ?b)=true => destruct a eqn:A;[|discriminate H] end.
Ltac sm := split;cbn [fst snd];lia.
Ltac cst := match goal with |- lin3xt5_log.up _ (1,?n) _ => exact (proj1 (two_nn n ltac:(lia))) | |- lin3xt5_log.dn _ (1,?n) _ => exact (proj2 (two_nn n ltac:(lia)))
 | |- lin3xt5_log.up _ _ _ => first [apply up_small;[sm|vm_compute;reflexivity]] | |- lin3xt5_log.dn _ _ _ => first [apply dn_small;[sm|vm_compute;reflexivity]] end.
Ltac fin H := rewrite (proj2 (Z.leb_le _ _) H).
Variable X : Z.
Hypothesis X0 : 0<=X.
Lemma X_t : (0<=?X)=true. Proof. apply Z.leb_le. exact X0. Qed.
Lemma safe_l H0 : safeL l H0=true -> safeE e H0 X=true.
Proof.
 intro H. unfold safeL in H. both H A. apply Z.leb_le in H. unfold safeE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma zp_l U : (0<=?U)=true -> up (zpU (eLU e) U) (lLU l*U+E (Z.log2 U)).
Proof. intro A. apply Z.leb_le in A. rewrite Z.mul_comm. exact (up_zp p p_low _ _ U _ A (Z.le_refl _) (proj1 (proj2 G))). Qed.
Lemma zero_l U : zeroL l U=true -> zeroE e U X=true.
Proof.
 intro H. unfold zeroL in H. both H A. apply Z.leb_le in H. unfold zeroE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (zp_l _ A) KU) _ TD H);cst.
Qed.
Lemma high_l U I : highL l U I=true -> highE e U I X=true.
Proof.
 intro H. unfold highL in H. both H A. apply Z.leb_le in H. unfold highE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H);cst.
Qed.
Lemma over_l U I : overL l U I=true -> overE e U I X=true.
Proof.
 intro H. unfold overL in H. both H A. apply Z.leb_le in H. unfold overE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H).
 split;[sm|]. unfold val. cbn [fst snd]. change (2*2^0) with 2. lia.
Qed.
Lemma under_l U I : underL l U I=true -> underE e U I X=true.
Proof.
 intro H. unfold underL in H. both H A. apply Z.leb_le in H. unfold underE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma over3_l U I : over3L l U I=true -> over3E e U I X=true.
Proof.
 intro H. unfold over3L in H. both H A. apply Z.leb_le in H. unfold over3E. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);[cst|].
 split;[sm|]. unfold val. cbn [fst snd]. change (16*2^0) with (2^4). pose proof (P_nn p p_low). rewrite <-Z.pow_mul_r by lia. rewrite Z.max_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma toll_l U I : tollL l U I=true -> tollE e U I X=true.
Proof.
 intro H. unfold tollL in H. both H A. apply Z.leb_le in H. unfold tollE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);cst.
Qed.
Lemma tight_l U I : tightL l U I=true -> lin3ya0_z_ex6u_fast.tightE e U I X=true.
Proof.
 intro H. unfold tightL in H. both H A. apply Z.leb_le in H. unfold lin3ya0_z_ex6u_fast.tightE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);cst.
Qed.
Lemma highL_l U I : highLL l U I=true -> lin3ya0_z_ex6u_fast.highLE e U I X=true.
Proof.
 intro H. unfold highLL in H. both H A. apply Z.leb_le in H. unfold lin3ya0_z_ex6u_fast.highLE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU (dn_g _ _ A) KL H);cst.
Qed.
Lemma zeroL_l U : zeroLL l U=true -> lin3ya0_z_ex6u_fast.zeroLE e U X=true.
Proof.
 intro H. unfold zeroLL in H. both H A. apply Z.leb_le in H. unfold lin3ya0_z_ex6u_fast.zeroLE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (zp_l _ A) KU) _ TD H);cst.
Qed.
Lemma over4_l U I : over4L l U I=true -> lin3ya0_z_xe2_test.over4E e U I X=true.
Proof.
 intro H. unfold over4L in H. both H A. apply Z.leb_le in H. unfold lin3ya0_z_xe2_test.over4E. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);[cst|]. apply (two_val _ 10);[sm|lia|reflexivity].
Qed.
Lemma over20_l U I : over20L l U I=true -> lin3ya3_z_xt3_floorodd.over20E e U I X=true.
Proof.
 intro H. unfold over20L in H. both H A. apply Z.leb_le in H. unfold lin3ya3_z_xt3_floorodd.over20E. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);[cst|]. apply (two_val _ 20);[sm|lia|reflexivity].
Qed.
Lemma underA_l U I : underAL l U I=true -> lin3ya0_z_xe6_ap.underAE e U I X=true.
Proof.
 intro H. unfold underAL in H. both H A. apply Z.leb_le in H. unfold lin3ya0_z_xe6_ap.underAE. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[cst|cst].
Qed.
Lemma cap5_l U I : cap5L l U I=true -> cap5W e U I X=true.
Proof.
 intro H. unfold cap5L in H. both H A. apply Z.leb_le in H. unfold cap5W. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[apply (two_val _ 1);[sm|lia|reflexivity]|cst].
Qed.
Lemma cap4_l U I : cap4L l U I=true -> cap4W e U I X=true.
Proof.
 intro H. unfold cap4L in H. both H A. apply Z.leb_le in H. unfold cap4W. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[apply (two_val _ 1);[sm|lia|reflexivity]|apply (two_val _ 3);[sm|lia|reflexivity]].
Qed.
Lemma capG3_l U I : capG3L l U I=true -> capGW 3 e U I X=true.
Proof.
 intro H. unfold capG3L in H. both H A. apply Z.leb_le in H. unfold capGW. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[cst|cst].
Qed.
Lemma capG6_l U I : capG6L l U I=true -> capGW 6 e U I X=true.
Proof.
 intro H. unfold capG6L in H. both H A. apply Z.leb_le in H. unfold capGW. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[cst|cst].
Qed.
Lemma underG_l U I : underGL l U I=true -> underGW e U I X=true.
Proof.
 intro H. unfold underGL in H. both H A. apply Z.leb_le in H. unfold underGW. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[cst|cst].
Qed.
Lemma bandO_l U I : bandOL l U I=true -> bandOW e U I X=true.
Proof.
 intro H. unfold bandOL in H. both H A. apply Z.leb_le in H. unfold bandOW. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ TU _ (dn_mul _ _ _ _ (dn_g _ _ A) KL) H);[cst|]. apply (two_val _ 20);[sm|lia|reflexivity].
Qed.
Lemma bandU_l U I : bandUL l U I=true -> bandUW e U I X=true.
Proof.
 intro H. unfold bandUL in H. both H A. apply Z.leb_le in H. unfold bandUW. rewrite X_t. pose proof G as (_ & _ & _ & _ & KU & KL & TD & TU).
 refine (leZ_sum _ _ _ _ _ _ _ _ _ (up_mul _ _ _ _ (up_g _ _ A) KU) _ TD H);[apply (two_val _ 0);[sm|lia|reflexivity]|cst].
Qed.
End Tests.
Lemma corn_l j e l e2 l2 X U I : good e l -> good e2 l2 -> 0<=X -> cornL j l l2 U I X=true -> lin3ya0_z_ex6u_fast.cornE j e e2 U I X=true.
Proof.
 intros G G2 X0 H. unfold cornL in H. destruct (inU U I) eqn:A;[|discriminate H]. apply Z.leb_le in H. unfold lin3ya0_z_ex6u_fast.cornE. rewrite (proj2 (Z.leb_le _ _) X0).
 pose proof G as (M & L & _ & _ & KU & _).
 pose proof p_low as PL. refine (leZ_sum _ _ _ _ _ _ _ _ (proj1 (two_nn 39 ltac:(lia))) (up_mul _ _ _ _ (up_pow p p_low _ _ 7 3 _ L) (up_mul _ _ _ _ (up_g e2 l2 G2 U I A) (up_mul _ _ _ _ (up_mul _ _ _ _ M (up_pow p p_low _ _ 3 3 _ L)) KU)))
  _ (dn_mul _ _ _ _ (proj2 (two_nn _ _)) (proj2 (two_nn X X0))) H).
 all:first [change (Z.log2 7) with 2;lia|change (Z.log2 3) with 1;lia|lia|apply dn_small;[split;cbn [fst snd];lia|vm_compute;reflexivity]].
Qed.
End Prec.
