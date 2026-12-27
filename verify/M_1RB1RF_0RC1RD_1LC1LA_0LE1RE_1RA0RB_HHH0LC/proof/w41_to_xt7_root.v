(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e110_to_h08_path e111_to_e612_bound e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e252_to_e391_range
 e259_to_i38_budget e305_to_e311_small e308_factor_to_test e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e343_to_e695_law
 e38_to_e772_index e39_to_w08_pow e437_to_e566_core e445_to_i49_final e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e516_to_e715_compare
 e549_to_i12_two e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e697_to_e698_second e697_to_h22_four
 e702_to_xs8_enter e74_to_e196_spill e774_to_xf2_cut e786_to_v10_fold e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor exv_to_exv_rows
 f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact i04_to_w08_occ i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates
 v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut w12_to_w14_rootg w14_to_xf5_mark w22_to_xh1_guard w27_to_xt0_tall.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w41_band.
Import Individual62 lin3e223_place lin3e92_inv lin3e710_exact lin3e83_law lin3e308_gate lin3e308_test lin3e308_factor lin3e525_relay lin3e699_bound
 lin3e699_space lin3e224_class lin3e699_guard lin3e699_pin lin3x07_fcap lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition liftFour k q := let x:=1021*256*1021*measured k q in 9*x<2^pK k<=160*x.
Lemma lift_multiplier k q : liftFour k q -> fourthBand k q.
Proof. unfold liftFour,fourthBand. cbv zeta. lia. Qed.
Lemma lift_stop k q : liftFour k q -> lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour.
Proof.
 unfold liftFour,lin3e787_stop.chooseStop. cbv zeta. intros [A B].
 assert (0<measured k q) by lia.
 repeat match goal with |- context [(?x <=? ?y)%Z] => destruct (Z.leb_spec x y);[lia|] end.
 reflexivity.
Qed.
Lemma lift_arith a Y D : (1024<=a -> 0<=Y -> 9*Y<=a -> 3*D<=7680*(a*a*a*Y)+384*(a*a*Y) -> D<=20*(16*(a*a*a*a)))%Z.
Proof.
 intros A Y0 H E.
 assert (P2:(0<=a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia). assert (P3:(0<=a*a*a)%Z) by (apply Z.mul_nonneg_nonneg;lia).
 assert (H1:(a*a*a*(9*Y)<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H2:(a*a*(9*Y)<=a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 assert (H3:(a*a*a*1024<=a*a*a*a)%Z) by (apply Z.mul_le_mono_nonneg_l;assumption).
 replace (a*a*a*(9*Y))%Z with (9*(a*a*a*Y))%Z in H1 by ring. replace (a*a*(9*Y))%Z with (9*(a*a*Y))%Z in H2 by ring.
 revert E H1 H2 H3 P3. generalize (a*a*a*Y)%Z,(a*a*Y)%Z,(a*a*a*a)%Z,(a*a*a)%Z. clear. intros. lia.
Qed.
Theorem chooses_lift k q : (7<=k)%nat -> liftFour k q -> mergeLift k (20+8*(q+2)) (3+2*(q+2)).
Proof.
 intros K H. pose proof (fourth_date k q (PeanoNat.Nat.lt_le_incl _ _ K) (lift_multiplier _ _ H)) as E.
 pose proof (proj1 (turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))). pose proof (mature_room k (PeanoNat.Nat.lt_le_incl _ _ K)).
 set (i:=(20+8*(q+2))%nat). set (t:=(3+2*(q+2))%nat).
 assert (A:largeExp k i t) by (apply current_range;lia).
 pose proof (four_valid _ _ _ A (i+6)%nat (S (S t)) ltac:(clear;lia)) as V.
 split;[exact (fourth_break k q (PeanoNat.Nat.lt_le_incl _ _ K) (lift_multiplier _ _ H))|]. split;[exact V|].
 destruct (four_amounts k i t ltac:(clear -K;lia) A) as (_ & _ & D & _).
 assert (U:amount k i t=measured k q) by apply meter_formula. rewrite U in D.
 pose proof (lin3e92_inv.valOKh_exp k ltac:(clear - K;lia) _ _ V) as Ex.
 assert (P0:(0<2^pK k)%Z) by (apply Z.pow_pos_nonneg;unfold pK;clear;lia).
 destruct (lin3v04_band.deficit_Y k (i+6) (2+S (S t)) ltac:(clear - K;lia) ltac:(clear;lia) Ex) as (z & Z0 & Uz & H3 & ->).
 unfold amount in D. rewrite Z0 in D.
 pose proof (proj1 (lin3e134_tok.A_big k ltac:(clear - K;lia))) as Ab.
 pose proof (lin3e134_tok.u_le k ltac:(clear - K;lia)) as Ul.
 apply (lift_arith (2^pK k) (5*z+2)).
 - clear - Ab. lia.
 - clear - Uz. lia.
 - rewrite D. unfold liftFour in H. cbv zeta in H. clear - H. lia.
 - rewrite H3. pose proof (Z.mul_nonneg_nonneg (2^pK k) (5*z+2) ltac:(clear - P0;lia) ltac:(clear - Uz;lia)) as Q1.
   clear - Q1 Ul Uz P0. lia.
Qed.
Theorem liftcap k q :
 (3<=k)%nat -> mergeLift k (20+8*(q+2)) (3+2*(q+2)) ->
 Z.of_N (externalGap k q)<=64*p4 (upperP k).
Proof.
 intros K H.
 pose proof (lift_ceiling k _ _ K H) as X. cbv zeta in X.
 replace (20+8*(q+2))%nat with (20+8*S q+8)%nat in X by lia.
 replace (3+2*(q+2))%nat with (S (S (3+2*S q))) in X by lia.
 unfold externalGap. fold (tokenPrice k q) in X.
 set (T:=tokenPrice k q) in *.
 assert (P:0<=p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
 assert (Dv:T/15<=64*p4 (upperP k)-4) by (apply Z.div_le_upper_bound;lia).
 assert (Mx:Z.of_N (Z.to_N (4+T/15))<=Z.max 0 (4+T/15)) by (destruct (4+T/15);cbn;lia).
 lia.
Qed.
End lin3w41_band.

Module lin3w48_fast.
Import lin3w48_pow lin3w11_tests.
Local Open Scope Z_scope.
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Lemma lz (a b:bool) : (a &&& b)=(a && b)%bool. Proof. destruct a;reflexivity. Qed.
Definition leZ (f g:fl) : bool :=
 if snd f<=?snd g then fst f<=?fst g*2^(Z.min 2400 (snd g-snd f)) else if snd f-snd g<=?2400 then fst f*2^(snd f-snd g)<=?fst g else false.
Lemma leZ_eq f g : leZ f g=leS f g.
Proof. unfold leZ,leS. destruct (snd f<=?snd g);[reflexivity|]. destruct (snd f-snd g<=?2400);reflexivity. Qed.
Record ent := { eMU:fl; eLU:fl; eMD:fl; eLD:fl; eKU:fl; eKL:fl; eTD:fl; eTU:fl }.
Definition entOf (j:nat) (X:Z) (lu ld ku kl:fl) : ent :=
 {| eMU:=mxU lu; eLU:=lu; eMD:=muD ld; eLD:=ld; eKU:=ku; eKL:=kl;
    eTD:=mulD (mulD (decD ld) (1,36+16*Z.of_nat j)) (1,X); eTU:=mulU (mulU lu (1,36+16*Z.of_nat j)) (1,X) |}.
Definition direct (k:nat) (X:Z) (j:nat) : ent := entOf j X (lxU (S j)) (lamD (S j)) (kU k j) (kL k j).
Local Opaque mulU mulD powU powD lxU lamD kU kL mxU lin3w48_pow.muD decD leS zpU zpD.
Definition gUe (e:ent) (U I:Z) : fl := mulU (zpU (eMU e) I) (zpU (eLU e) (U-I)).
Definition gDe (e:ent) (U I:Z) : fl := mulD (zpD (eMD e) I) (zpD (eLD e) (U-I)).
Definition safeE (e:ent) (H X:Z) : bool := (0<=?X) &&& leZ (mulU (4097,0) (mulU (gUe e H (H/2)) (eKU e))) (mulD (1,10) (eTD e)).
Definition zeroE (e:ent) (U X:Z) : bool := (0<=?X) &&& leZ (mulU (1,12) (mulU (zpU (eLU e) U) (eKU e))) (mulD (4095,3) (eTD e)).
Definition highE (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (1,4) (eTU e)) (mulD (gDe e U I) (eKL e)).
Definition over3E (e:ent) (U I X:Z) : bool := (0<=?X) &&& leZ (mulU (5,0) (eTU e)) (mulD (16,0) (mulD (gDe e U I) (eKL e))).
Ltac entry E T := unfold E,gUe,gDe,direct,entOf;cbn [eMU eLU eMD eLD eKU eKL eTD eTU];rewrite lz,leZ_eq;unfold T,topD,topU,gU,gD;reflexivity.
Section Tests.
Variables (k j:nat) (U I X:Z).
Lemma safe_e : safeE (direct k X j) U X=safeT k j U X. Proof. entry safeE safeT. Qed.
Lemma zero_e : zeroE (direct k X j) U X=zeroT k j U X. Proof. entry zeroE zeroT. Qed.
Lemma high_e : highE (direct k X j) U I X=highT k j U I X. Proof. entry highE highT. Qed.
Lemma over3_e : over3E (direct k X j) U I X=lin3w18_two.over3T k j U I X. Proof. entry over3E lin3w18_two.over3T. Qed.
End Tests.
Import lin3w12_level.
Definition cutE (e:ent) (U M X:Z) : bool :=
 (9<=?U) &&& (U<?M) &&& safeE e (U-1) X &&& highE e U (U/2) X &&& highE e U (U/2-2) X &&& zeroE e (M-1) X.
Lemma cut_e k j U M X : cutE (direct k X j) U M X=cutT k j U M X.
Proof.
 unfold cutE,cutT. rewrite !lz,safe_e,!high_e,zero_e.
 destruct (9<=?U),(U<?M),(safeT k j (U-1) X),(highT k j U (U/2) X),(highT k j U (U/2-2) X),(zeroT k j (M-1) X);reflexivity.
Qed.
End lin3w48_fast.

Module lin3y03_num.
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e259_index
 lin3e92_crossz lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3e695_law lin3w48_pow lin3w11_tests lin3w48_fast.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Notation measured := lin3e699_pin.measured.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Definition scaleT (k:nat) : Z := 23*Z.of_N (lK k)+4.
Lemma scale_ok k : pK k=scaleT k. Proof. exact (lin3e92_crossz.pK_l k). Qed.
Lemma scale_nn k : 0<=scaleT k. Proof. unfold scaleT. pose proof (N2Z.is_nonneg (lK k)). lia. Qed.
Lemma lam2_nn : 0<=lam2. Proof. vm_compute. discriminate. Qed.
Lemma leZ_bounds a b f g : UB a f -> LB b g -> leZ f g=true -> a<=b.
Proof. rewrite leZ_eq. exact (leS_bounds a b f g). Qed.
Definition powU2 (k:nat) (a:Z) : fl := mulU (upN (a,0)) (1,scaleT k).
Definition powD2 (k:nat) (a:Z) : fl := mulD (dnN (a,0)) (1,scaleT k).
Lemma powU2_ok k a : 0<=a -> UB (a*2^pK k) (powU2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulU_ok _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (UB_const _ A) (UB_two _ (scale_nn k))). Qed.
Lemma powD2_ok k a : 0<=a -> LB (a*2^pK k) (powD2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulD_ok _ _ _ _ (LB_const _ A) (LB_two _ (scale_nn k))). Qed.
Definition leT (k:nat) (Q c a:Z) : bool := leZ (mulU (zpU (upN (lam2,0)) (Q+2)) (upN (c*Yq k 20 5,0))) (powD2 k a).
Definition geT (k:nat) (Q c a:Z) : bool := leZ (powU2 k a) (mulD (zpD (dnN (lam2,0)) (Q+2)) (dnN (c*Yq k 20 5,0))).
Section Turn.
Variables (k:nat) (Q:Z).
Hypothesis K : (6<=k)%nat.
Hypothesis Q1 : 1<=Q.
Local Notation q := (Z.to_nat Q).
Local Notation y := (measured k q).
Lemma y_pos : 0<Yq k 20 5. Proof. exact (lin3w13_rootg.yq_pos k K). Qed.
Lemma q_val : Z.of_nat q=Q. Proof. apply Z2Nat.id. clear - Q1. lia. Qed.
Lemma meter_form c : c*y=lam2^(Q+2)*(c*Yq k 20 5).
Proof. unfold lin3e699_pin.measured. rewrite Nat2Z.inj_add,q_val. change (Z.of_nat 2) with 2. ring. Qed.
Lemma cy_nn c : 0<=c -> 0<=c*Yq k 20 5.
Proof. intro C. exact (Z.mul_nonneg_nonneg _ _ C (Z.lt_le_incl _ _ y_pos)). Qed.
Lemma ge_ok c a : 0<=c -> 0<=a -> geT k Q c a=true -> a*2^pK k<=c*y.
Proof.
 intros C A H. rewrite meter_form. refine (leZ_bounds _ _ _ _ (powU2_ok k a A) _ H).
 apply mulD_ok;[apply zpD_ok;[lia|apply LB_const;exact lam2_nn]|apply LB_const;exact (cy_nn c C)].
Qed.
End Turn.
Inductive stopKind := One | Two | Three | Four | Full.
Definition tailStop k s := lin3e787_stop.chooseStop k (lastTurn k)=s /\ lin3f01_guard.tailArith k (lastTurn k) s.
Definition stopP (k:nat) (s:stopKind) : Prop := let y:=measured k (lastTurn k) in match s with
 | One => tailStop k lin3e787_stop.CrossOne | Two => tailStop k lin3e787_stop.CrossTwo | Three => tailStop k lin3e787_stop.CrossThree | Four => tailStop k lin3e787_stop.CrossFour
 | Full => lin3v04_band.fullBand k (lastTurn k) /\ 5*y<2^pK k end.
Inductive rootKind := First | FirstOdd | Extra | Void | Low | Mid | High.
Definition pairU (e c:Z) : fl := mulU (zpU (upN (paired,0)) e) (upN (c,0)).
Definition pairD (e c:Z) : fl := mulD (zpD (dnN (paired,0)) e) (dnN (c,0)).
Definition topL (C:Z) : Z := if Z.even C then 1 else muL lam2.
Definition massY (k:nat) : Z := Yq k 20 5*N1.
Definition lowY (k:nat) : Z := cL20*4096*Yq k 20 5.
Definition underP (k:nat) (C L f:Z) : bool := leZ (pairU (C/2) ((1000*L+1)*massY k)) (powD2 k (f*N2)).
Definition aboveP (k:nat) (C L c m:Z) : bool := leZ (powU2 k c) (pairD (C/2) (m*L*lowY k)).
Definition limitP (k:nat) (C:Z) : bool := leZ (pairU (if Z.even C then C/2-1 else C/2) ((if Z.even C then muL lam2 else 1)*massY k)) (powD2 k N2).
Section Root.
Variable (k:nat).
Hypothesis K : (6<=k)%nat.
Lemma mass_nn : 0<=massY k. Proof. apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (y_pos k K))|vm_compute;discriminate]. Qed.
End Root.
End lin3y03_num.

Module lin3xi2_gone.
(* Row three after row two's extra visit when row three's marker 0 is gone at the added date h = thirdLength x: its price at marker 0 is over AP, and the
   toll may be paid or not. The bounds used: the price of marker 0 at h lies between 8.5 X and 64 X (AP is 8 X), and the first two markers at h-1 cost at
   most 5.5 X. *)
Import lin3e40_l3 lin3e41_tow lin3e9_unit lin3e11_dom lin3e27_geo lin3e39_inst lin3e227_upper lin3e83_law lin3e437_six lin3e554_source lin3e786_switch
 lin3e786_test lin3e570_row lin3e659_bound lin3e653_start lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4
 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w11_tests lin3w48_pow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation AP := lin3e9_unit.AP.
Local Opaque lam2 initialUpper lin3e699_pin.measured lin3e712_rest.previousGaps lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ horizonX
 horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA wideMarker valueAt rowPrice rowFund
 lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge lamT
 kapT lin3e549_second.basePrice thirdBase KU KL unitR tollL Z.pow cR base_power.
Lemma ap_room k j d r : (6<=k)%nat -> isRow k j d r -> 11*4^Z.of_nat (dP d)<=2*AP (dP d) /\ AP (dP d)<=8*4^Z.of_nat (dP d).
Proof.
 intros K (_ & _ & _ & Ep & _). rewrite Ep,(lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))).
 pose proof (size_pow _ (size_ge k j K)). lia.
Qed.
Local Open Scope nat_scope.
End lin3xi2_gone.

Module lin3xt7_root.
(* The three laws for an occupied root at an odd date have the premises lowBand (15 charge <= 112 X), midBand (112 X < 15 charge < 15 (8 X + 3 P + 12))
   and highBand (8 X + 3 P + 12 <= charge <= 16 X). They meet exactly: one of them holds whenever charge <= 16 X (occ_tri). *)
Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e697_power lin3e259_index lin3e92_crossz
 lin3i04_start lin3e699_guard lin3i20_start lin3w48_pow lin3w11_tests lin3w48_fast lin3y03_num.
Local Open Scope Z_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lowD := lin3e257_measured.lowD.
Theorem occ_tri k : (rootDate k mod 2=1)%nat ->
 chargeAt (lin3e41_tow.dP (lowD k 3)) (contact k)<=16*4^Z.of_nat (lin3e41_tow.dP (lowD k 3)) ->
 lin3x05_case.lowBand k \/ lin3w22_mid.midBand k \/ lin3w43_level.highBand k.
Proof.
 intros O H. unfold lin3x05_case.lowBand, lin3w22_mid.midBand, lin3e774_residue.middle, lin3w43_level.highBand, lin3e774_residue.scale. cbv zeta.
 revert H. generalize (chargeAt (lin3e41_tow.dP (lowD k 3)) (contact k)). intro a. generalize (4^Z.of_nat (lin3e41_tow.dP (lowD k 3))). intro X.
 generalize (Z.of_nat (lin3e41_tow.dP (lowD k 3))). intros P H.
 destruct (Z.le_gt_cases (15*a) (112*X)) as [A|A];[left;exact (conj O A)|right].
 destruct (Z.lt_ge_cases a (8*X+3*P+12)) as [B|B];[left;exact (conj A B)|right;exact (conj B H)].
Qed.
End lin3xt7_root.
