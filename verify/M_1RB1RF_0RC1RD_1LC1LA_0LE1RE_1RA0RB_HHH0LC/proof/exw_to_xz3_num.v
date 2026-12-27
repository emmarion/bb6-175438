(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e26_to_e485_digits
 e309_factors_to_numbers e30_to_e40_chk e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e445_to_i49_final e491_to_e706_join e499_to_e512_hit
 e516_to_e715_compare e697_to_e698_second e774_to_xf2_cut e83_to_e89_tokj ex1_to_ya1_cond exd_to_xx0_root w14_to_xf5_mark w22_to_xh1_guard
 x11_to_xx1_num xd0_to_zg_restnum xv7_to_ya4_miss1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3exw_seq.
(* power_step: the leading size A(k) = 2^(pK k) of a level satisfies A(k+1) = 2^11 A(k)^4. *)
Import lin3r_rules.
Notation pK := lin3e83_law.pK.
Lemma pK_nn k : (1<=k)%nat -> 0<=pK k.
Proof. intro K. pose proof (lin3exd_stop.pK_closed k K). assert (1<=4^Z.of_nat k) by (apply (Z.pow_le_mono_r 4 0);lia). lia. Qed.
Theorem power_step k : (1<=k)%nat -> 2^pK (S k)=2^11*(2^pK k)^4.
Proof.
 intro K. pose proof (pK_nn k K) as P. rewrite (lin3exd_stop.pK_succ k K). rewrite <-Z.pow_mul_r by lia. rewrite <-Z.pow_add_r by lia. f_equal. ring.
Qed.
End lin3exw_seq.

Module lin3xv1_date.
(* The root date stands before the last turn at every level k >= 7. The laws of the lifted stops ask rootDate k < lastTurn k. *)
Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e83_law lin3e223_place lin3e257_measured lin3e309_factors lin3e504_hist lin3e546_gate lin3e547_product
 lin3e555_order lin3e573_order lin3e669_origin lin3e671_law lin3e9_unit lin3w13_rootg lin3e227_upper.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation rootDate := lin3e671_law.rootDate.
Lemma pow_pos k : 0<2^pK k.
Proof. apply Z.pow_pos_nonneg;[lia|unfold pK;lia]. Qed.
Local Opaque pK Yq rootDate lin3e699_guard.lastTurn.
Lemma charge_mono k i j : (6<=k)%nat -> (i<=j)%nat -> lin3e699_guard.charge k i<=lin3e699_guard.charge k j.
Proof.
 intros K H. unfold lin3e699_guard.charge. pose proof (lin3exd_stop.meas_pos k 0 K) as P. unfold lin3e699_pin.measured in P.
 assert (Y:0<Yq k 20 5) by (rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (L:lam2^Z.of_nat (i+2)<=lam2^Z.of_nat (j+2)) by (apply Z.pow_le_mono_r;[reflexivity|lia]).
 apply (Z.mul_le_mono_nonneg_l _ _ (160*1021*256*1021) ltac:(lia)). apply Z.mul_le_mono_nonneg_l;[lia|exact L].
Qed.
Lemma mu_big a : 400<=a -> 160*1021*256*1021*lam2^4*68317413375*2^32*lam2^a<(muL lam2)^a.
Proof.
 intro A. assert (E:3^a*lam2^a<=(muL lam2)^a).
 { rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[vm_compute;discriminate|vm_compute;discriminate]. }
 assert (B:3^400<=3^a) by (apply Z.pow_le_mono_r;lia).
 assert (N:160*1021*256*1021*lam2^4*68317413375*2^32<3^400) by (vm_compute;reflexivity).
 assert (P:0<lam2^a) by (apply Z.pow_pos_nonneg;[reflexivity|(clear - A; lia)]).
 eapply Z.lt_le_trans;[|exact E]. apply Z.mul_lt_mono_pos_r;[exact P|(clear - A B N; lia)].
Qed.
Theorem root_before_stop k : (6<=k)%nat -> (rootDate k<lastTurn k)%nat.
Proof.
 intro K. destruct (Nat.lt_ge_cases (rootDate k) (lastTurn k)) as [H|H];[exact H|exfalso].
 destruct (lin3e699_bound.turn_spec k K) as (_ & Bad & _). unfold lin3e699_guard.turnsOK in Bad. apply Z.ltb_ge in Bad.
 destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as D.
 assert (Dn:(rootDate k<=Z.to_nat (2*a+1))%nat) by (rewrite D;destruct ev;lia).
 pose proof (charge_mono k (lastTurn k) (Z.to_nat (2*a+1)) K ltac:(lia)) as Ch.
 assert (Pa:0<2^pK k) by (exact (pow_pos k)).
 assert (Xp:0<lin3exf_root.XR k a) by (apply lin3exf_root.xr_pos;[exact K|lia]).
 destruct (lin3exg_class.win_periodx ev (2^pK k) (lin3exf_root.XR k a) Pa Xp W) as (W1 & _).
 unfold lin3e699_guard.charge in Ch at 2. replace (Z.of_nat (Z.to_nat (2*a+1)+2)) with (a+a+3) in Ch by lia.
 unfold lin3exf_root.XR,lin3e697_power.paired in W1. rewrite Z.pow_mul_l in W1.
 rewrite !Z.pow_add_r in Ch by (clear - A2 K R1;lia).
 pose proof (mu_big a ltac:(clear - A2 K R1;lia)) as M.
 assert (Y:0<Yq k 20 5) by (rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:((clear; lia)) ltac:((clear - K; lia)));(clear - A2 K R1; lia)).
 assert (P:0<lam2^a) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
 assert (E1:1<=4*lin3exg_edge.Ex) by (vm_compute;discriminate).
 set (u:=(muL lam2)^a) in *. set (v:=lam2^a) in *. set (Y0:=Yq k 20 5) in *. set (AA:=2^pK k) in *.
 assert (Vy:0<v*Y0) by (apply Z.mul_pos_pos;assumption).
 assert (U0:0<=u*(v*Y0)) by (apply Z.mul_nonneg_nonneg;[unfold u;apply Z.pow_nonneg;vm_compute;discriminate|lia]).
 assert (S1:u*(v*Y0)<=lam2*(68317413375*2^32*AA)).
 { eapply Z.le_trans;[|exact W1]. replace (4*lin3exg_edge.Ex*(u*v*Y0)) with ((4*lin3exg_edge.Ex)*(u*(v*Y0))) by ring.
   rewrite <-(Z.mul_1_l (u*(v*Y0))) at 1. apply Z.mul_le_mono_nonneg_r;[exact U0|exact E1]. }
 assert (S2:160*1021*256*1021*lam2^4*68317413375*2^32*v*(v*Y0)<u*(v*Y0)) by (apply Z.mul_lt_mono_pos_r;assumption).
 assert (S3:lam2*(68317413375*2^32)*AA<=lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^3)))).
 { apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|]. eapply Z.le_trans;[exact Bad|exact Ch]. }
 replace (lam2*(68317413375*2^32)*(160*1021*256*1021*(Y0*(v*v*lam2^3)))) with (160*1021*256*1021*lam2^4*68317413375*2^32*v*(v*Y0)) in S3 by ring.
 clear - S1 S2 S3. replace (lam2*(68317413375*2^32*AA)) with (lam2*(68317413375*2^32)*AA) in S1 by ring. exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ S2 (Z.le_trans _ _ _ S1 S3))).
Qed.
End lin3xv1_date.

Module lin3xx0_contact.
(* the 2-adic congruence of the odd root's contact, and the two thin sets it keeps away.
   contact_two_adic : 2^(8(C-1)) divides 3 contact + 1192 4^k + 23, C = rootDate k odd, every k >= 7. *)
(* ---- the real contact *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation pow4_two := lin3xx0_root.pow4_two.
Local Notation odd_rel := lin3xx0_root.odd_rel.
Local Notation C k := (lin3e671_law.rootDate k).
Local Notation contact := lin3x05_guard.contact.
Lemma kap_lin k c : (3<=k)%nat -> exists Cn,
 3*Cn=54*Z.of_nat (lin3e35_kap.PK k)+39-48*4^Z.of_nat (S (lin3e35_kap.PK k))-8*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))+2*4^Z.of_nat (S (2*lin3e35_kap.PK k+4)) /\
 lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*c=267911425*(255*(c-4-Cn)+10*lin3e35_hcr.crK k).
Proof. intro K. eexists. split. 2:{ unfold lin3e38_k2.kap2K. apply lin3e38_k2.kap2_form. } apply lin3e38_k2.CON_K. exact K. Qed.
Lemma lam_div a m g : 0<=a -> (2^(16*a) | m*lin3e27_geo.lam2^a*g).
Proof. intro A. rewrite (lin3ex5_tie.lam2_split a A). apply Z.divide_mul_l. apply Z.divide_mul_r. apply Z.divide_mul_l. apply Z.divide_refl. Qed.
Lemma ident x u Pn Q1 Q2 Q3 T CON cr : 3*CON=54*Pn+39-48*Q1-8*Q2+2*Q3 -> 3*Pn=46*u-16 -> cr=1020*T+17170*u-1819 ->
 255*(3*x+1192*u+23)=3*(255*(x-4-CON)+10*cr)-(12240*Q1+2040*Q2-510*Q3+30600*T).
Proof. intros. lia. Qed.
Lemma odd_window k : (6<=k)%nat -> (C k mod 2=1)%nat -> exists a,2<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (C k)=2*a+1.
Proof.
 intros K Odd. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (_ & Ra).
 exists a. split;[exact A2|]. split;[exact Ra|]. clear W. destruct ev.
 - exfalso. rewrite Dt in Odd. replace (2*a+0) with (2*a) in Odd by ring.
   rewrite Z2Nat.inj_mul in Odd by lia. change (Z.to_nat 2) with 2%nat in Odd. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Odd. discriminate.
 - rewrite Dt. lia.
Qed.
Lemma mm2 k : lin3e41_tow.dlam (lin3e257_measured.lowD k 3) = lin3e27_geo.lam2. Proof. reflexivity. Qed.
Lemma mm3 k : lin3e41_tow.dkap (lin3e257_measured.lowD k 3) = lin3e38_k2.kap2K k. Proof. reflexivity. Qed.
Lemma mm4 k : lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) (lin3e259_index.markerAt 2 (C k)) = contact k. Proof. reflexivity. Qed.
Lemma jz (c:nat) a : 0<=a -> Z.of_nat c=2*a+1 -> Z.of_nat (lin3e259_index.markerAt 2 c)=a+1 /\ (lin3e259_index.markerAt 2 c<=c)%nat /\ Z.of_nat (c-lin3e259_index.markerAt 2 c)=a.
Proof.
 intros A Cz. unfold lin3e259_index.markerAt. assert (E:(c=2*Z.to_nat a+1)%nat) by lia. subst c.
 replace (2-2+(2*Z.to_nat a+1+1)/2)%nat with (Z.to_nat a+1)%nat. 2:{ replace (2*Z.to_nat a+1+1)%nat with ((Z.to_nat a+1)*2)%nat by lia. rewrite Nat.div_mul by lia. reflexivity. }
 lia.
Qed.
Lemma t1 k : (3<=k)%nat -> lin3e41_tow.LvD (lin3e257_measured.lowD k 3).
Proof. intro K. exact (lin3e255_tick.root_ok k (k+5) (k+6) 3 K). Qed.
Lemma t2 k : (3<=k)%nat -> (lin3e259_index.markerAt 2 (C k)<=C k)%nat ->
 lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) (lin3e259_index.markerAt 2 (C k)))
 = lin3e555_order.gainAt (lin3e41_tow.dlam (lin3e257_measured.lowD k 3)) (C k) (lin3e259_index.markerAt 2 (C k)) * lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0).
Proof. intros K L. exact (lin3e573_order.mass_mark (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (C k) _ (t1 k K) L). Qed.
Lemma t3 k : lin3e573_order.capital (lin3e257_measured.lowD k 3) (contact k) = (lin3e27_geo.lam2-1)*contact k+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite mm2,mm3. reflexivity. Qed.
Lemma cap_div k a : (6<=k)%nat -> 0<=a -> Z.of_nat (C k)=2*a+1 -> (2^(16*a) | lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*contact k).
Proof.
 intros K A Cz. destruct (jz (C k) a A Cz) as (Jz & Le & Cj).
 pose proof (t2 k ltac:(lia) Le) as M. rewrite mm4,t3,mm2 in M. unfold lin3e555_order.gainAt in M. rewrite Cj in M.
 rewrite Z.add_comm,M. apply lam_div. exact A.
Qed.
Theorem contact_two_adic k : (6<=k)%nat -> (C k mod 2=1)%nat -> (2^(8*(Z.of_nat (C k)-1)) | 3*contact k+1192*4^Z.of_nat k+23).
Proof.
 intros K Odd. destruct (odd_window k K Odd) as (a & A2 & Ra & Cz). rewrite Cz. replace (8*(2*a+1-1)) with (16*a) by ring.
 pose proof (cap_div k a K ltac:(lia) Cz) as D1.
 destruct (kap_lin k (contact k) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=lin3e83_law.pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;(clear - A2 D1 PKz Pb Pu Ra;lia). - apply G;(clear - A2 D1 PKz Pb Pu Ra;lia). - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*contact k+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*contact k+1192*4^Z.of_nat k+23)=3*(255*(contact k-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply odd_rel;[(clear - A2 B Big D1 D2 PKz Pb Pu Ra;lia)|reflexivity]].
Qed.

(* ---- the two thin sets, for the real contact *)
Local Notation P k := (lin3e223_place.upperP k).
Lemma upper_u k : (3<=k)%nat -> 3*Z.of_nat (P k)=184*4^Z.of_nat k-40.
Proof. intro K. pose proof (lin3e38_k2.P_u k K) as Pu. unfold lin3e223_place.upperP,lin3e20_zone.Pnx. lia. Qed.
Lemma two_room k : (6<=k)%nat -> (C k mod 2=1)%nat -> 0<=8*(Z.of_nat (C k)-1)<=2*Z.of_nat (P k)+5.
Proof.
 intros K Odd. destruct (odd_window k K Odd) as (a & A2 & Ra & Cz). rewrite Cz.
 assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia.
Qed.
Theorem contact_below_far k : (6<=k)%nat -> (C k mod 2=1)%nat ->
 2^(8*(Z.of_nat (C k)-1))<=Z.abs (3*(15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k))+38400*4^Z.of_nat k+7860).
Proof.
 intros K Odd. pose proof (two_room k K Odd) as R. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
 apply (lin3xx0_root.below_far (8*(Z.of_nat (C k)-1)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (upper_u k ltac:(lia))|exact (contact_two_adic k K Odd)].
Qed.
Theorem contact_toll_far k : (6<=k)%nat -> (C k mod 2=1)%nat ->
 2^(8*(Z.of_nat (C k)-1))<=Z.abs (3*(lin3e227_upper.tollL (P k)-contact k)-640*4^Z.of_nat k-123).
Proof.
 intros K Odd. pose proof (two_room k K Odd) as R. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 apply (lin3xx0_root.toll_far (8*(Z.of_nat (C k)-1)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (upper_u k ltac:(lia))| |exact (contact_two_adic k K Odd)].
 unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia.
Qed.
(* in words: 15 A is never within W of 512 X, and the contact never within W' below the toll, once 3 W + 38400 4^k + 7860 (resp. 3 W' + 640 4^k + 123) is below 2^(8(C-1)) *)
Theorem contact_not_near k W : (6<=k)%nat -> (C k mod 2=1)%nat -> 0<=W -> 3*W+38400*4^Z.of_nat k+7860<2^(8*(Z.of_nat (C k)-1)) ->
 W<Z.abs (15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k)).
Proof.
 intros K Odd W0 H. pose proof (contact_below_far k K Odd) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (Z.abs (15*lin3e772_index.chargeAt (P k) (contact k)-512*lin3e774_residue.scale (P k)))) as [L|L];[exact L|exfalso]. lia.
Qed.
Theorem contact_not_toll k W : (6<=k)%nat -> (C k mod 2=1)%nat -> 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(8*(Z.of_nat (C k)-1)) ->
 contact k<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-contact k.
Proof.
 intros K Odd W0 H L. pose proof (contact_toll_far k K Odd) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-contact k)) as [M|M];[exact M|exfalso]. lia.
Qed.
End lin3xx0_contact.

Module lin3xx3_num.
(* integer facts for the odd root above 512 X.  Pure integers, no machine, no level.
   below_div   : the number N = 3 (15 A - 512 X) + 38400 4^k + 7860 is a multiple of 2^V when 2^V divides 3 x + 1192 4^k + 23 (N = 60 E - 1536 X).
   window_split: a window of lin3xx3_deep.deep_window, divided by 4^t: 15 A - 512 X within 160 4^f of 8 4^(P-2t) (2t <= P), or below 15 4^f + 58 (2t > P).
   above_exact : a multiple N of 2^V, |N| >= 2^V, with D within 160 F of 2^s: then s >= V and D = 2^s - 12800 u - 2620 exactly (one point). *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Lemma below_div V k P x : 0<=V<=2*P+9 -> 0<=P -> 3*P=184*4^k-40 -> (2^V | 3*x+1192*4^k+23) -> (2^V | 3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860).
Proof.
 intros Vb P0 Pu E. replace (3*(15*(12*P+16+4*x)-512*4^P)+38400*4^k+7860) with (60*(3*x+1192*4^k+23)-3*2^(2*P+9)).
 - apply Z.divide_sub_r;[apply Z.divide_mul_r;exact E|apply lin3xx0_root.div_pow2;lia].
 - rewrite Z.pow_add_r,<-lin3xx0_root.pow4_two by lia. change (2^9) with 512. lia.
Qed.
Lemma window_split P f t D : (t<P)%nat -> 8*scale (P-t)-160*scale (f+t)<scale t*D<8*scale (P-t)+15*scale f+50 ->
 ((2*t<=P)%nat /\ 8*scale (P-2*t)-160*scale f<D<8*scale (P-2*t)+160*scale f) \/ ((P<2*t)%nat /\ D<15*scale f+58).
Proof.
 intros T (Lo & Hi). pose proof (lin3e774_residue.scale_pos t) as T0. pose proof (lin3e774_residue.scale_pos f) as F0.
 rewrite (lin3e774_residue.scale_add f t) in Lo. destruct (le_lt_dec (2*t) P) as [L|L].
 - left. split;[exact L|]. assert (E:scale (P-t)=scale t*scale (P-2*t)) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). rewrite E in Lo,Hi.
   set (y:=scale t) in *. set (Y:=scale (P-2*t)) in *. set (F:=scale f) in *. split.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. lia.
   + apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
 - right. split;[exact L|]. pose proof (lin3xu9_mark.scale_mono (P-t) t ltac:(lia)) as M. set (y:=scale t) in *. set (F:=scale f) in *.
   apply (Z.mul_lt_mono_pos_l y);[exact T0|]. assert (15*F+50<=y*(15*F+50)) by nia. nia.
Qed.
Lemma above_exact V s D u F N : 0<=V -> 0<=s -> 0<=u -> 0<=F -> N=3*D+38400*u+7860 -> (2^V | N) -> 2^V<=Z.abs N -> 2^s-160*F<D<2^s+160*F ->
 4*(3*(160*F+12800*u+2620))<2^V -> V<=s /\ D=2^s-12800*u-2620.
Proof.
 intros V0 S0 U0 F0 En Dv Ab W Sm. pose proof (Z.pow_pos_nonneg 2 s ltac:(lia) S0) as Sp. pose proof (Z.pow_pos_nonneg 2 V ltac:(lia) V0) as Vp.
 set (e:=D-(2^s-12800*u-2620)).
 destruct (Z_le_gt_dec V s) as [L|L].
 - split;[exact L|]. assert (D1:(2^V | 3*e)).
   { replace (3*e) with (N-3*2^s) by (unfold e;lia). apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r;apply lin3ex5_tie.pow2_div;lia]. }
   apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]]. destruct D1 as (c & Ec).
   destruct (Z.lt_trichotomy c 0) as [C|[C|C]].
   + assert (c*2^V<= -1*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). unfold e in Ec. lia.
   + subst c. unfold e in Ec. lia.
   + assert (1*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). unfold e in Ec. lia.
 - exfalso. assert (Two:2^V=2*2^s \/ 4*2^s<=2^V).
   { destruct (Z.eq_dec V (s+1)) as [E|E];[left;rewrite E,Z.pow_add_r by lia;change (2^1) with 2;ring|right].
     replace V with (2+(V-s-2)+s) by ring. rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 2 (V-s-2) ltac:(lia) ltac:(lia)). change (2^2) with 4. nia. }
   destruct Dv as (c & Ec).
   assert (Np:0<N) by lia.
   destruct (Z_le_gt_dec c 0) as [C|C];[assert (c*2^V<=0) by (apply Z.mul_nonpos_nonneg;lia);lia|].
   destruct (Z_le_gt_dec c 1) as [C1|C1].
   + assert (c=1) by lia. subst c. lia.
   + assert (2*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
End lin3xx3_num.

Module lin3xx4_even.
(* The 2-adic congruence of the root's contact at an even date.
   contact_two_adic_even : C = rootDate k even: 2^(8C) divides 3 contact + 1192 4^k + 23   (C = 2a, marker a, a dates of lam2 = 2^16 1021^2).
   contact_not_toll_even : the contact is never within W of the toll from below when 3 W + 640 4^k + 123 < 2^(8C). *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation C k := (lin3e671_law.rootDate k).
Local Notation contact := lin3x05_guard.contact.
Local Notation P k := (lin3e223_place.upperP k).
Lemma even_window k : (6<=k)%nat -> (C k mod 2=0)%nat -> exists a,2<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (C k)=2*a.
Proof.
 intros K Ev. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (_ & Ra).
 exists a. split;[exact A2|]. split;[exact Ra|]. clear W. destruct ev.
 - rewrite Dt. clear - A2;lia.
 - exfalso. rewrite Dt in Ev. replace (2*a+1) with (2*a+1) in Ev by ring.
   assert (E:(Z.to_nat (2*a+1)=2*Z.to_nat a+1)%nat) by lia. rewrite E in Ev.
   rewrite Nat.add_comm,Nat.mul_comm,Nat.Div0.mod_add in Ev. discriminate.
Qed.
Lemma jz_even (c:nat) a : 0<=a -> Z.of_nat c=2*a -> (lin3e259_index.markerAt 2 c<=c)%nat /\ Z.of_nat (c-lin3e259_index.markerAt 2 c)=a.
Proof.
 intros A Cz. unfold lin3e259_index.markerAt. assert (E:(c=2*Z.to_nat a)%nat) by lia. subst c.
 replace (2-2+(2*Z.to_nat a+1)/2)%nat with (Z.to_nat a)%nat. 2:{ rewrite Nat.sub_diag,Nat.add_0_l. apply (Nat.div_unique _ _ _ 1);lia. }
 lia.
Qed.
Lemma cap_div_even k a : (6<=k)%nat -> 0<=a -> Z.of_nat (C k)=2*a -> (2^(16*a) | lin3e38_k2.kap2K k+(lin3e27_geo.lam2-1)*contact k).
Proof.
 intros K A Cz. destruct (jz_even (C k) a A Cz) as (Le & Cj).
 pose proof (lin3xx0_contact.t2 k ltac:(lia) Le) as M. rewrite lin3xx0_contact.mm4,lin3xx0_contact.t3,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M. rewrite Cj in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. exact A.
Qed.
Theorem contact_two_adic_even k : (6<=k)%nat -> (C k mod 2=0)%nat -> (2^(8*Z.of_nat (C k)) | 3*contact k+1192*4^Z.of_nat k+23).
Proof.
 intros K Ev. destruct (even_window k K Ev) as (a & A2 & Ra & Cz). rewrite Cz. replace (8*(2*a)) with (16*a) by ring.
 pose proof (cap_div_even k a K ltac:(lia) Cz) as D1.
 destruct (lin3xx0_contact.kap_lin k (contact k) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=lin3e83_law.pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*lin3e83_law.pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;(clear - D1;lia)).
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;(clear - A2 D1 PKz Pb Ra;lia). - apply G;lia. - apply G;(clear - A2 D1 PKz Pb Pu Ra;lia). - apply lin3ex5_tie.pow2_div. lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*contact k+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*contact k+1192*4^Z.of_nat k+23)=3*(255*(contact k-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[(clear - A2 B Big D1 D2 PKz Pb Pu Ra;lia)|reflexivity]].
Qed.
Lemma two_room_even k : (6<=k)%nat -> (C k mod 2=0)%nat -> 0<=8*Z.of_nat (C k)<=2*Z.of_nat (P k)+5.
Proof.
 intros K Ev. destruct (even_window k K Ev) as (a & A2 & Ra & Cz). rewrite Cz.
 assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia.
Qed.
Theorem contact_toll_far_even k : (6<=k)%nat -> (C k mod 2=0)%nat ->
 2^(8*Z.of_nat (C k))<=Z.abs (3*(lin3e227_upper.tollL (P k)-contact k)-640*4^Z.of_nat k-123).
Proof.
 intros K Ev. pose proof (two_room_even k K Ev) as R. pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 apply (lin3xx0_root.toll_far (8*Z.of_nat (C k)) (Z.of_nat k) (Z.of_nat (P k)) (contact k));[lia|lia|lia|lia|exact (lin3xx0_contact.upper_u k ltac:(lia))| |exact (contact_two_adic_even k K Ev)].
 unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia.
Qed.
Theorem contact_not_toll_even k W : (6<=k)%nat -> (C k mod 2=0)%nat -> 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(8*Z.of_nat (C k)) ->
 contact k<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-contact k.
Proof.
 intros K Ev W0 H L. pose proof (contact_toll_far_even k K Ev) as F. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(clear;lia) ltac:(clear - K;lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-contact k)) as [M|M];[exact M|exfalso]. lia.
Qed.
End lin3xx4_even.

Module lin3xz3_num.
(* The even band AP .. 8.67 X has no thin set.  Integers only.
   adicAt P f y : the price y of a row of size P is -w modulo 2^V, 3 | 3 w, 19 P <= 3 w <= P^2, and 2^V is large against the floor 4^f (lin3xx3_fit.floorOK), 4^f against P^2.
   sliver_empty : no price between AP and 8 X + 11 P + 95;   below_empty : none with 512 X - 40 4^f < 15 A <= 512 X;
   above_empty  : where the whole train does not fall (lin3xx3_deep.deep_window) there is no price either. *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition adicAt (P f:nat) (y:Z) : Prop := lin3xx3_fit.floorOK P f /\ exists V w,0<=V<=2*Z.of_nat P /\ (2^V | 3*y+3*w) /\ 19*Z.of_nat P<=3*w<=Z.of_nat P*Z.of_nat P /\ 1000*scale f<=2^V /\ Z.of_nat P*Z.of_nat P<=scale f.
Lemma small_zero D n : (D | n) -> -D<n<D -> n=0.
Proof. intros (c & E) B. destruct (Z.lt_trichotomy c 0) as [C|[C|C]];[exfalso;nia|subst c;lia|exfalso;nia]. Qed.
Lemma four_mod5 n : exists q,4^Z.of_nat n=5*q+1 \/ 4^Z.of_nat n=5*q+4.
Proof.
 induction n as [|n (q & [E|E])];[exists 0;left;reflexivity| |];rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;rewrite E.
 - exists (4*q). right. ring. - exists (4*q+3). left. ring.
Qed.
Lemma pow_div V n : 0<=V<=2*Z.of_nat n -> (2^V | 4^Z.of_nat n).
Proof. intro H. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. Qed.
Section Num.
Variables (P f:nat) (y:Z).
Hypothesis Ad : adicAt P f y.
Local Notation X := (4^Z.of_nat P).
Theorem sliver_empty : ~(8*X-3*Z.of_nat P-12<y<8*X+11*Z.of_nat P+95).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B. pose proof (lin3e774_residue.scale_pos f) as F0.
 assert (P5:512<=Z.of_nat P) by lia.
 assert (D2:(2^V | 3*y+3*w-24*X)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,pow_div;exact Vb]).
 assert (Pp:512*Z.of_nat P<=Z.of_nat P*Z.of_nat P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (small_zero _ _ D2 ltac:(lia)). lia.
Qed.
Local Notation E := (15*chargeAt P y-512*X).
Local Notation D0 w := (60*w-180*Z.of_nat P-240).
Lemma shift w : E+D0 w=20*(3*y+3*w)-512*X.
Proof. unfold lin3e772_index.chargeAt. ring. Qed.
Lemma not_zero w : 20*(3*y+3*w)-512*X<>0.
Proof. destruct (four_mod5 P) as (q & [Q|Q]);rewrite Q;lia. Qed.
Lemma far V w : 0<=V<=2*Z.of_nat P -> (2^V | 3*y+3*w) -> (2^V | E+D0 w).
Proof. intros Vb Dv. rewrite shift. apply Z.divide_sub_r;apply Z.divide_mul_r;[exact Dv|exact (pow_div _ _ Vb)]. Qed.
Theorem below_empty : ~(512*X-40*scale f<15*chargeAt P y<=512*X).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B. pose proof (lin3e774_residue.scale_pos f) as F0.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. pose proof (small_zero _ _ Fr ltac:(lia)). lia.
Qed.
Theorem above_empty t : (t<P)%nat -> 0<E -> ~(8*scale (P-t)-160*scale (f+t)<scale t*E<8*scale (P-t)+15*scale f+50).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T E0 B. pose proof (lin3e774_residue.scale_pos f) as F0. assert (P5:512<=Z.of_nat P) by lia.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. 
 assert (Dp:0<D0 w) by lia. assert (Dl:D0 w<=20*scale f) by lia.
 destruct (lin3xx3_num.window_split P f t E T B) as [(T2 & Lo & Hi)|(_ & Sl)].
 2:{ pose proof (small_zero _ _ Fr ltac:(lia)). lia. }
 set (Y:=8*scale (P-2*t)) in *.
 assert (Ys:Y=2^(2*Z.of_nat (P-2*t)+3)) by (unfold Y,lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by (clear - Dv E0 F1 Fr Nz Vb W1;lia);rewrite Z.pow_add_r by (clear - Dv E0 F1 Fr Nz Vb W1;lia);change (2^3) with 8;ring).
 destruct (Z_le_gt_dec V (2*Z.of_nat (P-2*t)+3)) as [L|L].
 - assert (Dy:(2^V | E+D0 w-Y)) by (apply Z.divide_sub_r;[exact Fr|rewrite Ys;apply lin3ex5_tie.pow2_div;lia]).
   pose proof (small_zero _ _ Dy ltac:(clear - Dl Dp Dv Dy F1 Fr Hi Lo Nz Sm Sq Vb W1 Y Ys;lia)) as Zz. rewrite shift in Zz.
   destruct (lin3xx1_num.four_mod3 (Z.of_nat P) ltac:(lia)) as (a & Ea). destruct (lin3xx1_num.four_mod3 (Z.of_nat (P-2*t)) ltac:(lia)) as (b & Eb).
   unfold Y,lin3e774_residue.scale in Zz. clear - Dp Dv Dy E0 Ea Eb F1 Fr Nz Vb W1 Y Zz;lia.
 - destruct Fr as (c & Ec). assert (C1:1<=c) by (destruct (Z_le_gt_dec c 0) as [C|C];[exfalso;assert (c*2^V<=0) by (apply Z.mul_nonpos_nonneg;(clear - C Dv Vb;lia));(clear - Dp Dv E0 Ec F1 H Nz Vb W1;lia)|(clear - C Dv;lia)]).
   assert (1*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;(clear - C1 Dv Vb;lia)).
   assert (Two:2*Y<=2^V) by (rewrite Ys;replace (2*2^(2*Z.of_nat (P-2*t)+3)) with (2^(1+(2*Z.of_nat (P-2*t)+3))) by (rewrite Z.pow_add_r by lia;reflexivity);apply Z.pow_le_mono_r;lia).
   clear - Dl Dv Ec F1 H Hi Nz Sm Sq Two Vb Y;lia.
Qed.
End Num.
End lin3xz3_num.
