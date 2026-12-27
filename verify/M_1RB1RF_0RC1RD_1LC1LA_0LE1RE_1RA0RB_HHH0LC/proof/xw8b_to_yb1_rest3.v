(* 17 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d28_to_d44_partial
 d31_to_e16_pi d40_to_r20_jumpc e103_to_xv8_ftr e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e16_to_e16_chk e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget
 e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e307_to_xi2_seed e30_to_e40_chk e313_to_e593_input e318_to_e675_turn
 e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e40_to_e108_tow e426_to_f44_endv
 e437_to_e566_core e445_to_i49_final e448_to_f23_slots e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e516_to_e715_compare
 e522_to_e566_weight e544_to_h24_row e547_to_h17_limit e558_to_h89_step e565_to_exv_law e570_to_e617_path e577_to_h36_gate e586_to_e762_edge
 e610_to_h07_all e629_to_e636_short e630_to_e674_lift e644_to_e648_wide e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_h22_four e713_to_e722_cap e714_to_x04_gap e724_to_f80_f23_bottom e732_to_v12_mid
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e741_to_v11_wordall e74_to_e196_spill e764_to_xy4_read e766_to_xt2_walk e774_to_xf2_cut
 e774_to_xu8_good e775_law_to_law e775_to_xu2_fall e83_to_e89_tokj e84_to_e714_step ex6_to_h24_blank ex6u_to_xb1_scan ex6u_to_xt1_lroot
 ex6u_to_xt1_lscan ex6u_to_xy2_mid ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core exv_to_xy0_read exw_to_xz3_num f17_to_h93_rows
 h92_to_x75_band i03_to_zf0_contact i04_to_w08_occ i04_to_x47_face i24_to_x05_three i42_to_xy3_slot m1_to_m2_reent r13_to_r13_tlaw v07_to_xb8_zeron
 v18_to_w43_level w22_to_xh1_guard x11_to_xt2_root x11_to_xv9_layers x11_to_xx1_num x28_to_ya7_exit x48_to_xw8b_two xd0_to_zg_restnum xf1_to_xz3_deep
 xi2_to_xt2_prod xv5_to_ya6_two xv7_to_ya4_miss1 xv7_to_ya6_class xv9_to_xw4b_read xv9_to_xx3_high xw2_to_xw2_room xx3_to_xz4_read ya6_one_to_three.
From L3 Require lin3xw8b_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation lam2 := lin3e27_geo.lam2.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.

Module lin3xw8b_cover.
(* GAP_cell_thin7: the root contacts at C = 3 mod 4 with 399.9 X < 15 A <= 472 X whose rest lies in the thin set lin3xw8b_num.thin7.
   lin3xx1_cover.cell_thin7_empty shows that there are none. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3h15_e504_hist.due lin3xw8b_num.thinF.
Section Gaps7.
Variable k : nat.
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Definition GAP_cell_thin7 : Prop := rootDate k mod 4=3 /\ (3999*X<150*A /\ 15*A<=472*X)%Z /\ lin3xw8b_num.thin7 (upperP k) (lin3xw8_root.restAt k).
End Gaps7.
End lin3xw8b_cover.

Module lin3xx1_rest.
(* The rest at the root in closed form, and its 2-adic residue.
   value_two_adic : every root value valueAt (lowD k 3) (due k 0) u j with 16 (u - j) <= pK has 2^(16(u-j)) | 3 value + 1192 4^k + 23 (lin3xx0_contact.contact_two_adic is the case u = C, j = (C+1)/2).
   rest_form      : at C = 3 mod 4 with 24 X < A and 15 A <= 472 X (A = 12P + 16 + 4x, X = 4^P), the cascade of rung 0 does not move (n = P), and
                    restAt k = 1024 X^2 - 128 X (x - b) - 32 X + b + 4c + 9P + 14 > 0, where b, c are the root's prices exitPay k (2d+1) (d+1), exitPay k (2d+2) (d+1), C = 2d + 3.
   rest_two_adic  : so 2^(8(C-3)) divides 3 restAt k + 4304 4^k + 433.  Proved. *)
Import Znumtheory lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e668_law lin3e557_fields lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
Local Open Scope Z_scope.
Local Notation val k u j := (lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u j).
Lemma t2g k u j : (6<=k)%nat -> (j<=u)%nat ->
 lin3e573_order.capital (lin3e257_measured.lowD k 3) (val k u j)=lin3e555_order.gainAt (lin3e41_tow.dlam (lin3e257_measured.lowD k 3)) u j*lin3e573_order.capital (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0).
Proof. intros K J. exact (lin3e573_order.mass_mark (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u j (lin3xx0_contact.t1 k ltac:(lia)) J). Qed.
Lemma t3g k u j : lin3e573_order.capital (lin3e257_measured.lowD k 3) (val k u j)=(lam2-1)*val k u j+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite lin3xx0_contact.mm2,lin3xx0_contact.mm3. reflexivity. Qed.
Lemma cap_gen k u j : (6<=k)%nat -> (j<=u)%nat -> (2^(16*Z.of_nat (u-j)) | lin3e38_k2.kap2K k+(lam2-1)*val k u j).
Proof.
 intros K J. pose proof (t2g k u j K J) as M. rewrite t3g,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. lia.
Qed.
Theorem value_two_adic k u j : (6<=k)%nat -> (j<=u)%nat -> 16*Z.of_nat (u-j)<=lin3e83_law.pK k ->
 (2^(16*Z.of_nat (u-j)) | 3*val k u j+1192*4^Z.of_nat k+23).
Proof.
 intros K J Ra. set (a:=Z.of_nat (u-j)) in *. pose proof (cap_gen k u j K J) as D1. fold a in D1.
 destruct (lin3xx0_contact.kap_lin k (val k u j) ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (PbK k)=lin3e83_law.pK k+1) by (unfold PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (PK k)=2*lin3e83_law.pK k+2) by (unfold PK,lin3e83_law.pK;(clear - D1 a;lia)).
 set (B:=12240*4^Z.of_nat (S (PK k))+2040*4^Z.of_nat (S (2*PK k+3))-510*4^Z.of_nat (S (2*PK k+4))+30600*2^Z.of_nat (PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;(clear - D1 PKz Pb Pu Ra a;lia). - apply G;lia. - apply G;(clear - D1 PKz Pb Pu Ra a;lia). - apply lin3ex5_tie.pow2_div. clear - D1 PKz Pb Pu Ra a;lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*val k u j+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*val k u j+1192*4^Z.of_nat k+23)=3*(255*(val k u j-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[(clear - B Big D1 D2 PKz Pb Pu a;lia)|reflexivity]].
Qed.
Lemma exit_val k Q j : (6<=k)%nat -> lin3e505_pay.exitPay k Q j=val k Q j.
Proof. intro K. rewrite (lin3e669_origin.bottom_price k Q j K). exact (eq_sym (lin3e505_pay.mark_out k Q j K)). Qed.
(* ---- the closed form of the rest *)
Lemma seek_neg p T v : T<0 -> lin3e775_clock.seek (S p) T v=(S p,T,v).
Proof. intro H. cbn [lin3e775_clock.seek]. destruct (Z.ltb_spec T 0);[reflexivity|lia]. Qed.
Lemma seek_any n T v : (1<=n)%nat -> T<0 -> lin3e775_clock.seek n T v=(n,T,v).
Proof. intros N H. destruct n as [|p];[lia|exact (seek_neg p T v H)]. Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variable k : nat.
Local Notation P := (upperP k).
Local Notation C := (rootDate k).
Local Notation x := (lin3x05_guard.contact k).
Local Notation X := (4^Z.of_nat P).
Local Notation d := (rootAge (S (finalCall C))).
Local Notation b := (lin3e505_pay.exitPay k (2*d+1) (S d)).
Local Notation c := (lin3e505_pay.exitPay k (2*d+2) (S d)).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Local Opaque lin3h15_e505_pay.exitPay lin3e671_law.rootDate lin3x05_guard.contact upperP lin3e720_land.slots lin3e573_order.valueAt.
Theorem rest_form : (6<=k)%nat -> (C mod 4=3)%nat -> 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 Z.of_N (lin3xw8_root.restAt k)=restForm /\ 0<restForm.
Proof.
 intros K M Lo Hi.
 assert (Ls:lin3e775_seed.lowStart P x<0) by (clear - Lo;unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
 assert (Odd:(C mod 2=1)%nat) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k C K Dt L12 M) as (_ & (B0 & B1 & _) & (C0 & C1 & _)).
 pose proof (lin3i24_root.third_slots k C ltac:(lia) L12 M) as S3. cbv zeta in S3.
 pose proof (proj1 Rg) as Big. destruct (lin3zg_restnum.rest_num P b c x RA B0 C0 X0 Lo Hi) as (Fm & Pos).
 change (Z.of_N (lin3e720_law.placed k (S (finalCall C)))-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)=restForm) in Fm. change (0<restForm) in Pos.
 split;[|exact Pos].
 unfold lin3xw8_root.restAt. rewrite S3. unfold lin3xu2_core.cascade,lin3e775_law.priceSeek.
 rewrite (seek_any P _ _ ltac:(lia) Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r.
 rewrite Z2N.id by (clear - Fm Pos;lia). exact Fm.
Qed.
End Rest.
(* the window of the odd root date, with both bounds of lin3exg_class.a_range *)
Lemma odd_window2 k : (6<=k)%nat -> (rootDate k mod 2=1)%nat -> exists a,20*Z.of_nat k+290<=a /\ 16*a+18<=lin3e83_law.pK k /\ Z.of_nat (rootDate k)=2*a+1.
Proof.
 intros K Odd. destruct (lin3exg_class.rwinx_exists k K) as (a & ev & A2 & W).
 pose proof (lin3exg_class.date_of_window k a ev K ltac:(lia) W) as Dt. destruct (lin3exg_class.a_range k a ev K ltac:(lia) W) as (Ra0 & Ra).
 exists a. split;[exact Ra0|]. split;[exact Ra|]. clear W. destruct ev.
 - exfalso. rewrite Dt in Odd. replace (2*a+0) with (2*a) in Odd by ring.
   rewrite Z2Nat.inj_mul in Odd by lia. change (Z.to_nat 2) with 2%nat in Odd. rewrite Nat.mul_comm,Nat.Div0.mod_mul in Odd. discriminate.
 - rewrite Dt. lia.
Qed.
Theorem rest_two_adic k : (6<=k)%nat -> (rootDate k mod 4=3)%nat ->
 let d:=rootAge (S (finalCall (rootDate k))) in Z.of_nat (rootDate k)=2*Z.of_nat d+3 /\ 20*Z.of_nat k+289<=Z.of_nat d /\ 16*Z.of_nat d+34<=lin3e83_law.pK k /\
 (2^(16*Z.of_nat d) | 3*restForm k+4304*4^Z.of_nat k+433).
Proof.
 intros K M d. pose proof (lin3x05_one.root_large k K) as L12.
 assert (Odd:(rootDate k mod 2=1)%nat) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3e722_price.last_dates (rootDate k) L12 M) as (D2 & CE). fold d in D2,CE.
 destruct (odd_window2 k K Odd) as (a & A0 & Ra & Cz).
 assert (Da:Z.of_nat d+1=a) by lia.
 split;[lia|]. split;[lia|]. split;[lia|].
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 assert (Vb:(2^(16*Z.of_nat d) | 3*lin3e505_pay.exitPay k (2*d+1) (S d)+1192*4^Z.of_nat k+23)).
 { rewrite exit_val by lia. pose proof (value_two_adic k (2*d+1) (S d) K ltac:(lia) ltac:(lia)) as T. replace (2*d+1-S d)%nat with d in T by lia. exact T. }
 assert (Vc:(2^(16*Z.of_nat d) | 3*lin3e505_pay.exitPay k (2*d+2) (S d)+1192*4^Z.of_nat k+23)).
 { rewrite exit_val by lia. pose proof (value_two_adic k (2*d+2) (S d) K ltac:(lia) ltac:(lia)) as T. replace (2*d+2-S d)%nat with (S d) in T by lia.
   apply (Z.divide_trans _ (2^(16*Z.of_nat (S d))));[|exact T]. rewrite Nat2Z.inj_succ. replace (16*Z.succ (Z.of_nat d)) with (16*Z.of_nat d+16) by lia.
   rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 assert (Vx:(2^(16*Z.of_nat d) | 4^Z.of_nat (upperP k))).
 { clear - Pz Ra Da A0. generalize dependent (Z.of_nat (upperP k)). intros z Pz. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. }
 unfold restForm. fold d.
 set (b:=lin3e505_pay.exitPay k (2*d+1) (S d)) in *. set (c:=lin3e505_pay.exitPay k (2*d+2) (S d)) in *. set (X:=4^Z.of_nat (upperP k)) in *.
 replace (3*(1024*(X*X)-128*X*(lin3x05_guard.contact k-b)-32*X+b+4*c+9*Z.of_nat (upperP k)+14)+4304*4^Z.of_nat k+433)
  with (X*(3*(1024*X-128*(lin3x05_guard.contact k-b)-32))+(3*b+1192*4^Z.of_nat k+23)+4*(3*c+1192*4^Z.of_nat k+23)) by (clear - Pu;lia).
 apply Z.divide_add_r;[apply Z.divide_add_r|].
 - apply Z.divide_mul_l. exact Vx.
 - exact Vb.
 - apply Z.divide_mul_r. exact Vc.
Qed.
End lin3xx1_rest.

Module lin3xx1_cover.
(* The thin set of the collision cell holds no real level.
   cell_thin7_empty : lin3xw8b_cover.GAP_cell_thin7 k is false for every k >= 6 (the rest is lin3xx1_rest.restForm, positive, with the 2-adic residue of
   lin3xx1_rest.rest_two_adic; lin3xx1_num.thin7_none then misses every window).
   contact_class : the exact form of 15 A - 512 X at an odd root date. *)
Import Znumtheory lin3e223_place lin3e671_law lin3e221_loop lin3e20_zone lin3e35_kap.
Local Open Scope Z_scope.
Lemma size_ok k d : (6<=k)%nat -> 20*Z.of_nat k+289<=d ->
 12*lin3xw8b_num.thinF (upperP k)+16000*4^Z.of_nat k+5000<2^(2*(8*d)).
Proof.
 intros K D. pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 set (u:=4^Z.of_nat k) in *. set (p:=Z.of_nat (upperP k)) in *.
 assert (U1:4<=u) by (unfold u;pose proof (Z.pow_le_mono_r 4 1 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 assert (U2:4*u<=u^2) by (rewrite Z.pow_2_r;apply Z.mul_le_mono_nonneg_r;lia).
 assert (Lm:Z.of_nat (lin3e714_train.limit (upperP k))=(4*p+16)^2) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 unfold lin3xw8b_num.thinF. rewrite Lm.
 assert (S1:(4*p+16)^2+2<=62501*u^2).
 { assert ((4*p+16)^2<=(250*u)^2) by (apply Z.pow_le_mono_l;lia). lia. }
 assert (S2:((4*p+16)^2+2)^4<=(62501*u^2)^4) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:(62501*u^2)^4=62501^4*u^8) by ring.
 assert (U8:u<=u^8) by (replace (u^8) with (u*u^7) by ring;assert (1<=u^7) by (change 1 with (1^7);apply Z.pow_le_mono_l;lia);clear - U1 H;nia).
 assert (Tw:2^(2*(8*d))=2^80*2^(16*d-80)) by (rewrite <-Z.pow_add_r by (first [clear - D K Pu U1 U2 p u; lia | clear; lia | lia]);f_equal;(clear; lia)).
 assert (Tk:2^80*u^8<=2^80*2^(16*d-80)).
 { apply Z.mul_le_mono_nonneg_l;[(clear;lia)|]. replace (u^8) with (2^(16*Z.of_nat k)) by (unfold u;rewrite <-Z.pow_mul_r by (first [clear - K; lia | clear; lia | lia]);rewrite lin3xx0_root.pow4_two by (clear - D K Pu U1 U2 p u; lia);f_equal;(clear; lia)).
   apply Z.pow_le_mono_r;(first [clear - D K Pu U1 U2 p u; lia | clear; lia | lia]). }
 revert S2. generalize ((4*p+16)^2+2). intros X S2. clear - S2 Tk Tw U1 U8. lia.
Qed.
Lemma u_mod3 k : exists m,0<=m /\ 4^Z.of_nat k=3*m+1.
Proof. destruct (lin3xx1_num.four_mod3 (Z.of_nat k) ltac:(lia)) as (y & E). exists y. split;[|exact E]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia. Qed.
Theorem cell_thin7_empty k : (6<=k)%nat -> ~lin3xw8b_cover.GAP_cell_thin7 k.
Proof.
 intros K (M & (Lo & Hi) & T).
 assert (Odd:(rootDate k mod 2=1)%nat) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 destruct (lin3xx1_rest.rest_form k K M ltac:(lia) Hi) as (Rf & Pos).
 destruct (lin3xx1_rest.rest_two_adic k K M) as (Cd & Dk & Dp & Dv).
 set (d:=lin3e557_fields.rootAge (S (lin3e668_law.finalCall (rootDate k)))) in *.
 assert (Ra:lin3xw8_root.restAt k=Z.to_N (lin3xx1_rest.restForm k)) by (rewrite <-Rf;symmetry;apply N2Z.id).
 rewrite Ra in T.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & Ch & _). change (lin3e38_lvl.PL k 1) with (upperP k) in Rg,Ch.
 assert (Nd:lin3xw8_pick.needR (upperP k)=8*Z.of_N (lin3b1_jump.LpN (2*upperP k+2))-6*Z.of_nat (upperP k)-4).
 { pose proof (lin3xu3_num.need_form (upperP k) Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*upperP k+2)) as E.
   replace (Z.of_nat (S (2*upperP k+2))) with (3+(Z.of_nat (upperP k)+Z.of_nat (upperP k))) in E by lia. rewrite !Z.pow_add_r in E by (clear - Dk Dv K Pos d;lia). change (4^3) with 64 in E.
   unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia. }
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 exact (lin3xx1_num.thin7_none (upperP k) (4^Z.of_nat k) (8*Z.of_nat d) (lin3xx1_rest.restForm k) (lin3xx0_contact.upper_u k ltac:(clear - Dv K d;lia)) (u_mod3 k)
   ltac:(clear - Dk Dv K Pos d;lia) ltac:(clear - Dk Dp Dv K Pos Pz d;lia) ltac:(replace (2*(8*Z.of_nat d)) with (16*Z.of_nat d) by ring;exact Dv) Pos Nd (size_ok k (Z.of_nat d) K ltac:(clear - Dk Dv d;lia)) T).
Qed.
(* the exact class: 15 A - 512 X = (3i+1) 2^(8(C-1)) - 12800 4^k - 2620.  So |15 A - 512 X| >= 2^(8(C-1)) - 12800 4^k - 2620 at every real odd root. *)
Theorem contact_class k : (6<=k)%nat -> (rootDate k mod 2=1)%nat -> exists i,
 15*lin3e772_index.chargeAt (upperP k) (lin3x05_guard.contact k)-512*4^Z.of_nat (upperP k)=(3*i+1)*2^(8*(Z.of_nat (rootDate k)-1))-12800*4^Z.of_nat k-2620.
Proof.
 intros K Odd. destruct (lin3xx1_rest.odd_window2 k K Odd) as (a & A0 & Ra & Cz).
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 destruct (lin3xx0_contact.contact_two_adic k K Odd) as [r Er]. rewrite Cz in Er|-*. replace (8*(2*a+1-1)) with (2*(8*a)) in * by ring.
 assert (Ev:2^(2*(8*a))=4^(8*a)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Er|-*.
 assert (Xs:4^Z.of_nat (upperP k)=4^(8*a)*4^(Z.of_nat (upperP k)-8*a)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 destruct (lin3xx1_num.four_mod3 (8*a) ltac:(clear - A0 K Pz Ra;lia)) as (y & Ey). destruct (lin3xx1_num.four_mod3 (Z.of_nat (upperP k)-8*a) ltac:(lia)) as (w & Ew).
 destruct (u_mod3 k) as (m & M0 & Em).
 set (V:=4^(8*a)) in *. set (W:=4^(Z.of_nat (upperP k)-8*a)) in *.
 assert (RV:r*V=3*(r*y)+r) by (rewrite Ey;ring).
 assert (R3:exists s,r=3*s) by (exists (lin3x05_guard.contact k+1192*m+405-r*y);lia).
 destruct R3 as (s & Es). exists (20*s-512*w-171). unfold lin3e772_index.chargeAt. rewrite Xs,Ew.
 replace (15*(12*Z.of_nat (upperP k)+16+4*lin3x05_guard.contact k)) with (5*(3*Z.of_nat (upperP k))*12+240+20*(3*lin3x05_guard.contact k)) by ring.
 replace (3*lin3x05_guard.contact k) with (r*V-1192*4^Z.of_nat k-23) by lia. rewrite Pu,Es. ring.
Qed.
End lin3xx1_cover.

Module lin3xx3_cover.
(* The missing root at an odd date with one thin set left, the exact points above 512 X (thinAboveExact); lin3xx1_exact shows that this set is empty.
   ff k = 8k + 80 is the floor (lin3xx3_fit.floorOK: 4^ff >= thinF P, the cost of every register the walk meets). The strips are counted to number P -
   ff, the fall after P - ff drops, the lean fall up to toll - x >= 8 LpN ff. By lin3xx0_contact (2^(8(C-1)) divides 3 x + 1192 4^k + 23) nothing else is
   left between these ranges:
   below_empty : no contact with 512 X - 40 4^ff < 15 A <= 512 X;
   toll_empty : none with toll - x < 8 LpN ff;
   above_exact_case : a window above 512 X leaves only the point 15 A = 512 X + 8 4^(P-2t) - 12800 4^k - 2620 with 2^(8(C-1)) <= 8 4^(P-2t). *)
Import Znumtheory lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Definition ff k := 8*k+80.
Section Gaps8.
Variable k : nat.
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (scale P).
Local Notation A15 := (15*lin3e772_index.chargeAt P x)%Z.
Definition thinAboveExact : Prop := exists t,2*t<=P /\ (2^(8*(Z.of_nat (rootDate k)-1))<=8*scale (P-2*t) /\ A15=512*X+8*scale (P-2*t)-12800*4^Z.of_nat k-2620)%Z.
Definition GAP_thin_odd8 : Prop := rootDate k mod 2=1 /\ (AP P<x<lin3e227_upper.tollL P /\ x<=9*X)%Z /\ thinAboveExact.
End Gaps8.
(* The floor and the 2-adic room, for any level k >= 6. *)
Lemma floor_ok k : 6<=k -> 976<=upperP k -> lin3xx3_fit.floorOK (upperP k) (ff k).
Proof.
 intros K B. pose proof (lin3xx0_contact.upper_u k ltac:(clear - K;lia)) as Pu. change (lin3e223_place.upperP k) with (upperP k) in Pu.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as G. set (w:=(4^Z.of_nat k)%Z) in *.
 assert (W6:(4096<=w)%Z) by (unfold w;change 4096%Z with (4^6)%Z;apply Z.pow_le_mono_r;lia).
 assert (H2:2*ff k<=upperP k) by (unfold ff;lia).
 split;[lia|]. split;[unfold ff;lia|]. split;[apply Nat.div_le_lower_bound;lia|].
 unfold lin3xw8b_num.thinF,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. rewrite lin3e93_sweep.p4_eq.
 set (a:=Z.of_nat (4*upperP k+16)).
 assert (A0:(0<=a<=246*w)%Z) by (unfold a;lia).
 assert (A1:(a*a+2<=65536*(w*w))%Z) by (clear - B Pu a w; nia).
 assert (A2:((a*a+2)^4<=(65536*(w*w))^4)%Z) by (apply Z.pow_le_mono_l;lia).
 assert (E:(4^Z.of_nat (ff k)=4^80*((w*w*(w*w))*(w*w*(w*w))))%Z).
 { unfold ff,w. replace (Z.of_nat (8*k+80)) with (Z.of_nat k*8+80)%Z by lia. rewrite Z.pow_add_r,Z.pow_mul_r by (clear - B; lia). ring. }
 assert (E2:((65536*(w*w))^4=65536^4*((w*w*(w*w))*(w*w*(w*w))))%Z) by ring.
 rewrite E. rewrite E2 in A2. set (q:=(w*w*(w*w))%Z) in *. pose proof (Z.square_nonneg q) as W8.
 set (r:=(q*q)%Z) in *. change (65536^4)%Z with 18446744073709551616%Z in A2. change (4^80)%Z with 1461501637330902918203684832716283019655932542976%Z. (clear - A2 B a q r w; lia).
Qed.
Lemma room_ok k : 6<=k -> 2*(8*k+64)<=rootDate k -> (2^24*scale (ff k)<=2^(8*(Z.of_nat (rootDate k)-1)) /\ 4^Z.of_nat k<=scale (ff k))%Z.
Proof.
 intros K BC. unfold lin3e774_residue.scale. rewrite lin3xx0_root.pow4_two by lia. split.
 - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold ff;lia.
 - rewrite lin3xx0_root.pow4_two by lia. apply Z.pow_le_mono_r;unfold ff;lia.
Qed.
Section Cover8.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis (Kz:k=z+7).
Lemma below_empty : C mod 2=1 -> (15*lin3e772_index.chargeAt P (contact k)<=512*scale P)%Z ->
 (15*lin3e772_index.chargeAt P (contact k)*scale (P-ff k)>512*scale P*scale (P-ff k)-40*scale P)%Z -> False.
Proof.
 intros Odd H Hs.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;(clear - BC Kz;lia)).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
pose proof (lin3xx0_contact.contact_not_near k (40*scale f) K Odd ltac:(lia) ltac:(fold Vv;lia)) as Nr.
         change (lin3e223_place.upperP k) with P in Nr.
         assert (Sc:(scale P=scale f*scale (P-f))%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;(clear - B BC H2f Kz Vv f;lia)). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         rewrite Sc in Hs,H,Nr. set (c:=lin3e772_index.chargeAt P (contact k)) in *. set (F:=scale f) in *. set (y:=scale (P-f)) in *.
         assert (L:((512*(F*y)-15*c)*y<(40*F)*y)%Z) by (clear - F Hs c y; nia). apply Z.mul_lt_mono_pos_r in L;[|exact Q]. clear - BC F F0 H Kz L Nr Q Vv c f y;lia.
Qed.
Lemma above_exact_case : C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> (contact k<=9*scale P)%Z -> (15*lin3e772_index.chargeAt P (contact k)>512*scale P)%Z ->
 ~lin3xx3_deep.deepFall P (ff k) (contact k) -> GAP_thin_odd8 k.
Proof.
 intros Odd Pr H9 H Dn.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 assert (J:k+5+(P-f)<P) by lia.
 split;[exact Odd|]. split;[split;[exact Pr|exact H9]|].
       pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl).
 pose proof (lin3xe3_root.root_residue k C K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(clear - K;lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 destruct (lin3xx3_deep.deep_window P f (k+5) (contact k) a b G Fo Rg M4 ltac:(clear - K;lia) J (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn) as (t & Tl & Win).
 pose proof (lin3xx0_contact.contact_below_far k K Odd) as Far. pose proof (lin3xx0_contact.contact_two_adic k K Odd) as Two. change (lin3e223_place.upperP k) with P in Far.
 pose proof (lin3xx0_contact.upper_u k ltac:(clear - K Two;lia)) as Pu. change (lin3e223_place.upperP k) with P in Pu.
 destruct (lin3xx0_contact.odd_window k K Odd) as (a2 & A2 & Ra & Cz).
 assert (VP:(0<=Vv<=2*Z.of_nat P+9)%Z) by (pose proof (lin3xx0_contact.two_room k K Odd) as TR;change (lin3e223_place.upperP k) with P in TR;unfold Vv;(clear - TR Two;lia)).
 pose proof (lin3xx3_num.below_div Vv (Z.of_nat k) (Z.of_nat P) (contact k) VP ltac:(clear - B Two;lia) Pu Two) as Dv.
 unfold lin3e772_index.chargeAt in Far. unfold lin3e772_index.chargeAt in Win. fold Vv in Far. change (4^Z.of_nat P)%Z with (scale P) in Dv.
 set (D:=(15*(12*Z.of_nat P+16+4*contact k)-512*scale P)%Z) in *.
 assert (D0:(0<D)%Z) by (unfold lin3e772_index.chargeAt in H;unfold D;(clear - D Dv H Two Vv;lia)).
 destruct (lin3xx3_num.window_split P f t D Tl Win) as [(T2 & Lo & Hi)|(T2 & Sm)].
 * exists t. assert (Ys:(8*scale (P-2*t)=2^(2*Z.of_nat (P-2*t)+3))%Z) by (unfold lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by (clear - B BC Cz D D0 Dv Far H2f Hf Hr Kz Pu T2 Two VP Vv X3 f; lia);rewrite Z.pow_add_r by (first [clear - B BC Cz D D0 Dv Far H2f Hf Hr Kz Pu T2 Two VP Vv X3 f; lia | clear - D Dv Two Vv; lia | lia]);change (2^3)%Z with 8%Z;ring).
    rewrite Ys in Lo,Hi.
    destruct (lin3xx3_num.above_exact Vv (2*Z.of_nat (P-2*t)+3) D (4^Z.of_nat k) (scale f) _ ltac:((clear - D Dv Two VP Vv; lia)) ltac:((clear - B BC Cz D Dv Far H2f Hf Hr Kz Lo Pu Rm Two VP Vv X3 Ys f; lia)) ltac:((clear - D Dv Two Vv; lia)) ltac:((clear - D Dv F0 Two Vv f; lia)) eq_refl Dv Far (conj Lo Hi) ltac:((clear - B BC Cz D Dv Far H2f Hi Kz Lo Pu Rm Two Uf VP Vv X3 Ys f; lia))) as (Vs & De).
    split;[exact T2|]. rewrite Ys. split;[apply Z.pow_le_mono_r;(first [clear - BC Cz D D0 De Dv Far H2f Kz Pu Tl Two VP Vs Vv X3 Ys f; lia | clear - D Dv Two Vv; lia | lia])|]. unfold lin3e772_index.chargeAt. unfold D in De. (clear - D De Dv Two VP Vv X3 Ys f; lia).
 * exfalso. (clear - B D D0 Dv Far H2f Hf Hr Kz Pu Rm Sm T2 Tl Two Uf VP Vv X3 f; lia).
Qed.
Lemma toll_empty : C mod 2=1 -> (contact k<lin3e227_upper.tollL P)%Z -> (contact k+8*Z.of_N (lin3b1_jump.LpN (ff k))>lin3e227_upper.tollL P)%Z -> False.
Proof.
 intros Odd Pr H.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
 pose proof (lin3xx0_contact.contact_not_toll k (8*Z.of_N (lin3b1_jump.LpN f)) K Odd ltac:(clear - BC H Kz Lf Pr Vv f;lia) ltac:(fold Vv;(clear - BC H Kz Lf Pr Rm Uf Vv f;lia)) ltac:(change (lin3e223_place.upperP k) with P;(clear - Pr;lia))) as Nt.
 change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia.
Qed.
End Cover8.
End lin3xx3_cover.

Module lin3xx1_exact.
(* The exact points above 512 X hold no real contact: lin3xx3_cover.thinAboveExact k is false at every odd root date, k >= 6.
   By lin3xx1_cover.contact_class, 15A - 512X = (3i+1) 2^V - 12800 4^k - 2620 (V = 8(C-1)); the point would need 8 4^(P-2t) = (3i+1) 2^V with 2^V <= 8
   4^(P-2t), so 3i + 1 = 2^(odd) = 2 mod 3, which is impossible. *)
Import lin3e223_place lin3e671_law lin3e221_loop.
Local Open Scope Z_scope.
Theorem exact_empty k : (6<=k)%nat -> (rootDate k mod 2=1)%nat -> ~lin3xx3_cover.thinAboveExact k.
Proof.
 intros K Odd (t & T2 & Lo & E). unfold lin3e774_residue.scale in *.
 destruct (lin3xx1_cover.contact_class k K Odd) as (i & Ei).
 destruct (lin3xx1_rest.odd_window2 k K Odd) as (a & A0 & Ra & Cz). rewrite Cz in Lo,Ei.
 replace (8*(2*a+1-1)) with (2*(8*a)) in Lo,Ei by ring.
 assert (Ev:2^(2*(8*a))=4^(8*a)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Lo,Ei.
 set (n:=Z.of_nat (upperP k-2*t)) in *. assert (N0:0<=n) by (clear - A0 K n;lia).
 assert (Eq:8*4^n=(3*i+1)*4^(8*a)) by lia. clear E Ei.
 assert (D0:0<4^(8*a)) by (apply Z.pow_pos_nonneg;lia).
 destruct (Z_le_gt_dec (8*a) n) as [G|G].
 - replace (4^n) with (4^(n-8*a)*4^(8*a)) in Eq by (rewrite <-Z.pow_add_r by (clear - A0 G K n;lia);f_equal;ring).
   destruct (lin3xx1_num.four_mod3 (n-8*a) ltac:(lia)) as (w & Ew). rewrite Ew in Eq.
   assert (8*(3*w+1)=3*i+1) by (apply (Z.mul_reg_r _ _ (4^(8*a)));lia). lia.
 - destruct (Z.eq_dec n (8*a-1)) as [H|H].
   + replace (4^(8*a)) with (4*4^n) in Eq by (rewrite H,<-(Z.pow_succ_r 4 (8*a-1)) by lia;f_equal;ring).
     assert (Pn:0<4^n) by (apply Z.pow_pos_nonneg;lia). assert (2=3*i+1) by (apply (Z.mul_reg_r _ _ (4*4^n));lia). lia.
   + assert (Hs:16*4^n<=4^(8*a)) by (replace (4^(8*a)) with (16*4^n*4^(8*a-n-2)) by (change 16 with (4^2);rewrite <-!Z.pow_add_r by (clear - G H N0 n;lia);f_equal;ring);
       pose proof (Z.pow_pos_nonneg 4 (8*a-n-2) ltac:(clear;lia) ltac:(clear - G H n;lia));pose proof (Z.pow_pos_nonneg 4 n ltac:(clear;lia) N0);(clear - A0 Cz D0 Eq Ev G H H0 K Lo T2 n;nia)).
     lia.
Qed.
End lin3xx1_exact.

Module lin3xx4_walk.
(* The missing root at an even date: the walk for every contact AP < x with x + 8 LpN f <= toll and 867 X <= 100 x, f any floor (lin3xx3_fit.floorOK). *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick
 lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3xt2_even.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3xt2_walk.leanRearG
 lin3e786_switch.secondOut lin3e716_rear.fall upperP lin3e735_fee.middleFee lin3e288_reserve.save.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation evenR := lin3xt2_even.evenR.
Local Notation evenFront := lin3xt2_even.evenFront.
Local Notation leanB := lin3xt2_even.leanB.
Local Notation slot_even := lin3xt2_even.slot_even.
Local Transparent tollL lin3e716_rear.fall.
Lemma band_numsM k : 6<=k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> let P:=upperP k in let x:=contact k in let K:=lin3e716_rear.fall (low k) x in
 976<=P /\ (3*tollL P-3*x<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=K<P /\ (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z /\ (4^Z.of_nat P<=KR P)%Z.
Proof.
 intros K7 Ev Pr P x K. pose proof (root_date k K7) as F. pose proof (lin3xe3_root.big_up k K7) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(clear - K7;lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3xt2_root.missE in Pr. fold P x in Pr.
 split;[unfold tollL in *;lia|].
 destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K7) as L12. pose proof (lin3e669_origin.bottom_age k _ K7 F) as Age.
 assert (Res:(x mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold x,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) x (lin3e695_base.root_lined k K7) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. lia.
Qed.
Local Opaque lin3e716_rear.fall tollL.
Theorem even_walk_f n0 z mm f : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k+3<=lastTurn k -> rootDate k mod 2=0 -> lin3xt2_root.missE k -> (867*4^Z.of_nat (upperP k)<=100*contact k)%Z -> (contact k+8*Z.of_N (lin3b1_jump.LpN f)<=tollL (upperP k))%Z ->
 lin3xs4_parts.Vis n0 mm -> lin3xt2_prod.WalkG n0 mm (evenR k).
Proof.
 intros k Fo Kz P64 BigC Late Ev Pr0 H867 HF V. assert (K:6<=k) by (clear - Kz;lia).
 set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=low k). set (r:=seed k). set (P:=upperP k).
 pose proof (root_date k K) as F. fold C in F. pose proof (lin3w23_marker.last_marker k K P64) as Mq. fold q d r in Mq.
 change (mm=S q \/ (mm=S (S q) /\ 0<wideMarker d r (S q))) in V.
 destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
 assert (Mm:S q<=mm<=S (S q)) by (destruct V as [->|(-> & _)];lia).
 assert (Pm:0<wideMarker d r (mm-1)).
 { destruct V as [->|(-> & J)];[replace (S q-1) with q by lia;exact Mq|replace (S (S q)-1) with (S q) by lia;exact J]. }
 unfold lin3xt2_prod.WalkG,evenR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xt2_prod.gF]. fold k. fold C q d r P.
 split;[lia|]. split;[lia|]. exists (mm-S C). split;[lia|]. split;[lia|].
 intros fr y s Nf Lo Hi Fs. unfold lin3xt2_prod.walkB in *. cbn [lin3xt2_prod.gU] in *. fold k in Hi|-*. fold P C in Hi|-*.
 pose proof Pr0 as Pr. unfold lin3xt2_root.missE,lin3x05_guard.contact in Pr. fold C in Pr. rewrite Mh in Pr.
 pose proof (lin3xt2_layers.even_layers k (mm-1) K ltac:(fold C;lia) Pm Ev Pr) as Gd. fold C d r in Gd. replace (S (mm-1-S C)) with (mm-S C) in Gd by (clear - BigC C Kz Late V d k q r;lia).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gd) as Sv.
 remember (mm-S C) as t eqn:Et. destruct t as [|a];[exfalso;clear - Et Late Mm;lia|].
 set (sc:=lin3e716_iter.savedCount d r (S C) (mk2 C) (S a)) in *.
 change (dP d) with P in *.
 set (fb:=match fr with lin3f27_link.F1=>true | _=>false end).
 assert (M0:lin3e727_six.funding 9 fb P (y+sc) 3 s) by (unfold fb,lin3h97_link.frontS in *;destruct fr;[exact Fs|exact Fs|congruence]).
 assert (HP:P<=Pnx P) by (unfold Pnx;clear;lia).
 pose proof (lin3xe3_root.big_up k K) as BP. fold P in BP.
 destruct (lin3v13_scan.rewind_v d r (S C) (lin3i09_trail.root_row_ok k (S C) K ltac:(fold C;(clear - BigC C k;lia))) 9%Z (S C) (mk2 C) (S a) ltac:(clear;lia) (le_n _) Gd fb (y+sc) s ltac:(clear - BP C Et HP Lo P d k r sc;lia)
   ltac:(change (dP d) with P;fold sc;clear - Hi Mh E2;lia) M0) as (o1 & l1 & e1 & y1 & Run1 & M1 & Sz & D1).
 change (dP d) with P in M1,Sz. fold sc in Sz.
 destruct (band_numsM k K Ev Pr0) as (_ & N2 & N3 & N4 & N5). fold P in N2,N3,N4,N5.
 destruct (slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd). fold C in Es. fold P in G1,G2,Wd.
 assert (Ar:lin3xx4_read.arrives P 9 y1 e1).
 { unfold lin3xx4_read.arrives. destruct ((match a with 0=>negb fb | S _=>true end) && lin3v13_scan.tightAt d r (S C) (mk2 C))%bool;cbn [lin3v13_scan.endF] in M1;[right|left];exact M1. }
 destruct (lin3xx4_read.read_even P f (lin3e716_rear.fall d (contact k)) (contact k) Fo (proj1 (lin3e42_fast.regA_PL k 1 ltac:(clear - K k;lia))) BP N2 H867 HF N3 N4 G N5 G1 G2 9 b y1 e1 ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) Wd
   ltac:(clear - Sz Lo;lia) ltac:(clear - Sz Hi Mh E2;lia) Ar) as (o2 & l2 & e2 & Run2 & M2 & D2).
 assert (Gr:lin3xx4_read.growE P b<=3*P+9) by (unfold lin3xx4_read.growE;destruct b;(clear - BP P V d k q r;lia)).
 do 3 eexists. exists (y1+lin3xx4_read.growE P b).
 split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
 split;[unfold evenFront;fold C;rewrite Es;cbn [snd];unfold lin3xt2_read.frontE in M2;destruct b;exact M2|].
 split;[clear - Sz;lia|]. split;[clear - Sz Gr Mh E2;lia|]. split;[clear - Sz;lia|].
 intro X. rewrite D1. unfold leanB. cbv zeta. fold C. rewrite Es. rewrite D2. reflexivity.
Qed.
End lin3xx4_walk.

Module lin3ya6_mid.
(* The occupied root at C = 1 mod 4 in the middle band (112 X < 15 A, A < 8 X + 3 P + 12), over any rows. The visit is the ordinary merge visit; the
   exact count comes from the digits of the contact value (lin3e774_merge.merges).
   mid_merge : the merge as a walk over any rest z, for every level. *)
Import List lin3e15_ucls lin3e41_tow lin3e237_value lin3e257_div lin3e30_e2c lin3e276_trail lin3e35_cst lin3e276_value lin3e230_cost lin3r_rules
 lin3r_round lin3t_round lin3b1_jump lin3b2_rle lin3m3_child lin3r13_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e9_ret lin3e11_inv lin3e17_valb
 lin3e17_ret lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e34_tr lin3e276_enter lin3e525_tick lin3e257_gate lin3e582_route lin3e277_balance
 lin3e525_pass lin3e40_cross lin3e772_bounds lin3e767_cross lin3e767_merge lin3e772_merge lin3e38_sz lin3c9_glue lin3e223_place lin3v12_ends
 lin3e774_merge lin3e774_inside lin3e774_residue lin3e774_land lin3e230_enter lin3v12_mid lin3e280_gap lin3e20_asc lin3e30_carry lin3e103_asc
 lin3e672_lean lin3m2_ahalf lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3e12_inv2 lin3e12_place lin3e12_ret lin3e17_val lin3e20_carry
 lin3k_phi lin3r19_jump lin3s3_ret lin3w_wipe.
Local Open Scope Z_scope.
Theorem mid_merge d r vs g z R :
 let P:=dP d in let x:=lastPaid P r vs in
 let A:=128*4^Z.of_nat P in let PE:=(2*S P+2)%nat in
 let OG:=OGc (S P) (KR P) true in let PEv:=PEc (S P) (KR P) true in
 midScan d r vs -> (4100<=g)%N -> 0<=(A+1)*x+OG ->
 A*x+PEv-psi (FE PE tE) 0+Z.of_nat (cOv PE)<=Z.of_N g-4 ->
 walks P r (lvOf P (vs,sixGap P,Some g,None)::z) R
  (lvOf P (removelast (newL P r vs),Z.to_N ((A+1)*x+OG),None,
     Some (Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))))::z) R.
Proof.
 intros P x A PE OG PEv Scan Hg Hown Hroom X G s n Hs EX EG l0 _.
 pose proof (proj1 (proj1 Scan)) as HP. fold P in HP.
 assert (Er:Z.of_N G-Z.of_N (bOf (S P) s)=r) by (clear - EG;lia).
 destruct (mid_labels d r vs s n G Scan Hs Er) as (Bs & s1 & n1 & h & rho & m & (HB & Hs1 & RunX) & (Hr & RM) & EBl & OGe & PEe).
 fold P in RunX,Hr,RM,EBl,OGe,PEe. fold PE in PEe. change (last (newL P r vs) 0) with x in OGe,PEe.
 fold A OG in OGe. fold A PEv in PEe.
 assert (EP:PEof P=PE) by (unfold PEof,PE;lia). rewrite EP in Hr,RM.
 pose proof (used_psi (FE PE tE) rho rho (or_introl eq_refl)
               ltac:(change (maxSN (FE PE tE)) with (LpN PE-1)%N;clear - Hr;lia) ltac:(clear;lia)) as EU.
 rewrite N.sub_diag in EU.
 set (g':=(g-4-usedFN (FE PE tE) rho rho-N.of_nat (cOv PE))%N).
 assert (Hg':(usedFN (FE PE tE) rho rho+N.of_nat (cOv PE)+g'=g-4)%N).
 { unfold g'. revert Hroom EU PEe Hg. generalize (psi (FE PE tE) rho),(psi (FE PE tE) 0),(A*x),PEv,
     (usedFN (FE PE tE) rho rho),(cOv PE). clear. intros. lia. }
 pose proof (RM g (ls l0 (btoks Bs)) (den (runsZ (Pnx P) z R) 0inf) Hg) as R1.
 pose proof (phiFN_eq (FE PE tE) (N.to_nat rho)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
 pose proof (usedFN_eq (FE PE tE) (N.to_nat rho) (N.to_nat rho)) as EV. rewrite N2Nat.id in EV.
 assert (Hr':(N.to_nat rho<Lp PE)%nat) by (rewrite LpN_eq in Hr;(clear - Hr PE;lia)).
 pose proof (bc_ovf_x PE (N.to_nat rho) l0 (btoks Bs) (N.to_nat m) (N.to_nat g') (den (runsZ (Pnx P) z R) 0inf) Hr') as R2.
 replace (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho)+cOv PE+N.to_nat g')%nat with (N.to_nat (g-4)) in R2 by (clear - Hg' EV;lia).
 exists Bs,(5+3*rho+m)%N,(sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z R). split;[|split;[exact HB|split;[clear;lia|]]].
 - unfold Arr. cbn [btoks ls]. unfold denZ. cbn [runsZ lvOf]. rewrite trailRuns_den,denA_some by lia.
   eapply evstep_progress_trans;[apply RunX|]. eapply progress_trans;[exact R1|]. eapply progress_evstep_trans;[exact R2|].
   unfold Walk,lin3w_wipe.CHr. cbn [runsB]. rewrite sRuns_den,lin3d40_bridge.den_cons1.
   rewrite <-(app_nil_r (repeat Tp _)),rs_repP. cbn [rs].
   replace (N.to_nat (5+3*rho+m)) with (S (S (3+(3*N.to_nat rho+N.to_nat m))))%nat by (clear;lia). apply evstep_refl.
 - rewrite (restore_row P r vs s n Bs (5+3*rho+m)%N (sRuns (WOv PE)++(S0,g')::runsZ (Pnx P) z R) EBl).
   unfold bigToken. rewrite <-EX,N2Z.id. f_equal.
   assert (E1:(5+3*rho+m-2)%N=Z.to_N ((A+1)*x+OG)) by (revert OGe;generalize ((A+1)*x),OG;clear;intros;lia).
   assert (E2:g'=Z.to_N (Z.of_N g-4-(A*x+PEv-psi (FE PE tE) 0)-Z.of_nat (cOv PE))).
   { revert EU PEe Hg'. generalize (psi (FE PE tE) rho),(psi (FE PE tE) 0),(A*x),PEv,(usedFN (FE PE tE) rho rho),(cOv PE). clear. intros. lia. }
   rewrite <-E1,<-E2. unfold denZ,restored. cbn [runsZ lvOf]. unfold runsB. rewrite EP. reflexivity.
Qed.
End lin3ya6_mid.

Module lin3yb1_mnum.
(* The numbers of the line's root price, any date C at which the root limit fails first (firstOverL true k C), k >= 7.
   lx k C = valueAt (lowD k 3) (due true k 0) C (markerAt 2 C): lin3x05_guard.contact with the line's seed. lx_res : lx = dc mod 4^(k+6); lx_nums : the
   frame's sizes, lx = 3 mod 4, 0 <= lx; lx_two : 2^(16 a) divides 3 lx + 1192 4^k + 23, a = C/2, when 16 a + 18 <= pK k; lx_toll : lx is not within W
   below the toll; lx_far, lx_near, lx_exact : no price in the two thin sets about 15 A = 512 X. The seed enters only through its mass. *)
Import Znumtheory lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump lin3e41_tow.
Local Open Scope Z_scope.
Local Notation d0 k := (lin3e257_measured.lowD k 3).
Local Notation r0 k := (@lin3h15_e504_hist.due true k 0).
Local Notation P k := (lin3e223_place.upperP k).
Definition lx (k C:nat) : Z := lin3e573_order.valueAt (d0 k) (r0 k) C (lin3e259_index.markerAt 2 C).
Lemma mark_le C : (1<=C)%nat -> (lin3e259_index.markerAt 2 C<=C)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.Div0.mul_div_le (C+1) 2). lia. Qed.
Theorem lx_res k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> lx k C mod lin3e9_inv.mZ (dh (d0 k))=dc (d0 k).
Proof.
 intros K F C1. pose proof (lin3h70_root.bottom_ageL true k C K F) as Age. pose proof (mark_le C C1) as MC.
 assert (Hm:(2*lin3e259_index.markerAt 2 C<=S C)%nat) by (unfold lin3e259_index.markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia).
 unfold lx. rewrite lin3h70_root.bottom_priceL by lia.
 exact (proj2 (@lin3h15_e504_class.marker_class true k (S C) (lin3e259_index.markerAt 2 C) ltac:(lia) ltac:(lia)) ltac:(lia)).
Qed.
Theorem lx_nums k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat ->
 lin3e38_sz.RegSz (P k) /\ lin3e39_sz.ChSz (P k) /\ (P k mod 4=0)%nat /\ lx k C mod 4=3 /\ 0<=lx k C.
Proof.
 intros K F C1. pose proof (lin3e38_lvl.regPL k 1 ltac:(lia)) as Rg. change (lin3e38_lvl.PL k 1) with (P k) in Rg.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof (mark_le C C1) as MC.
 pose proof (lin3e669_align.floor_value _ _ C _ V MC) as A0. change (lin3e38_fin.lo2K k<=lx k C) in A0. unfold lin3e38_fin.lo2K in A0.
 split;[exact Rg|]. split;[exact (lin3e39_sz.chPL k 1 ltac:(lia))|]. split.
 { apply Nat.Lcm0.mod_divide. exists (lin3e35_kap.PK k+2)%nat. unfold lin3e223_place.upperP,Pnx. lia. }
 split;[|lia].
 pose proof (lx_res k C K F C1) as Res. change (lx k C mod lin3e9_inv.mZ (k+5)=lin3e38_k2.c2K k) in Res.
 pose proof (lin3e38_win.c2K_m4 k ltac:(lia)) as M3. rewrite <-Res in M3.
 pose proof (Z.div_mod (lx k C) (lin3e9_inv.mZ (k+5)) ltac:(unfold lin3e9_inv.mZ;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S (k+5))) ltac:(lia) ltac:(lia));lia)) as D.
 assert (E:exists e,lin3e9_inv.mZ (k+5)=4*e) by (exists (4^Z.of_nat (k+5));unfold lin3e9_inv.mZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity).
 destruct E as (e & E). rewrite E in D,M3. revert D M3. generalize (lx k C mod (4*e)) (lx k C/(4*e)). clear. intros. lia.
Qed.
(* The congruence *)
Lemma mark_gap C : (1<=C)%nat -> (C-lin3e259_index.markerAt 2 C=C/2)%nat.
Proof. intro C1. unfold lin3e259_index.markerAt. pose proof (Nat.div_mod_eq C 2). pose proof (Nat.div_mod_eq (C+1) 2). pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. Qed.
Lemma mass_line k u j : (7<=k)%nat -> (j<=u)%nat ->
 lin3e573_order.capital (d0 k) (lin3e573_order.valueAt (d0 k) (r0 k) u j)=lin3e555_order.gainAt (lin3e41_tow.dlam (d0 k)) u j*lin3e573_order.capital (d0 k) (r0 k).
Proof. intros K J. exact (lin3e573_order.mass_mark (d0 k) (r0 k) u j (lin3xx0_contact.t1 k ltac:(lia)) J). Qed.
Lemma mass_form k x : lin3e573_order.capital (d0 k) x=(lam2-1)*x+lin3e38_k2.kap2K k.
Proof. unfold lin3e573_order.capital,lin3e27_geo.vL. rewrite lin3xx0_contact.mm2,lin3xx0_contact.mm3. reflexivity. Qed.
Section Two.
Variables (k C:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis C1 : (1<=C)%nat.
Local Notation x := (lx k C).
Local Notation a := (Z.of_nat (C/2)).
Hypothesis Ra : 16*a+18<=lin3e83_law.pK k.
Lemma lx_cap : (2^(16*a) | lin3e38_k2.kap2K k+(lam2-1)*x).
Proof.
 pose proof (mass_line k C _ K (mark_le C C1)) as M. fold (lx k C) in M.
 rewrite mass_form,lin3xx0_contact.mm2 in M. unfold lin3e555_order.gainAt in M. rewrite (mark_gap C C1) in M.
 rewrite Z.add_comm,M. apply lin3xx0_contact.lam_div. lia.
Qed.
Theorem lx_two : (2^(16*a) | 3*x+1192*4^Z.of_nat k+23).
Proof.
 pose proof lx_cap as D1.
 destruct (lin3xx0_contact.kap_lin k x ltac:(lia)) as (CON & Con & Kl). rewrite Kl in D1. clear Kl.
 apply Gauss in D1;[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (PbK k)=lin3e83_law.pK k+1) by (unfold PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (PK k)=2*lin3e83_law.pK k+2) by (unfold PK,lin3e83_law.pK;lia).
 set (B:=12240*4^Z.of_nat (S (PK k))+2040*4^Z.of_nat (S (2*PK k+3))-510*4^Z.of_nat (S (2*PK k+4))+30600*2^Z.of_nat (PbK k)).
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;(clear - D1 PKz Pb Pu Ra;lia). - apply G;lia. - apply lin3ex5_tie.pow2_div. clear - D1 PKz Pb Pu Ra;lia. }
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 assert (D2:(2^(16*a) | 255*(3*x+1192*4^Z.of_nat k+23))).
 { assert (Q:255*(3*x+1192*4^Z.of_nat k+23)=3*(255*(x-4-CON)+10*lin3e35_hcr.crK k)-B) by (unfold B;exact (lin3xx0_contact.ident _ _ _ _ _ _ _ CON _ Con Pu Cr)).
   rewrite Q. apply Z.divide_sub_r;[apply Z.divide_mul_r;exact D1|exact Big]. }
 apply Gauss in D2;[exact D2|apply lin3xx0_root.odd_rel;[(clear - B Big D1 D2 PKz Pb Pu Ra;lia)|reflexivity]].
Qed.
Lemma room_two : 0<=16*a<=2*Z.of_nat (P k)+5.
Proof. assert (Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,lin3e20_zone.Pnx,lin3e35_kap.PK,lin3e83_law.pK;lia). lia. Qed.
Theorem lx_toll W : 0<=W -> 3*W+640*4^Z.of_nat k+123<2^(16*a) -> x<lin3e227_upper.tollL (P k) -> W<lin3e227_upper.tollL (P k)-x.
Proof.
 intros W0 H L. pose proof room_two as R. destruct (lx_nums k C K F C1) as (Rg & _).
 pose proof (lin3e38_sz.UK_R (P k) Rg) as T. pose proof (lin3e38_sz.L_A (P k) Rg) as LA.
 assert (Fa:2^(16*a)<=Z.abs (3*(lin3e227_upper.tollL (P k)-x)-640*4^Z.of_nat k-123)).
 { apply (lin3xx0_root.toll_far (16*a) (Z.of_nat k) (Z.of_nat (P k)) x);[(clear - R;lia)|(clear;lia)|(clear - R;lia)|(clear - K;lia)|exact (lin3xx0_contact.upper_u k ltac:(clear - K;lia))| |exact lx_two].
   unfold lin3e227_upper.tollL. rewrite T,Z.pow_add_r by lia. change (4^1) with 4. lia. }
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(clear;lia) ltac:(clear - K;lia)) as U.
 destruct (Z.lt_ge_cases W (lin3e227_upper.tollL (P k)-x)) as [M|M];[exact M|exfalso]. lia.
Qed.
Theorem lx_far : 2^(16*a)<=Z.abs (3*(15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k))+38400*4^Z.of_nat k+7860).
Proof.
 pose proof room_two as R. unfold lin3e772_index.chargeAt,lin3e774_residue.scale.
 apply (lin3xx0_root.below_far (16*a) (Z.of_nat k) (Z.of_nat (P k)) x);[lia|lia|lia|lia|exact (lin3xx0_contact.upper_u k ltac:(lia))|exact lx_two].
Qed.
Theorem lx_near W : 0<=W -> 3*W+38400*4^Z.of_nat k+7860<2^(16*a) -> W<Z.abs (15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k)).
Proof.
 intros W0 H. pose proof lx_far as Fa. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as U.
 destruct (Z.lt_ge_cases W (Z.abs (15*lin3e772_index.chargeAt (P k) x-512*lin3e774_residue.scale (P k)))) as [L|L];[exact L|exfalso]. lia.
Qed.
Theorem lx_class : exists i,15*lin3e772_index.chargeAt (P k) x-512*4^Z.of_nat (P k)=(3*i+1)*2^(16*a)-12800*4^Z.of_nat k-2620.
Proof.
 assert (Pz:Z.of_nat (P k)=8*lin3e83_law.pK k+16) by (unfold lin3e223_place.upperP,Pnx,PK,lin3e83_law.pK;lia).
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu. assert (A0:0<=a) by lia.
 destruct lx_two as [r Er]. set (e:=a) in *. replace (16*e) with (2*(8*e)) in * by ring.
 assert (Ev:2^(2*(8*e))=4^(8*e)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite Ev in Er|-*.
 assert (Xs:4^Z.of_nat (P k)=4^(8*e)*4^(Z.of_nat (P k)-8*e)) by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
 destruct (lin3xx1_num.four_mod3 (8*e) ltac:(lia)) as (y & Ey). destruct (lin3xx1_num.four_mod3 (Z.of_nat (P k)-8*e) ltac:(lia)) as (w & Ew).
 destruct (lin3xx1_cover.u_mod3 k) as (m & M0 & Em).
 set (V:=4^(8*e)) in *. set (W:=4^(Z.of_nat (P k)-8*e)) in *.
 assert (RV:r*V=3*(r*y)+r) by (rewrite Ey;ring).
 assert (R3:exists s,r=3*s) by (exists (x+1192*m+405-r*y);lia).
 destruct R3 as (s & Es). exists (20*s-512*w-171). unfold lin3e772_index.chargeAt. rewrite Xs,Ew.
 replace (15*(12*Z.of_nat (P k)+16+4*x)) with (5*(3*Z.of_nat (P k))*12+240+20*(3*x)) by ring.
 replace (3*x) with (r*V-1192*4^Z.of_nat k-23) by lia. rewrite Pu,Es. ring.
Qed.
Theorem lx_exact t : (2*t<=P k)%nat -> 2^(16*a)<=8*lin3e774_residue.scale (P k-2*t) ->
 15*lin3e772_index.chargeAt (P k) x=512*lin3e774_residue.scale (P k)+8*lin3e774_residue.scale (P k-2*t)-12800*4^Z.of_nat k-2620 -> False.
Proof.
 intros T2 Lo E. unfold lin3e774_residue.scale in *. destruct lx_class as (i & Ei). assert (A0:0<=a) by lia. set (e:=a) in *. replace (16*e) with (2*(8*e)) in * by ring.
 assert (Ev:2^(2*(8*e))=4^(8*e)) by (rewrite Z.pow_mul_r by (clear - e;lia);reflexivity). rewrite Ev in Lo,Ei.
 set (n:=Z.of_nat (P k-2*t)) in *. assert (N0:0<=n) by lia.
 assert (Eq:8*4^n=(3*i+1)*4^(8*e)) by lia. clear E Ei.
 assert (D0:0<4^(8*e)) by (apply Z.pow_pos_nonneg;(clear - e;lia)).
 destruct (Z_le_gt_dec (8*e) n) as [G|G].
 - replace (4^n) with (4^(n-8*e)*4^(8*e)) in Eq by (rewrite <-Z.pow_add_r by lia;f_equal;ring).
   destruct (lin3xx1_num.four_mod3 (n-8*e) ltac:(lia)) as (w & Ew). rewrite Ew in Eq.
   assert (8*(3*w+1)=3*i+1) by (apply (Z.mul_reg_r _ _ (4^(8*e)));(clear - D0 Eq G e n;lia)). lia.
 - destruct (Z.eq_dec n (8*e-1)) as [H|H].
   + replace (4^(8*e)) with (4*4^n) in Eq by (rewrite H,<-(Z.pow_succ_r 4 (8*e-1)) by lia;f_equal;ring).
     assert (Pn:0<4^n) by (apply Z.pow_pos_nonneg;lia). assert (2=3*i+1) by (apply (Z.mul_reg_r _ _ (4*4^n));lia). lia.
   + assert (Hs:16*4^n<=4^(8*e)) by (replace (4^(8*e)) with (16*4^n*4^(8*e-n-2)) by (change 16 with (4^2);rewrite <-!Z.pow_add_r by (clear - G H N0 e n;lia);f_equal;ring);
       pose proof (Z.pow_pos_nonneg 4 (8*e-n-2) ltac:(clear;lia) ltac:(clear - G H e n;lia));pose proof (Z.pow_pos_nonneg 4 n ltac:(clear;lia) N0);(clear - D0 Eq G H H0 K Lo Ra e n;nia)).
     lia.
Qed.
End Two.
End lin3yb1_mnum.

Module lin3xy3_scan.
Import List lin3e223_place lin3e41_tow lin3e570_row lin3e257_budget lin3e42_fast lin3e257_measured lin3e9_unit lin3e103_asc lin3e323_land
 lin3e594_prefix lin3e664_solid lin3e669_align lin3e544_head lin3e525_tick lin3e577_tick lin3e8_arith lin3e34_tr lin3e672_lean lin3e15_ucls lin3e9_inv
 lin3e11_inv lin3e530_ledger lin3e259_index lin3e573_order lin3e288_reserve lin3e772_bounds lin3v12_slot.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 save lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e39_inst.lamT lin3e39_inst.kapT
 lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount lin3e642_pay.visits_left
 lin3e565_tail.thirdLength lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss lin3e632_row.exactRow lin3e653_start.horizonX
 lin3e653_start.horizonY rowPrice lin3e550_first.firstPrice lin3e584_row.profile rowFund lin3e540_touch.atDate lin3e502_date.first_date
 lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg KR AP afterLean behindLean lin3e675_turn.canTurn
 lin3e675_zero.fitsRow lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit.
Local Notation dueL b k Q := (@lin3h15_e504_hist.due b k Q).
(* The contact visit of an occupied root above and between the bands, route free (b = the origin flag, true: the line).
   short_scanL : C odd, price x of marker (C+1)/2 at most AP: the scan every such visit starts from;
   midL, mid_scanL, mid_walk : the ordinary merge visit when the digits of x say so (mergesAt);
   mid_band    : 112 X < 15 A, A < 8 X + 3 P + 12 gives midL on the line. *)
Import lin3x08_tick.
Local Notation firstOverL := lin3h68_root.firstOverL.
Definition capL (b:lin3h15_base.Line) k C := C mod 2=1 /\ (valueAt (lowD k 3) (dueL b k 0) C (markerAt 2 C)<=AP (upperP k))%Z.
Definition midL (b:lin3h15_base.Line) k C := lin3v12_mid.mergesAt (lowD k 3) (valueAt (lowD k 3) (dueL b k 0) C (markerAt 2 C)) /\ capL b k C.
Theorem short_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> capL b k C ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F [Odd Cp].
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (lin3h70_root.bottom_ageL b k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact Cp.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_landL b k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_landL b k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP. pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.
Theorem mid_scanL b k C :
 let d:=lowD k 3 in let r:=dueL b k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> firstOverL b k C -> midL b k C ->
 lin3v12_mid.midScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F (Mg & Cp). destruct (short_scanL b k C K F Cp) as ((D & Reg & Gap & T & X0) & LP & RL & New). fold d r m P a rs in D,Reg,Gap,T,X0,LP,RL,New.
 split;[|exact (conj LP (conj RL New))]. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact T|]. split;[exact X0|]. fold P. rewrite LP. split;[exact Mg|].
 unfold rs,saved,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity.
Qed.
Theorem mid_walk b k C G a z R :
 let P:=upperP k in let m:=markerAt 2 C in
 let v:=(m,sixGap P,Some (hold P G a),@None N) in
 7<=k -> firstOverL b k C -> midL b k C -> rich P G -> (0<=a)%Z -> (4100<=hold P G a)%N ->
 walks P (dueL b k C) (@lin3h15_e505_step.line b k C v z) R (@lin3h15_e505_step.line b k (S C) (@lin3h15_e505_step.advance b k C v) z) R /\
 intact (lowD k 3) (dueL b k 0) (S C) m.
Proof.
 intros P m v K F Price Rich Pos Hg.
 set (d:=lowD k 3). set (r:=dueL b k 0).
 destruct (mid_scanL b k C K F Price) as (Scan & LP & RL & New). fold d r m in Scan,LP,RL,New.
 change (dP d) with P in Scan,LP,RL.
 split;[|exact New].
 destruct (lin3h70_root.bottom_readyL b k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. fold d r in V.
 assert (MC:m<=C) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);pose proof (proj1 (proj2 Price)) as O;
   pose proof (Nat.div_mod C 2 ltac:(lia));lia).
 pose proof (floor_value d r C m V MC) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 change (dP d) with P in Reg,HOG,HKU.
 pose proof (proj2 (proj2 Price)) as XA. change (upperP k) with P in XA. fold d r m in XA.
 pose proof (large_any P (valueAt d r C m) G a (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (C0:0<C) by (pose proof (Nat.div_mod C 2 ltac:(lia));pose proof (proj1 (proj2 Price));lia).
 assert (W1:@lin3h15_e504_class.writes b k C m=saved d r C m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (W2:@lin3h15_e504_class.writes b k (S C) m=saved d r (S C) m) by (symmetry;apply lin3h90_root.bottom_writesL;lia).
 assert (CX:rowIn d r C=dueL b k C) by (apply lin3h70_root.bottom_cashL;lia).
 assert (XE:lin3e257_gate.outR d (dueL b k C) m=valueAt d r C m) by (rewrite <-CX;reflexivity).
 unfold lin3h15_e505_step.line,lin3h15_e505_step.advance,localNext,v,lin3h15_e505_step.frame. cbv zeta.
 fold d. change (dP d) with P. rewrite XE,W1,W2,<-CX,<-RL,<-LP.
 refine (lin3ya6_mid.mid_merge d (rowIn d r C) (saved d r C m) (hold P G a) z R Scan Hg _ _);change (dP d) with P;rewrite LP.
 - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
   assert (0<=valueAt d r C m)%Z by lia. nia.
 - exact Room.
Qed.
Theorem mid_band k C : 7<=k -> firstOverL true k C -> C mod 2=1 -> lin3e774_residue.middle (upperP k) (lin3yb1_mnum.lx k C) -> midL true k C.
Proof.
 intros K F Odd M. assert (C1:1<=C) by (pose proof (Nat.div_mod_eq C 2);lia). destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. pose proof V as (Lv & Reg & _).
 pose proof (lin3x05_good.first_good k (lin3yb1_mnum.lx k C) ltac:(lia) (lin3yb1_mnum.lx_res k C K F C1) M) as Gd.
 split;[exact (lin3v12_mid.middle_at (lowD k 3) (lin3yb1_mnum.lx k C) Lv Reg M Gd)|]. split;[exact Odd|]. change (lin3yb1_mnum.lx k C<=AP (upperP k))%Z.
 destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). pose proof (lin3e38_sz.AP_R _ Rg) as AE. pose proof (lin3e38_sz.L_A _ Rg) as LA. pose proof (lin3e38_sz.A_big _ Rg) as Bg. pose proof (lin3e38_sz.n_A _ Rg) as NA.
 destruct M as (_ & Hi). unfold lin3e772_index.chargeAt,lin3e774_residue.scale in Hi. lia.
Qed.
End lin3xy3_scan.

Module lin3yb1_mslot.
(* The slot of the line's root row at date 4m+12+t, t = 0..3, from the root limit up to 4m+11+t alone.
   oddSlot  : t = 1 a full fee and no word, t = 3 the train cost of two early prices and a saved word;
   evenSlot : t = 0 the refund gap and no word, t = 2 the middle fee and a saved word. Each comes with the facts that a contact above AP needs. *)
Import List lin3e512_turn lin3e35_kap lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast lin3h15_e505_step.
Local Opaque lin3e227_relay.balanceAt.
Local Notation P k := (upperP k).
Local Notation KR := lin3e9_unit.KR.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation p4 := lin3e93_sweep.p4.
Definition oddSlot (p:nat) (a b:option N) : Prop :=
 (exists g,a=Some g /\ b=None /\ lin3xu3_back.fullFee p g /\ lin3e776_enough.enoughSlot p g) \/
 (exists v1 v2 gf,a=Some (lin3e271_full.train_cost p v1 v2) /\ b=Some gf /\ lin3e722_price.earlyPrice p v1 /\ lin3e722_price.earlyPrice p v2 /\ lin3h97_link.pairOK p (lin3e271_full.train_cost p v1 v2) gf /\
   lin3e776_enough.enoughSlot p (lin3e271_full.train_cost p v1 v2)).
Definition evenSlot (p:nat) (G:N) (b:option N) : Prop :=
 (4096<=G)%N /\ (KR p+tollL p<=Z.of_N G)%Z /\ (Z.of_N G<=64*p4 (Pnx p))%Z /\ lin3xt2_read.wordOK p G b.
Section Slot.
Variables (n m:nat).
Local Notation ka := (level n).
Hypothesis K : 7<=ka.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation mk C := (lin3e259_index.markerAt 2 C).
Lemma regA : RegA (P ka). Proof. exact (regA_PL ka 1 ltac:(lia)). Qed.
Lemma mod_four : P ka mod 4=0. Proof. replace (P ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;lia). apply Nat.Div0.mod_mul. Qed.
Lemma early v j c : (forall Q,Q<=c -> RLt ka Q) -> 2<=v -> v<=c -> j=mk v -> lin3e722_price.earlyPrice (P ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j).
Proof. intros H L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). Qed.
Lemma refund_tag : (forall Q,Q<=4*m+11 -> RLt ka Q) -> lin3e715_saved.taggedGap (Pnx (P ka)) (@lin3h17_e512_turn.refund true ka (2*m+4)).
Proof.
 intro H. destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) regA mod_four (early (2*(2*m+4)+1) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T1)
   (early (2*(2*m+4)+2) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T2) (early (2*(2*m+4)+3) (S (S (2*m+4))) _ H ltac:(lia) ltac:(lia) T3)) as Zr.
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as T. rewrite N2Z.id in T. exact T.
Qed.
Lemma refund_big : level n<=16*m+43 -> (forall Q,Q<=4*m+11 -> RLt ka Q) -> rich (P ka) (@lin3h17_e512_turn.refund true ka (2*m+4)).
Proof.
 intros HD H. apply (@lin3h18_call.refund_rich true ka (2*m+4) K).
 apply H. lia.
Qed.
Theorem slot_one : level n<=16*m+43 -> (forall Q,Q<=4*m+12 -> RLt ka Q) ->
 exists a b,lin3x03_mid.cutRow n m 1=(mk (4*m+13),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b=None.
Proof.
 intros HD Lim. assert (E:lin3x03_mid.cutRow n m 1=@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))) by reflexivity.
 rewrite lin3x32_rootp.one_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=4*m+11 -> RLt ka Q) by (intros Q HQ;apply Lim;lia).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (early (2*((2*m+4)+2)) ((2*m+4)+2) _ Lim ltac:(lia) ltac:(lia) T4) as (X0 & X1 & _).
 pose proof (proj1 regA) as Rg.
 destruct (lin3f54_fee.hold_fee (P ka) _ _ Rg (refund_tag H) X0 X1) as [(Fl & Fu & Fr) Bg].
 pose proof (refund_big HD H) as Rich. pose proof (lin3xu3_num.hold_big (P ka) _ _ Rg Rich X0) as B.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);(clear;lia)|].
 split;[left;eexists;split;[reflexivity|split;[reflexivity|split]]|reflexivity].
 - split;[split;[|exact Fu]|exact Fr]. pose proof (lin3e774_residue.scale_pos (P ka)). nia.
 - exact (lin3exk_root.hold_enough _ _ _ Rg Rich X0).
Qed.
Theorem slot_three : (forall Q,Q<=4*m+14 -> RLt ka Q) ->
 exists a b,lin3x03_mid.cutRow n m 3=(mk (4*m+15),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b<>None.
Proof.
 intro H.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true ka (S (S (2*((2*m+4)+2)))) (@advance true ka (S (2*((2*m+4)+2))) (@advance true ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3x17_rootq.root_slot n m K H)) as Sl. rewrite E in Sl|-*. clear E. change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (early (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (early (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);lia|].
 split;[right;do 3 eexists;split;[reflexivity|split;[reflexivity|split;[exact Pb|split;[exact Pc|split;[exact Pr|]]]]]|discriminate].
 exact (lin3e776_enough.fee_enough (P ka) _ _ (proj1 regA) (proj1 Pb) (proj1 Pc)).
Qed.
Theorem slot_zero : level n<=16*m+43 -> (forall Q,Q<=4*m+11 -> RLt ka Q) ->
 exists G b,lin3x03_mid.cutRow n m 0=(mk (4*m+12),G,None,b) /\ evenSlot (P ka) G b /\ b=None.
Proof.
 intros HD H. destruct (refund_tag H) as ((A1 & A2) & T1). destruct (lin3x10_leanroot.rich_slot _ _ regA (refund_big HD H)) as (G0 & Rm).
 exists (@lin3h17_e512_turn.refund true ka (2*m+4)),(@None N). split;[|split;[split;[exact G0|split;[lia|split;[exact A2|exact T1]]]|reflexivity]].
 assert (Em:mk (4*m+12)=2*m+4+2) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);lia). rewrite Em. reflexivity.
Qed.
Theorem slot_two : (forall Q,Q<=4*m+13 -> RLt ka Q) ->
 exists G b,lin3x03_mid.cutRow n m 2=(mk (4*m+14),G,None,b) /\ evenSlot (P ka) G b /\ b<>None.
Proof.
 intro H. pose proof (proj1 (lin3x14_rootg.root_slot n m K H)) as Sl. rewrite lin3x14_rootg.root_form in Sl|-*. rewrite (lin3h99_nine.two_adv ka (2*((2*m+4)+2)) (2*(2*m+4)+5) ((2*m+4)+2)) in Sl|-*.
 change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & ((A1 & A2) & T1) & Pb & Ch & Rb).
 destruct (lin3h99_price.tops (2*m+4)) as (T1' & T2 & T3 & T4 & T5).
 pose proof (early (2*(2*m+4)+5) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) T5) as E5.
 pose proof (lin3xt2_even.middle_big _ _ regA E5) as Mb.
 pose proof (proj1 regA) as Rg. pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as Bg. pose proof (lin3e38_sz.n_A _ Rg) as NA.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 1);lia|].
 split;[|discriminate]. split;[|split;[exact Mb|split;[pose proof (lin3f27_link.p4_nonneg (Pnx (P ka)));lia|exact (conj T1 (conj Pb (conj Ch Rb)))]]].
 assert (T0:(0<=tollL (P ka))%Z) by (unfold lin3e227_upper.tollL;(clear - Bg L1 NA U1;lia)). lia.
Qed.
End Slot.
End lin3yb1_mslot.

Module lin3yb1_mway.
(* From the last call to the stop when the root row misses at its date C = 4m+12+t, any t <= 3, on the line.
   visitAt  : the last visit from the slot (gap G, fee a, word b) at date C walks to a kept row with bottom B.
   way_gen  : visitAt gives refusedAt n (C+1) ((C+1)/2) (B rows).
   visit_high, visit_fall, visit_lean (C odd), visit_even (C even): the four visits when the price x = lx k C lies between AP and the toll. *)
Import List Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3d25_window lin3e9_unit lin3e221_loop lin3e223_place lin3h05_origin lin3e512_turn
 lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3h15_base lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3b1_jump
 lin3e35_hcr lin3e35_kap lin3e15_ucls lin3e11_inv lin3e8_arith lin3e9_inv.
Local Open Scope nat_scope.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation saved := lin3e594_prefix.saved.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation scale := lin3e774_residue.scale.
Local Notation intact := lin3e664_solid.intact.
Local Opaque lin3e227_relay.balanceAt.
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation up n := (upperP (level n)).
Local Notation lx := lin3yb1_mnum.lx.
Definition visitAt (n C:nat) (G:N) (a b:option N) (B:list run->list run) : Prop := intact (low n) (seed n) C (markerAt 2 C) -> forall R,
 exists T0 z0 w Y,runsZ (up n) z0 T0=trailRuns (passGaps (low n) (seed n) C (markerAt 2 C)++[G]) (runsA (up n) a (runsB (up n) b R)) /\
  lin3e672_lean.walks (up n) (@lin3h15_e504_hist.due true (level n) C) z0 T0 w Y /\ lin3e716_rear.kept (low n) (seed n) (S C) (S C/2) Y w (B R).
Theorem way_gen n m t G a b B : 7<=level n -> level n<=16*m+43 -> t<=3 -> let C:=lin3x03_mid.cutDate m t in
 lin3h68_root.firstOverL true (level n) C -> S C<lastTurnL (level n) -> (forall Q,Q<C -> lin3h05_origin.roomAtO true n Q) ->
 lin3x03_mid.cutRow n m t=(markerAt 2 C,G,a,b) -> visitAt n C G a b B ->
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c -> exists dst,c -[tm]->* dst /\ lin3ya7_exit.refusedAt n (S C) (S C/2) (B (rowsRuns ws X)) FbN dst.
Proof.
 intros K7 HD T3 C F Late Room Er Vi FbN ws X c (T1 & post1 & Fr & Y & W2). pose proof F as (Lim & Over).
 assert (Cp:0<C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 destruct (lin3x03_root.root_quietC n m t T3 HD K7 Lim Room FbN T1 post1 c Y Fr) as (c3 & Run3 & (Far & O & _ & So)).
 change (@lin3x03_quiet.quietRow true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))) t) with (lin3x03_mid.cutRow n m t) in Far.
 change (2*(2*m+4+2)+t) with C in Far,O,So. rewrite Er in Far.
 assert (Sv:saved (low n) (seed n) C (markerAt 2 C)=@lin3h15_e504_class.writes true (level n) C (markerAt 2 C)) by (apply lin3h90_root.bottom_writesL;[clear - K7;lia|exact Cp]).
 assert (Old:intact (low n) (seed n) C (markerAt 2 C)) by (unfold lin3e664_solid.intact;rewrite Sv;exact So).
 pose proof (lin3x10_root.ready_any n C K7 F Late) as RR.
 destruct (Vi Old (rowsRuns ws X)) as (T0 & z0 & w & Y0 & E0 & Act & Kp).
 assert (Fr0:lin3h07_young.freeAtT n FbN T0 C z0 c3).
 { refine (lin3x03_site.free_split n FbN T1 C _ c3 _ _ Far _). rewrite E0,<-W2. unfold lin3e594_prefix.passGaps. rewrite Sv. unfold lin3h15_e505_step.line,lin3h15_e505_step.frame.
   cbn [lin3e34_tr.lvOf lin3e20_zone.runsZ]. reflexivity. }
 destruct (lin3x10_root.over_refusal n C (B (rowsRuns ws X)) K7 RR FbN T0 z0 c3 (lin3x03_site.date_early n C K7 Lim Over) Fr0 (ex_intro _ w (ex_intro _ Y0 (conj Act Kp)))) as (dst & Run4 & At).
 exists dst. split;[exact (evstep_trans _ _ _ _ Run3 (progress_evstep _ _ _ Run4))|exact At].
Qed.
(* The odd date *)
Local Open Scope Z_scope.
Definition pastX (P:nat) (x:Z) : Prop := AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1).
Lemma past_ap k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> AP (upperP k)<lx k C -> AP (upperP k)+14*Z.of_nat (upperP k)+118<=lx k C.
Proof.
 intros K F C1 Lo. pose proof (lin3yb1_mnum.lx_res k C K F C1) as Res.
 destruct (lin3e695_drop.lined_residue (lin3e257_measured.lowD k 3) (lx k C) (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) Res Lo) as (Cl & Gt).
 change (lin3e41_tow.dP (lin3e257_measured.lowD k 3)) with (upperP k) in Cl,Gt. unfold lin3e695_band.clearDigit in Cl. cbv zeta in Cl.
 set (dl:=lin3e257_measured.lowD k 3) in *.
 set (u:=lin3e15_cross.uD (lin3e41_tow.dcl dl)) in *. set (b:=Z.of_N (lin3e15_ucls.ub (lin3e41_tow.dcl dl))) in *. set (M:=lin3e9_inv.mZ (lin3e41_tow.dh dl)) in *.
 assert (U0:0<=u) by (unfold u;vm_compute;discriminate). assert (B0:0<=b) by (unfold b;lia).
 destruct Cl as (_ & Cl). pose proof (lin3e9_inv.mZ_pos (lin3e41_tow.dh dl)) as M0. fold M in M0.
 set (v:=lx k C-b-AP (upperP k)-u) in *. assert (V0:0<v) by (unfold v;lia).
 replace (AP (upperP k)+u-(lx k C-b)) with (-v) in Cl by (unfold v;lia).
 pose proof (Z.div_mod (-v) M ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-v) M ltac:(lia)) as Bd.
 assert (Q0:-v/M<0) by (apply Z.div_lt_upper_bound;lia). assert (Q:-v/M<=-1) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ M ltac:(lia) Q) as Q2. unfold v in *. lia.
Qed.
Theorem past_slot k C : (7<=k)%nat -> lin3h68_root.firstOverL true k C -> (1<=C)%nat -> AP (upperP k)<lx k C<tollL (upperP k) -> lx k C<=9*scale (upperP k) -> pastX (upperP k) (lx k C).
Proof.
 intros K F C1 Pr Hi. pose proof (past_ap k C K F C1 (proj1 Pr)) as Lo. destruct (lin3yb1_mnum.lx_nums k C K F C1) as (Rg & _). split;[exact Pr|]. set (P:=upperP k) in *. set (x:=lx k C) in *.
 pose proof (proj1 Rg) as B0. pose proof (lin3e38_sz.UK_R P Rg) as TE. pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 assert (TE':tollL P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) by exact TE.
 pose proof (lin3xe3_num.toll_U (P-1)) as T1. pose proof (lin3e108_end.UKg_gen (P-1) ltac:(lia)) as U1. pose proof (lin3e108_end.AP_UKg (P-1) ltac:(lia)) as A1. rewrite U1 in T1,A1.
 pose proof (lin3xe3_num.toll_U P) as T0. pose proof (lin3e108_end.UKg_gen P ltac:(lia)) as U0. rewrite U0 in T0.
 pose proof (lin3s7_blk.LpN_S (P-1)) as L1. replace (S (P-1)) with P in L1 by lia.
 pose proof (lin3xe3_num.kap_small P) as K0. pose proof (lin3xe3_num.kap_small (P-1)) as K1.
 change (4^Z.of_nat P) with (scale P) in *. lia.
Qed.
Local Close Scope Z_scope.
Section Odd.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation m := (markerAt 2 C).
Local Notation x := (lx (level n) C).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Odd : C mod 2=1.
Lemma one_le : 1<=C. Proof. pose proof (Nat.div_mod_eq C 2). lia. Qed.
Lemma half_mark : m=S (C/2) /\ C/2<C /\ C/2<=C-1 /\ C=S (C-1) /\ m<=C /\ S C/2=m.
Proof.
 split;[|split;[|split;[|split;[|split]]]].
 5:{ apply lin3yb1_mnum.mark_le. exact one_le. }
 5:{ exact (lin3x10_mergeroot.half_odd C Odd). }
 all:unfold lin3e259_index.markerAt;pose proof (Nat.div_mod C 2 ltac:(discriminate)) as E;rewrite Odd in E;assert ((C+1)/2=S (C/2)) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia);lia.
Qed.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma scan_past : pastX P x ->
 let a:=lin3e570_row.rowIn d r C in let rs:=saved d r C m in
 lin3xu2_row.highScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros (_ & Lo & Hi) a rs. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. pose proof V as (D & Reg & Cap & Low). change (dP d) with P in *.
 destruct (lin3e323_land.bottom_ledger k 3 ltac:(clear - K;lia)) as (_ & _ & _ & _ & Gap). change (dP d) with P in Gap.
 destruct half_mark as (E1 & E2 & E3 & E4 & MC & _).
 pose proof (lin3x10_mergeroot.early_bounds n C K F Odd Pr) as Now. change (dP d) with P in Now.
 destruct (lin3x10_mergeroot.early_paid n C K F Odd Pr) as [Pay New].
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. split;[exact (lin3e669_align.floor_value d r (C-1) i V ltac:(clear - I E4 MC;lia))|].
   exact (Z.le_trans _ _ _ (lin3e573_order.mark_order d r (C-1) i C i D Cap ltac:(clear - I E4 MC;lia) ltac:(clear - I MC;lia) ltac:(clear;lia) (le_n _)) (proj2 (Now i ltac:(clear - I;lia)))). }
 assert (Sol:intact d r C m) by (unfold lin3e664_solid.intact,lin3e544_head.solid;eapply Forall_impl;[|exact B];intros v Hv;exact (Gap v Hv)).
 destruct (lin3e664_solid.solid_record d r C m D Sol MC) as [Last Rest]. change (dP d) with P in Last,Rest. fold a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold lin3e594_prefix.passGaps,lin3e11_inv.gapsOf. change (dP d) with P. fold rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by (clear - Gap;lia). clear. lia. }
 assert (NL:lin3e34_tr.newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lin3e525_tick.lastPaid P a rs=x) by (unfold lin3e525_tick.lastPaid;rewrite NL,trR_last;exact Last).
 assert (RL:removelast (lin3e34_tr.newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia). reflexivity. }
 split;[|exact (conj LP (conj RL New))].
 pose proof (proj1 Reg) as Big. pose proof (proj1 Pr) as X0.
 assert (AP0:(0<=AP P)%Z) by (pose proof (proj1 (lin3e672_budget.two_landings P Reg)) as T;clear - T;lia).
 assert (Land:(0<=lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x)%Z /\ LandG (dcl d) (P-1) (Z.to_N (lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x))).
 { pose proof (lin3e38_win.P2_ka k ltac:(clear - K;lia)) as Size. change (Pnx (PK k)) with P in Size.
   apply (lin3xu2_inst.high_land d x (lin3e679_cfz.bottom_wide k (PeanoNat.Nat.lt_le_incl _ _ K)));[change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|change (dP d) with P;change (dh d) with (k+5);clear - Size Big;lia|exact (lin3yb1_mnum.lx_res k C K F one_le)|].
   split.
   - change (Z.of_N (9*N.of_nat (P-1)+108+3)<=x-tollL P+tollL (P-1))%Z. clear - Lo Big. lia.
   - change (ub (dcl d)) with 3%N. change (lin3e15_cross.uD (dcl d)) with 4%Z.
     pose proof (lin3e38_sz.AP_R P Reg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(clear - Big;lia)) as A1.
     pose proof (lin3r13_tlaw.LpN_Z (P-1)) as L1. change (dP d) with P. lia. }
 unfold lin3xu2_row.highScan. change (dP d) with P. cbv zeta. rewrite LP. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[clear - X0 AP0;lia|exact Land]].
 rewrite RL. unfold lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by (clear;lia).
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. split;[exact (Now i ltac:(clear - I;lia))|exact (proj2 (Pay i ltac:(clear - I;lia)))].
Qed.
Lemma slot_past : pastX P x -> exists a b G,lin3xu2_core.highSlot P x a b G.
Proof.
 intro Ps. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in Scan,LP. set (rs:=saved d r C m) in *. set (a:=lin3e570_row.rowIn d r C) in *.
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _].
 pose proof (lin3e669_align.floor_value d r C 0 V ltac:(clear;lia)) as A0. rewrite (lin3xu3_back.value_zero d r C (proj1 V)) in A0. fold a in A0.
 change (lin3e41_tow.dlo d) with (lin3e38_fin.lo2K k) in A0. unfold lin3e38_fin.lo2K in A0.
 destruct (lin3xu2_row.enter_row d a rs 0%N 0%N (Z.to_N (a+Z.of_N (lin3e9_unit.bOf (S (lin3e41_tow.dP d)) 0))) Scan (N.le_0_l _) ltac:(rewrite Z2N.id by (clear - A0;lia);clear - A0;lia)) as (Bs & u & b & G & _ & _ & Sl & _).
 change (lin3e41_tow.dP d) with P in Sl. rewrite LP in Sl. exists u,b,G. exact Sl.
Qed.
Definition backB (back:nat -> Z -> N -> list run -> list run) (p:nat) (y:Z) (a b:option N) (X:list run) : list run := match a with Some g => back p y g (runsB p b X) | None => [] end.
Lemma visit_from g b back : pastX P x ->
 (forall R,let a:=lin3e570_row.rowIn d r C in let rs:=saved d r C m in
   lin3e672_lean.walks P a [(lin3e11_inv.gapsOf P rs++[sixGap P],Some g,None)] R [(lin3e11_inv.gapsOf P (removelast (lin3e34_tr.newL P a rs)),None,None)] (back P x g R)) ->
 visitAt n C (sixGap P) (Some g) b (backB back P x (Some g) b).
Proof.
 intros Ps Wk _ R. destruct (scan_past Ps) as (_ & _ & RL & New). pose proof (Wk (runsB P b R)) as W. cbv zeta in W,RL. rewrite RL in W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - destruct half_mark as (_ & _ & _ & _ & _ & ->). split;[exact New|]. reflexivity.
Qed.
Theorem visit_high i g b : k+5+S i<P -> pastX P x -> lin3xu2_core.onStrip P (S i) x -> lin3e776_enough.enoughSlot P g ->
 visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.highBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fee. apply (visit_from g b (fun p=>lin3xu2_row.highBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fee).
Qed.
Theorem visit_fall i g b : k+5+S i<P -> pastX P x -> (512*scale P<15*lin3e772_index.chargeAt P x)%Z -> (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) ->
 visitAt n C (sixGap P) (Some g) b (backB (fun p=>lin3xu2_row.leanBack p i) P x (Some g) b).
Proof.
 intros J Ps On Fell. apply (visit_from g b (fun p=>lin3xu2_row.leanBack p i) Ps). intro R. destruct (scan_past Ps) as (Scan & LP & _). cbv zeta in *.
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R i ltac:(clear - K;lia) J Scan) as W. cbv zeta in W. change (dP d) with P in W. rewrite LP in W. exact (W (lin3yb1_mnum.lx_res k C K F one_le) On Fell).
Qed.
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Lemma drop_any : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) (lin3yb1_mnum.lx_res k C K F one_le) Pr)). Qed.
Theorem visit_lean a b : (lin3xe3_num.overrun P x<=0)%Z ->
 visitAt n C (sixGap P) a b (fun R=>trailRuns [sixGap P] (lin3exi_walk.leanRear P x Kf a b R)).
Proof.
 intros Rm Old R. destruct (lin3x10_mergeroot.early_paid n C K F Odd Pr) as [Pay New].
 destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V _]. destruct half_mark as (_ & _ & _ & _ & MC & E2).
 pose proof (lin3xe3_root.big_up k (PeanoNat.Nat.lt_le_incl _ _ K)) as Big.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a b R V Big MC Old Pay Pr Rm drop_any) as W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact New|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Odd.
(* The even date *)
Section Even.
Variables (n C:nat).
Local Notation k := (level n).
Local Notation P := (up n).
Local Notation d := (low n).
Local Notation r := (seed n).
Local Notation x := (lx (level n) C).
Local Notation Kf := (lin3e716_rear.fall (low n) (lx (level n) C)).
Hypothesis K : 7<=k.
Hypothesis F : lin3h68_root.firstOverL true k C.
Hypothesis Ev : C mod 2=0.
Hypothesis C1 : 1<=C.
Hypothesis Pr : (AP P<x<tollL P)%Z.
Lemma drop_even : lin3e675_drop.dropAt d x Kf.
Proof. exact (proj2 (lin3e695_drop.aligned_drop d x (lin3e695_base.root_lined k (PeanoNat.Nat.lt_le_incl _ _ K)) (lin3yb1_mnum.lx_res k C K F C1) Pr)). Qed.
Theorem visit_even G b : (4096<=G)%N -> (KR P+tollL P<=Z.of_N G)%Z ->
 visitAt n C G None b (fun R=>trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G Kf None b R)).
Proof.
 intros Min Room Old R. destruct (lin3h70_root.bottom_readyL true k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. destruct (lin3x10_root.half_even C Ev) as [E1 E2].
 pose proof Pr as Pr'. pose proof drop_even as Dr. unfold lin3yb1_mnum.lx in Pr',Dr |- *. rewrite E1 in Pr',Dr,Old|-*. set (h:=C/2) in *.
 assert (UH:h<=C) by (unfold h;pose proof (Nat.Div0.mul_div_le C 2) as X;clear - X;lia).
 destruct (lin3e664_prefix.usable d r C V) as (Mw & Next & Bounds).
 assert (Eq:lin3e659_bound.wideMarker d r C=h).
 { destruct (lt_dec (lin3e659_bound.wideMarker d r C) h) as [J|J];[|unfold h in *;clear - J Mw;lia].
   pose proof (proj1 (lin3e695_edge.first_iff d r C V Rap) (or_introl J)) as W.
   change (tollL P<=valueAt d r C h)%Z in W. clear - W Pr'. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:lin3e594_pass.paidSteps d r C h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - refine (lin3x08_tick.bottom_landL true k C C i K F (le_n _) _ (Bounds i J)). unfold lin3e259_index.markerAt,h in *. pose proof (Nat.Div0.div_le_mono C (C+1) 2 ltac:(clear;lia)) as X. clear - X J. lia. }
 pose proof (lin3xt2_walk.slot_leanG d r C h _ G None b R V Min Room UH Old Paid Pr' Dr) as W.
 rewrite (lin3h70_root.bottom_cashL true k C) in W by (clear - K;lia).
 do 4 eexists. split;[|split;[exact W|]].
 - reflexivity.
 - rewrite E2. split;[exact Next|]. unfold lin3e672_lean.afterLean. cbn [lin3e20_zone.runsZ lin3e20_zone.runsA lin3e20_zone.runsB].
   rewrite lin3e323_base.split_trail. reflexivity.
Qed.
End Even.
End lin3yb1_mway.

Module lin3xy3_mid.
(* The line's occupied root at C = 4m+13 in the middle band: arrival and refusal; the visit is lin3xy3_scan.mid_walk. *)
Import List Znumtheory Zpow_facts lin3r_rules lin3b2_rle lin3e221_loop lin3h07_all lin3e223_place lin3h05_origin lin3e512_turn lin3h15_e504_hist
 lin3h15_e525_plan lin3e41_tow lin3e20_zone lin3e34_tr lin3h15_e505_clock lin3e288_reserve lin3e505_clock lin3e525_tick lin3h15_e505_step
 lin3h16_e511_scale lin3h17_e512_turn lin3h17_e546_gate lin3h18_cycle.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation rootReady := lin3x08_ready.rootReady.
Local Opaque lin3e227_relay.balanceAt.
Section Occ.
Variables (n:nat) (m:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Local Notation paidRoot D := (lv up (lin3e525_tick.afterCarry up (@due true (level n) (2*D+3))
  (@lin3h15_e504_class.writes true (level n) (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true (level n) D))).
Local Notation DL := (2*m+4).
Local Notation CR := (2*(DL+2)+1).
Local Notation row t := (@lin3x03_quiet.quietRow true ka (2*(DL+2)) (startRow (DL+2) (rfd DL)) t).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Hypothesis K : 7<=ka.
Hypothesis HD : ka<=16*m+43.
Hypothesis Lim : forall Q, Q<CR -> @rootLimit true ka Q.
Hypothesis Room : forall Q, Q<CR -> lin3h05_origin.roomAtO true n Q.
Hypothesis Over : ~ @rootLimit true ka CR.
Hypothesis Price : lin3xy3_scan.midL true ka CR.
Hypothesis Late : S CR<lastTurnL ka.
Lemma band_over : lin3h68_root.firstOverL true ka CR.
Proof. split;[intros q Hq;exact (Lim q Hq)|exact Over]. Qed.
Lemma band_odd : CR mod 2=1.
Proof. exact (proj1 (proj2 Price)). Qed.
Lemma band_ready : rootReady n (S CR).
Proof. exact (lin3x08_ready.ready_after n CR K band_over band_odd Late). Qed.
Lemma band_slot : exists a:Z,(0<=a)%Z /\ lin3e288_reserve.rich up (rfd DL) /\
 row 1=(markerAt 2 CR,lin3e525_tick.sixGap up,Some (lin3e288_reserve.hold up (rfd DL) a),@None N).
Proof.
 exists (lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)).
 assert (K7:7<=ka) by (clear - K;lia).
 split;[|split].
 - destruct (lin3h70_root.bottom_readyL true ka (PeanoNat.Nat.lt_le_incl _ _ K7)) as [V _].
   assert (E:lin3e257_gate.outR d0 (@due true ka (2*(DL+2))) (DL+2)=lin3e573_order.valueAt d0 r0 (2*(DL+2)) (DL+2)).
   { rewrite <-(lin3h70_root.bottom_cashL true ka (2*(DL+2))) by (clear - K;lia). reflexivity. }
   rewrite E. pose proof (lin3e669_align.floor_value d0 r0 (2*(DL+2)) (DL+2) V ltac:(clear;lia)) as X.
   pose proof (proj1 V) as (_ & _ & _ & LO & _). exact (Z.le_trans _ _ _ LO X).
 - apply (@lin3h18_call.refund_rich true ka DL K7).
   apply Lim. clear. lia.
 - assert (E:markerAt 2 CR=S (DL+2)).
   { unfold lin3e259_index.markerAt. replace (CR+1) with (S (DL+2)*2) by (clear;lia). apply Nat.div_mul. discriminate. }
   rewrite E. clear. cbn [lin3x03_quiet.quietRow]. unfold advance,startRow. cbn [lin3e257_budget.localNext].
   change (dP d0) with up. unfold lin3e288_reserve.hold. reflexivity.
Qed.
Lemma band_row : @advance true ka CR (row 1)=row 2.
Proof. rewrite (lin3x03_quiet.quiet_last ka 1). reflexivity. Qed.
Theorem band_step (FbN:N) (T:list run) (post:list lev) (c:Q*tape) :
 lin3x03_root.rootAtC n m 1 FbN T post c ->
 exists dst,c -[tm]->+ dst /\ freeAtT n FbN T (S CR) (@lin3h15_e505_step.line true ka (S CR) (row 2) post) dst /\
  lin3e505_clock.ordinary (S CR) (row 2) /\ lin3e664_solid.intact d0 r0 (S CR) (markerAt 2 (S CR)).
Proof.
 intros (Far & O & Fu & _). destruct band_slot as (a & A0 & Rich & Er).
 assert (Hg:(4100<=lin3e288_reserve.hold up (rfd DL) a)%N).
 { unfold lin3h15_e505_step.fundsAt in Fu. rewrite Er in Fu. exact (proj1 (proj2 Fu)). }
 destruct (lin3xy3_scan.mid_walk true ka CR (rfd DL) a post T K band_over Price Rich A0 Hg) as [Act So].
 rewrite <-Er,band_row in Act.
 rewrite <-lin3h07_all.free_true in Far.
 assert (FD:lin3h05_origin.first_dateO true ka<=CR).
 { exact (lin3x03_site.date_early n CR K Lim Over). }
 rewrite (@lin3h15_e525_plan.amount_at true) in Act.
 destruct (lin3h92_walk.walk_budgetO true n FbN T CR _ c T _ FD
   (lin3x03_budget.budget_beforeU n CR K ltac:(clear - FD;lia) ltac:(clear - Late;lia)) Far Act) as (dst & Run & Fr).
 rewrite lin3h07_all.free_true in Fr.
 exists dst. split;[exact Run|]. split;[exact Fr|].
 split;[|rewrite (lin3x05_slot.mark_odd CR band_odd);exact So].
 pose proof (@lin3h15_e505_clock.next_ordinary true ka CR (row 1) O) as O2. rewrite band_row in O2. exact O2.
Qed.
Theorem band_refusal (FbN:N) (T:list run) (post:list lev) (c:Q*tape) ws X :
 @rowReady true ka DL (rfd (DL-2)) ->
 freeAtT n FbN T (S (2*DL+3)) (paidRoot DL::post) c ->
 runsZ (Pnx up) post T=rowsRuns ws X ->
 exists dst,c -[tm]->+ dst /\ lin3x03_root.atRefusalV n (lin3x03_mid.cutDate m 2) (lin3x03_mid.cutRow n m 2) FbN ws X dst.
Proof.
 intros Y Fr W.
 destruct (lin3x03_root.root_quietC n m 1 ltac:(clear;lia) HD K Lim Room FbN T post c Y Fr) as (c1 & R1 & A1).
 destruct (band_step FbN T post c1 A1) as (c2 & R2 & F2 & O2 & S2).
 destruct (lin3x08_root.ready_refusal n (S CR) (row 2) K band_ready FbN T post c2 ws X ltac:(clear;lia) O2 S2 F2 W) as (dst & R3 & At).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ (evstep_progress_trans _ _ _ _ R1 R2) R3)|].
 unfold lin3x03_mid.cutRow,lin3x03_mid.cutDate. replace (2*(DL+2)+2) with (S CR) by (clear;lia). exact At.
Qed.
End Occ.
Local Notation cutDate := lin3x03_mid.cutDate.
Local Notation cutRow := lin3x03_mid.cutRow.
Definition midAt n m : Prop :=
 (forall Q,Q<4*m+13 -> @lin3h17_e546_gate.rootLimit true (level n) Q) /\ ~ @lin3h17_e546_gate.rootLimit true (level n) (4*m+13) /\
 lin3xy3_scan.midL true (level n) (4*m+13) /\
 4*m+14<lin3h92_meter.lastTurnL (level n).
Theorem root_middle n m : 7<=level n -> level n<=16*m+43 -> midAt n m ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) ->
 lin3w09_root.rootPart n m (cutDate m 2) (cutRow n m 2).
Proof.
 intros K HD (Lim & Over & Pr & Late) Room FbN ws X c (T1 & post1 & Fr & Y & W2).
 destruct (band_refusal n m K HD) with (FbN:=FbN) (T:=T1) (post:=post1) (c:=c) (ws:=ws) (X:=X) as (dst & Run & At).
 - rewrite lin3x08_plug.date_one. exact Lim.
 - rewrite lin3x08_plug.date_one. exact Room.
 - rewrite lin3x08_plug.date_one. exact Over.
 - rewrite lin3x08_plug.date_one. exact Pr.
 - rewrite lin3x08_plug.date_one. replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
 - exact Y.
 - exact Fr.
 - exact W2.
 - exists dst. split;[exact (progress_evstep _ _ _ Run)|exact At].
Qed.
Lemma mid_ready_at n m : 7<=level n -> midAt n m -> rootReady n (cutDate m 2).
Proof.
 intros K (Lim & Over & _ & Late). rewrite lin3x08_plug.date_two. apply (lin3x08_ready.ready_after n (4*m+13) K).
 - split;[exact Lim|exact Over].
 - exact (lin3x08_plug.odd_one m).
 - replace (S (4*m+13)) with (4*m+14) by (clear;lia). exact Late.
Qed.
End lin3xy3_mid.

Module lin3ya6_midroot.
(* The root in the middle band at C = 1 mod 4 (112 X < 15 A, A < 8 X + 3 P + 12).
   mid_left, mid_law : the visit with the price lin3x05_three.mergePrice, over any bottom B; mid_one_B : its RootLawB; mid_direct : the root is direct
   (lin3x05_merge.middle_root gives the price with no side condition). *)
Import List lin3e221_loop lin3r_rules lin3e223_place lin3e41_tow lin3e570_row lin3e91_chain lin3e42_fast lin3e504_hist lin3e257_measured lin3e671_law
 lin3e594_prefix lin3e669_origin lin3e669_align lin3e558_quiet lin3e525_tick lin3e577_tick lin3e578_move lin3e34_tr lin3e525_plan lin3e259_index
 lin3e573_order lin3v09_root lin3e288_reserve lin3v12_slot lin3e716_fields lin3e735_fee lin3e505_pay lin3e786_fields.
Local Opaque lin3e279_rows.child_size lin3e529_join.newRows lin3e615_edit.paidRows lin3e629_hit.digitAt lin3e634_pass.marked lin3e230_cost.thirdGap
 lin3e630_seed.fourFund lin3e631_shape.widthBudget lin3e626_kind.payBand lin3e583_four.initialBill lin3e570_slots.sentAt lin3e570_slots.keptAt
 lin3e640_stop.lastPrices lin3e584_plan.altitude lin3e626_kind.nextKind lin3e626_kind.nextSize lin3e640_stop.atTen lin3e644_drive.depthTests
 lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdValue lin3e554_source.initialUpper lin3e554_guard.upperValue lin3e584_plan.amount
 lin3e642_pay.visits_left lin3e565_tail.thirdLength lin3e653_site.stamp lin3e653_find.limitAt lin3e653_find.lostAt lin3e627_cost.firstLoss
 lin3e632_row.exactRow lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_site.fourthAge rowPrice lin3e550_first.firstPrice lin3e584_row.profile
 rowFund lin3e502_date.first_date lin3h15_e504_hist.due rootLen lin3e661_place.installed lin3e659_bound.wideMarker lin3e108_end.UKg lin3e9_unit.KR
 lin3e9_unit.AP lin3e672_lean.afterLean lin3e672_lean.behindLean lin3e675_turn.canTurn lin3e675_zero.fitsRow lin3e525_bridge.freeAt
 lin3h17_e546_gate.rootLimit lin3e720_land.slots.
Local Transparent lin3e668_wrap.extended.
Theorem mid_left n B c :
 let k:=level n in let C:=rootDate k in
 6<=k -> C mod 4=1 -> lin3x05_three.mergePrice k C -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xt2_site.leftAt n (lin3ya6_one.occBot k B) dst.
Proof.
 intros k C K Ph Price (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3). set (r:=lin3e504_hist.due k 0). set (m:=markerAt 2 C). set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3x05_slot.slots_step k C K F L12 Ph) as (G0 & a0 & Rich & Pos & S1 & S2).
 rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a b.
 change (upperP k) with P in Rich,S2,At. fold m in S2.
 destruct (lin3x05_three.root_mid k C K F Price) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New.
 pose proof (proj1 (bottom_ready k K)) as V. fold d r in V.
 pose proof (floor_value d r C m V ltac:(unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (C+1) 2);lia)) as X0.
 pose proof (proj1 (proj2 V)) as Reg. pose proof (proj1 V) as (_ & _ & _ & LO & _ & _ & _ & _ & _ & _ & _ & HOG & HKU & _ & _).
 fold P in Reg,HOG,HKU.
 pose proof (proj2 (proj2 Price)) as XA. fold d r m P in XA.
 pose proof (large_any P (valueAt d r C m) G0 a0 (regA_PL k 1 ltac:(lia)) Rich Pos XA) as Room.
 unfold MRof in Room.
 assert (XE:exitPay k C m=valueAt d r C m).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(bottom_cash k C ltac:(lia)). reflexivity. }
 rewrite XE in S2.
 assert (Hg:(4100<=hold P G0 a0)%N).
 { pose proof (proj1 (proj2 Fields)) as Stock. apply lin3e558_quiet.read_stock in Stock. destruct Stock as (_ & Hg & _). exact Hg. }
 assert (Act:lin3e672_lean.walks P (rowIn d r C) [lvOf P (saved d r C m,sixGap P,Some (hold P G0 a0),None)] T
   [lvOf P (saved d r (S C) m,middleFee P (valueAt d r C m),None,Some (save P G0 a0 (valueAt d r C m)))] T).
 { rewrite <-RL. unfold middleFee,save. cbv zeta. rewrite <-LP.
   refine (lin3ya6_mid.mid_merge d (rowIn d r C) (saved d r C m) (hold P G0 a0) [] T Scan Hg _ _);fold P;rewrite LP.
   - assert (0<=128*4^Z.of_nat P)%Z by (apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
     assert (0<=valueAt d r C m)%Z by lia. nia.
   - exact Room. }
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 destruct (lin3e673_free.free_walk n (Fb1R (S n)) T C _ c _ _ (root_room n C K F) At Act) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xt2_site.leftAt. fold k C d r m.
 exists T. eexists. split;[exact End|].
 unfold lin3ya6_one.occBot. fold C. rewrite S2,<-Out.
 exact (root_kept d r (S C) m _ _ _ T New).
Qed.
Theorem mid_law n B c : let k:=level n in 6<=k -> lin3e671_law.rootDate k mod 4=1 -> lin3x05_three.mergePrice k (lin3e671_law.rootDate k) -> lin3xi2_seed.atRootB n B c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_site.leanRearR k (lin3ya6_one.occBot k B)) dst.
Proof.
 intros k K M P At. destruct (mid_left n B c K M P At) as (mid & R1 & L). destruct (lin3xt2_site.left_site n _ mid K L) as (dst & R2 & S2).
 exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
Section Root.
Variables (n0 z:nat).
Notation n := (S n0).
Notation k := (level n).
Notation C := (rootDate k).
Theorem mid_one_B : 6<=k -> C mod 4=1 -> lin3x05_three.mergePrice k C ->
 lin3ya6_parts.RootLawB n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)).
Proof.
 intros K M P B c At. rewrite lin3ya6_parts.occ_rear by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 exact (mid_law n B c K M P At).
Qed.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem mid_direct : lin3xv2_cover.GAP_mid_one k -> lin3ya6_proot.rootDirect n0 z.
Proof.
 intros (M & Lo & Hi). assert (K:6<=k) by lia.
 pose proof (lin3xv2_cover.X_big n0 z Kz) as XB. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)) as X0.
 assert (Odd:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 assert (Sc:dP (lowD k 3)=upperP k) by (symmetry;exact (lin3i08_join.root_scale k)).
 assert (Mi:lin3e774_residue.middle (dP (lowD k 3)) (lin3x05_guard.contact k)).
 { unfold lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt. rewrite Sc. split;lia. }
 pose proof (lin3x05_merge.middle_root k K Odd Mi) as Pr. pose proof (proj2 (proj2 Pr)) as XA.
 assert (X6:(lin3x05_guard.contact k<=6*4^Z.of_nat (upperP k))%Z) by (clear - Hi X0;lia).
 intros mm St. exists (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.F1)). split;[|exact (mid_one_B K M Pr)].
 exact (lin3ya6_two.occ_walk n0 z Kz P64 lin3f27_link.F1 mm XA (or_introl (conj M X6)) (or_introl (conj M eq_refl)) St).
Qed.
End Root.
End lin3ya6_midroot.

Module lin3ya6_miss.
(* The laws of a root past AP over any bottom: law_B (from one visit), leanU_B (no drop), high_B (a strip).   The classes are in lin3ya6_miss9. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free
 lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Import lin3exi_root.
Local Notation contact := lin3x05_guard.contact.
Local Notation atRootB := lin3xi2_seed.atRootB.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Theorem leanU_B n B c : let k:=level n in
 6<=k -> rootDate k mod 2=1 -> roomy k -> atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3xv9_fall.leanB k B) dst.
Proof.
 intros k K Odd (Hi & Rm) (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c B K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_six k C K L12 Odd) as (m1 & a1 & b1 & S1). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (lin3xe3_root.big_up k K) as Big. change (upperP k) with P in Big,Hi,Rm,At. rewrite Ex in Hi,Rm.
 assert (Pr:(AP P<valueAt d r C m<tollL P)%Z) by (split;[exact (room_over P _ Big Rm)|exact Hi]).
 destruct (lin3xe3_root.early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 pose proof (proj2 (lin3e695_drop.aligned_drop d _ (lin3e695_base.root_lined k K) (lin3xe3_root.root_residue k C K F Odd) Pr)) as Dr.
 fold d r m in Dr. fold P in Dr.
 destruct (lin3xe3_root.half_facts k C K Odd) as (_ & _ & _ & _ & MC & _). fold m in MC.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a1 b1 T (proj1 (bottom_ready k K)) Big MC I Pay Pr Rm Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold lin3xv9_fall.leanB. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Theorem law_B n0 (back:list run->list run) f : let k:=level (S n0) in 6<=k -> rootDate k mod 2=1 ->
 (forall B c,atRootB (S n0) B c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB (S n0) (back B) dst) -> RootLawB n0 (lin3xt2_prod.mkG (S (rootDate k)) (markerAt 2 (rootDate k)) back f).
Proof.
 intros k K Odd St B c At. destruct (St B c At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (back B) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
Theorem high_B n0 i f : let k:=level (S n0) in 6<=k -> rootDate k mod 2=1 -> k+5+S i<upperP k -> lin3xu2_root.pastSlot k -> lin3xu2_core.onStrip (upperP k) (S i) (contact k) -> RootLawB n0 (lin3xv9_high.highR k i f).
Proof.
 intros k K Odd J (Pr & Lo & Hi) On. apply (law_B n0 (lin3xv9_high.highB k i) f K Odd). intros B c At. fold k. pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New). pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (lin3ya6_class.rootB_from (S n0) B c (fun P=>lin3xu2_row.highBack P i) K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W. exact (W Res On Fee).
Qed.
End lin3ya6_miss.

Module lin3ya6_miss7.
(* cell_direct7 : C = 3 mod 4, 399.9 X < 15 A <= 472 X: a direct root (front FV), or it is in lin3xw8b_cover.GAP_cell_thin7, which is empty. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free
 lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Section Miss7.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL lin3e699_guard.lastTurn lin3e9_unit.AP.
Theorem cell_direct7 : C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z -> lin3ya6_proot.rootDirect n0 z \/ lin3xw8b_cover.GAP_cell_thin7 k.
Proof.
 intros M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
 destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|RC];[right;split;[exact M|split;[lia|exact T]]|left].
 intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv7_root.casR k 0 FV). split.
 - destruct RC as [R|R];[exact (lin3xw8b_root.room0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)|exact (lin3xw8b_root.rung0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)].
 - exact (lin3ya6_class.rung_B n0 0 FV K Odd J1 Cap On).
Qed.
End Miss7.
End lin3ya6_miss7.

Module lin3ya6_miss9.
(* The missing root is a direct root at every level.
   fall_B9, lean_B9 : the falling and the leaning root over any bottom, with the reading floor f of lin3xx3_fit. miss_odd_direct9 : C odd, AP < contact <
   toll: a direct root (the thin sets are empty: lin3xx3_cover, lin3xx1_exact.exact_empty). miss_even_direct : C even: a direct root
   (lin3xx4_walk.even_walk_f with lin3ya6_parts.even_B). root_classes10 : every root is direct, again, or in the band lin3xw8_cover.GAP_occ_three6, which
   lin3ya6_level6.occ_three_again covers. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e573_order
 lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free
 lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3exi_root.
Local Notation contact := lin3x05_guard.contact.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Theorem fall_B9 n0 f fr : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> 6<=k -> rootDate k mod 2=1 -> k+5+(upperP k-f)<upperP k -> lin3xx3_fall.fallAt k f -> RootLawB n0 (lin3xx3_fall.fallR k f fr).
Proof.
 intros k Fo K Odd J Fa. pose proof (lin3xx3_fall.fall_numbers k f Fo K Odd J Fa) as Nm. pose proof Fa as ((Pr0 & Hx & Hi0) & _). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big.
 pose proof (lin3xv9_high.past_slot k K Odd Pr0 Hx) as (Pr & Lo & Hi). apply (lin3ya6_miss.law_B n0 (lin3xx3_fall.fallB k f) fr K Odd). intros B c At. fold k. pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New). pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 change (lin3xx3_fall.fallB k f B) with (lin3ya6_class.backB (fun P=>lin3xu2_row.leanBack P (upperP k-f-1)) k B).
 refine (lin3ya6_class.rootB_from (S n0) B c (fun P=>lin3xu2_row.leanBack P (upperP k-f-1)) K Odd At LP RL New _). intros g R Fee.
 assert (J':k+5+S (upperP k-f-1)<upperP k) by (destruct Fo as (_ & _ & Fh & _);pose proof (Nat.div_mod_eq (upperP k) 2);(clear - Big Fh H J k;lia)).
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R (upperP k-f-1) ltac:(lia) J' Scan) as W. cbv zeta in W. rewrite LP in W. apply (W Res Hi0).
 change (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH (upperP k) (upperP k-f-1) (contact k) in lin3xu2_core.fellAll q T).
 cbv zeta in Nm. destruct (lin3xu2_core.cascadeH (upperP k) (upperP k-f-1) (contact k)) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
Qed.
Theorem lean_B9 n0 f fr : let k:=level (S n0) in 6<=k -> rootDate k mod 2=1 -> lin3xx3_fall.leanAt k f -> RootLawB n0 (lin3xv9_fall.leanR k fr).
Proof.
 intros k K Odd La. destruct (lin3xx3_fall.lean_nums k f K Odd La) as (Rm & _). apply (lin3ya6_miss.law_B n0 (lin3xv9_fall.leanB k) fr K Odd). intros B c At. exact (lin3ya6_miss.leanU_B (S n0) B c K Odd Rm At).
Qed.
Section Miss.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL lin3e699_guard.lastTurn lin3e9_unit.AP.
Theorem miss_odd_direct9 : C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> lin3ya6_proot.rootDirect n0 z.
Proof.
 intros Odd Pr. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (lin3xx3_cover.floor_ok k K B) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf). set (f:=lin3xx3_cover.ff k) in *. assert (Hf:k+5<f) by (unfold f,lin3xx3_cover.ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 destruct (Z_le_gt_dec (contact k) (9*lin3e774_residue.scale P)) as [H9|H9].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*lin3e774_residue.scale P)) as [H|H].
   + destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*lin3e774_residue.scale (P-f)) (512*lin3e774_residue.scale P*lin3e774_residue.scale (P-f)-40*lin3e774_residue.scale P)) as [Hs|Hs].
     2:{ exfalso. exact (lin3xx3_cover.below_empty n0 z Kz Odd H Hs). }
     pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps.
     assert (E:S (S (P-f-1))=S (P-f)) by lia.
     assert (Hx:exists i,i<=P-f-1 /\ lin3xu2_core.onStrip P (S i) (contact k)).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. clear - AE Bg E LA Pr R1 X3 f;lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(clear - B BC E Hf Kz Vv f;lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P-f)) with (P-(P-f)) in R1 by (clear - E f;lia).
         assert (Sc:(lin3e774_residue.scale (P-(P-f))*lin3e774_residue.scale (P-f)=lin3e774_residue.scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (lin3e774_residue.scale (P-f)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P-f))*lin3e774_residue.scale (P-f)=160*(lin3e774_residue.scale P*lin3e774_residue.scale (P-f))-40*lin3e774_residue.scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P-f)))%Z with (5*(3*lin3xu2_seed.raise P (S (P-f))))%Z by ring. rewrite R1. replace (5*(8*(4*lin3e774_residue.scale P-lin3e774_residue.scale (P-(P-f))))*lin3e774_residue.scale (P-f))%Z with (160*(lin3e774_residue.scale P*lin3e774_residue.scale (P-f))-40*(lin3e774_residue.scale (P-(P-f))*lin3e774_residue.scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. clear - B BC E H2f Hs Kz R1 Sc Vv f;lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by lia. assert (J2:S i+f<=P) by (clear - B BC E H2f I Kz Vv f;lia).
     destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
     * intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_high.highR k i F1). split;[exact (lin3xx3_high.high_walk n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3ya6_miss.high_B n0 i F1 K Odd J1 Ps On)].
     * intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_high.highR k i FV). split;[exact (lin3xx3_high.high_walk_three n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3ya6_miss.high_B n0 i FV K Odd J1 Ps On)].
   + assert (J:k+5+(P-f)<P) by lia.
     assert (Dc:lin3xx3_deep.deepFall P f (contact k) \/ ~lin3xx3_deep.deepFall P f (contact k)).
     { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+lin3e774_residue.scale f) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * assert (Fa:lin3xx3_fall.fallAt k f) by (split;[split;[exact Pr|split;[exact H9|(clear - H;lia)]]|exact Dy]).
       intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xx3_fall.fallR k f (lin3xv9_fall.exitF k)). split;[exact (lin3xx3_fall.fall_walk n0 z mm f Fo Kz P64 BC Odd J Fa V)|exact (fall_B9 n0 f _ Fo K Odd J Fa)].
     * exfalso. exact (lin3xx1_exact.exact_empty k K Odd (proj2 (proj2 (lin3xx3_cover.above_exact_case n0 z Kz Odd Pr H9 H Dn)))).
 - destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
   + assert (La:lin3xx3_fall.leanAt k f) by (split;[pose proof (lin3e774_residue.scale_pos P);lia|exact H]).
     intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_fall.leanR k (lin3xv9_fall.exitF k)). split;[exact (lin3xx3_fall.lean_walk n0 z mm f Fo Kz P64 BC Odd La V)|exact (lean_B9 n0 f _ K Odd La)].
   + exfalso. exact (lin3xx3_cover.toll_empty n0 z Kz Odd (proj2 Pr) H).
Qed.
Theorem miss_even_direct : lin3xv2_cover.GAP_miss_even k -> lin3ya6_proot.rootDirect n0 z.
Proof.
 intros (Ev & H1066 & Ht). pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (lin3xx3_cover.floor_ok k K B) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf). set (f:=lin3xx3_cover.ff k) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *.
 assert (Pr:lin3xt2_root.missE k) by (unfold lin3xt2_root.missE;split;[lia|exact Ht]).
 destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
 - intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xt2_even.evenR k). split.
   + exact (lin3xx4_walk.even_walk_f n0 z mm f Fo Kz P64 BC (lin3xv1_margin.root_margin3 k K) Ev Pr ltac:(change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P);lia) H V).
   + exact (lin3ya6_parts.even_B n0 K Ev Pr).
 - exfalso. pose proof (lin3e17_law.LpN_Z f) as Lf. fold (lin3e774_residue.scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
   assert (Vm:(2^(8*(Z.of_nat C-1))<=2^(8*Z.of_nat C))%Z) by (apply Z.pow_le_mono_r;(clear;lia)).
   pose proof (lin3e774_residue.scale_pos f) as F0.
   pose proof (lin3xx4_even.contact_not_toll_even k (8*Z.of_N (lin3b1_jump.LpN f)) K Ev ltac:(clear - BC H Ht Kz Lf f;lia) ltac:(clear - BC H Ht Kz Lf Rm Uf Vm f;lia) ltac:(change (lin3e223_place.upperP k) with P;(clear - Ht;lia))) as Nt.
   change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia.
Qed.
Notation Again := (C mod 4=3 /\ (4*contact k<=23*4^Z.of_nat P)%Z /\ lin3ya6_proot.rootAgain n0 z).
Theorem root_classes10 : lin3ya6_proot.rootDirect n0 z \/ Again \/ lin3xw8_cover.GAP_occ_three6 k.
Proof.
 destruct (lin3ya6_class.root_classes n0 z Kz P64) as [D|[A|[G|[(M & [S1|S2])|[(O & X)|G]]]]].
 - left. exact D.
 - right. left. exact A.
 - left. exact (lin3ya6_midroot.mid_direct n0 z Kz P64 G).
 - do 2 right. exact (conj M S1).
 - left. destruct (lin3ya6_miss7.cell_direct7 n0 z Kz P64 M (proj1 S2) (proj2 S2)) as [D|T];[exact D|exfalso;exact (lin3xx1_cover.cell_thin7_empty k ltac:(lia) T)].
 - left. exact (miss_odd_direct9 O X).
 - left. exact (miss_even_direct G).
Qed.
End Miss.
End lin3ya6_miss9.

Module lin3yb1_rest3.
(* The fee's rest at a root of remainder 3 on rung 0, in prices alone.  X = 4^P, A = 12P+16+4x.
   rest_num  : lin3xx1_rest.rest_form with the fee train_cost P b c and any prices b, c, x (there the default root's): for 24 X < A, 15 A <= 472 X the rest is rf P b c x > 0;
   rest_line : on the line, b = lx k (4m+13), c = lx k (4m+14): 2^(16(2m+6)) divides 3 rf + 4304 4^k + 433 (lin3xx1_rest.rest_two_adic with lin3yb1_mnum.lx_two);
   no_thin   : so the rest is in none of the windows lin3xw8b_num.thin7 (lin3xx1_num.thin7_none). *)
Import Znumtheory lin3e20_zone lin3e35_kap lin3e223_place lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump.
Local Open Scope Z_scope.
Notation rf := lin3zg_restnum.rf.
Theorem rest_num P b c x : lin3e42_fast.RegA P -> lin3e38_sz.RegSz P -> lin3e39_sz.ChSz P -> 0<=b -> 4*b<=4^Z.of_nat P -> 0<=c -> 4*c<=4^Z.of_nat P -> 0<=x -> 24*4^Z.of_nat P<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*4^Z.of_nat P ->
 Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x)=rf P b c x /\ 0<rf P b c x.
Proof. intros RA _ _ B0 _ C0 _. exact (lin3zg_restnum.rest_num P b c x RA B0 C0). Qed.
Section Line.
Variables (k m:nat).
Hypothesis K : (7<=k)%nat.
Hypothesis Rm : 16*Z.of_nat (2*m+7)+18<=lin3e83_law.pK k.
Hypothesis Dm : 20*Z.of_nat k+289<=Z.of_nat (2*m+6).
Local Notation P := (upperP k).
Local Notation b := (lin3yb1_mnum.lx k (4*m+13)).
Local Notation c := (lin3yb1_mnum.lx k (4*m+14)).
Theorem rest_line x : (2^(16*Z.of_nat (2*m+6)) | 3*rf P b c x+4304*4^Z.of_nat k+433).
Proof.
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu.
 assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 assert (H1:((4*m+13)/2=2*m+6)%nat) by (symmetry;apply (Nat.div_unique _ 2 _ 1);lia). assert (H2:((4*m+14)/2=2*m+7)%nat) by (symmetry;apply (Nat.div_unique _ 2 _ 0);lia).
 pose proof (lin3yb1_mnum.lx_two k (4*m+13) K ltac:(lia) ltac:(rewrite H1;lia)) as Vb. rewrite H1 in Vb.
 pose proof (lin3yb1_mnum.lx_two k (4*m+14) K ltac:(lia) ltac:(rewrite H2;exact Rm)) as Vc. rewrite H2 in Vc.
 set (d:=Z.of_nat (2*m+6)) in *. replace (Z.of_nat (2*m+7)) with (d+1) in Vc by lia.
 assert (Vc':(2^(16*d) | 3*c+1192*4^Z.of_nat k+23)).
 { apply (Z.divide_trans _ (2^(16*(d+1))));[|exact Vc]. replace (16*(d+1)) with (16*d+16) by lia. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. }
 assert (Vx:(2^(16*d) | 4^Z.of_nat (upperP k))).
 { clear - Pz Rm Dm. generalize dependent (Z.of_nat (upperP k)). intros z Pz. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. }
 unfold rf. cbv zeta. set (X:=4^Z.of_nat (upperP k)) in *. generalize dependent b. generalize dependent c. intros c1 _ Vc' b1 Vb.
 replace (3*(1024*(X*X)-128*X*(x-b1)-32*X+b1+4*c1+9*Z.of_nat (upperP k)+14)+4304*4^Z.of_nat k+433)
  with (X*(3*(1024*X-128*(x-b1)-32))+(3*b1+1192*4^Z.of_nat k+23)+4*(3*c1+1192*4^Z.of_nat k+23)) by (clear - Pu;lia).
 apply Z.divide_add_r;[apply Z.divide_add_r|].
 - apply Z.divide_mul_l. exact Vx.
 - exact Vb.
 - apply Z.divide_mul_r. exact Vc'.
Qed.
Lemma need_two : lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4.
Proof.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & Ch & _). change (lin3e38_lvl.PL k 1) with (upperP k) in Rg,Ch.
 pose proof (lin3xu3_num.need_form (upperP k) Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*upperP k+2)) as E.
 replace (Z.of_nat (S (2*upperP k+2))) with (3+(Z.of_nat (upperP k)+Z.of_nat (upperP k))) in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3) with 64 in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
Theorem no_thin x : 0<rf P b c x -> ~lin3xw8b_num.thin7 P (Z.to_N (rf P b c x)).
Proof.
 intro Pos. assert (Pz:Z.of_nat (upperP k)=8*lin3e83_law.pK k+16) by (unfold upperP,Pnx,PK,lin3e83_law.pK;lia).
 exact (lin3xx1_num.thin7_none P (4^Z.of_nat k) (8*Z.of_nat (2*m+6)) (rf P b c x) (lin3xx0_contact.upper_u k ltac:(lia)) (lin3xx1_cover.u_mod3 k)
   ltac:(lia) ltac:(lia) ltac:(replace (2*(8*Z.of_nat (2*m+6))) with (16*Z.of_nat (2*m+6)) by ring;exact (rest_line x)) Pos need_two (lin3xx1_cover.size_ok k _ (PeanoNat.Nat.lt_le_incl _ _ K) Dm)).
Qed.
End Line.
End lin3yb1_rest3.
