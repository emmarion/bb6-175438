(* 18 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e221_to_e613_wide e224_to_e483_uniform e227_to_e335_child
 e229_to_e302_slope e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range
 e272_to_h69_last e27_to_e28_merge e27_to_e38_up e290_to_e549_weight e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e343_to_e695_law
 e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core e445_to_i49_final e448_to_f23_slots
 e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e534_to_e575_words e547_to_h17_limit e549_to_i12_two
 e565_to_exv_law e570_to_e617_path e575_gate_to_gate e577_block_to_depth e645_to_x17_dig e648_to_x93_return e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four e713_to_e722_cap e714_to_x04_gap e725_space_to_space e732_to_v12_mid
 e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e786_to_v10_fold
 e83_to_e89_tokj ex6_to_h24_blank ex6u_to_i31_tower ex6u_to_xb1_scan ex6u_to_xt1_lroot ex6u_to_xt1_lscan ex6u_to_xw8_marg ex6u_to_xy2_mid
 exd_to_xx0_root exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut h09_to_h50_depth h18_to_h32_touch h20_to_h30_restart
 h32_to_x21_row h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three i32_to_i35_ten i42_to_xy3_slot
 m1_to_m2_reent v15_to_x01_empty v18_to_xf4_cut v20_to_xt6_lnum w14_to_xf5_mark w27_to_xt0_tall w41_to_xt7_root x06_to_xy2_step x12_to_yb7_date
 xf3_to_yb1_edge1 xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xw5_to_yb1_own xy4_adic_to_rest xy4_to_xz4_num xy9_clock_to_clock
 xz0_to_ze2_plain.
From L3 Require lin3yb1_root.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation APz := lin3e9_unit.AP.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation lG := lin3yb1_date.lG.

Module lin3xf4_slot.
(* The slot of a row left unpaid at an even date, for any row d r and any first date S (thirdDate j). *)
Import lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX
 p4 lin3e111_marg.BQ.
Theorem spent_slot d r j : let P:=dP d in let x:=S (thirdDate j) in
 lin3e725_tag.plainRow d r -> RegA P -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice P (rowPrice d r i)) ->
 (0<=rowPrice d r x<=11*4^Z.of_nat P)%Z ->
 lin3i42_link.botOKG P (FE,3) (lin3xf4_cut.spentOf d r x).
Proof.
 intros P x Pl R L2 Pay Yb.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D. pose proof (proj1 Yb) as Y0.
 assert (Tj:thirdLength x=j).
 { unfold x,thirdLength,thirdDate. pose proof (Nat.div_mod (S (9+4*j)-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (9+4*j)-9) 4 ltac:(lia)). lia. }
 assert (Y:x=S (thirdDate j)) by reflexivity.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j L2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(unfold x,thirdDate;lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. rewrite Tj. fold P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 assert (Ef:lin3e729_caller.returnFields d r x=(S (thirdDate j/2),lin3e525_tick.sixGap P,Some (slotFee d r x),None)).
 { pose proof (lin3e767_fund.phase_one d r x ltac:(rewrite Tj;reflexivity)) as F. rewrite Tj in F. exact F. }
 unfold lin3xf4_cut.spentOf. rewrite Ef. unfold lin3xf4_cut.spendSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(clear;lia) ltac:(clear - L128 P;lia));(clear - H P;lia)).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by nia.
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by (clear - P;lia). assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by (clear - N3;lia).
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;(clear - N3;lia)).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
End lin3xf4_slot.

Module lin3yb7_cut.
(* The guard of a cut row, with the four lean facts at the date as premise (as in lin3xt0_tall.tall_guard_lean). *)
Import Znumtheory Zpow_facts lin3e27_geo lin3e9_unit lin3f10_guard lin3e221_loop lin3e93_sweep lin3e41_tow lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e288_reserve lin3e525_tick lin3h36_four lin3h51_adm lin3h40_route lin3e35_kap lin3i43_cut lin3xe5_cut.
Local Open Scope nat_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P4 := (Pnx up9).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation viable := lin3e664_prefix.viable.
Local Notation rapid := lin3e318_three.rapid.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation FE := lin3f27_link.FE.
Local Opaque lin3e227_relay.balanceAt lin3e573_order.valueAt.
Section Cut.
Variables (d:ldat) (r:Z) (i u m jT:nat).
Hypothesis V : viable d r.
Hypothesis P4 : dP d mod 4=0.
Hypothesis Rs : (forall y,(dlam d*y+dkap d) mod 4=3)%Z.
Hypothesis Li : dlam d=lamT i.
Hypothesis Ra : rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Mk : lin3e695_turn.markedFrom d r u.
Hypothesis Tl : (tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Hypothesis Pf : pricesFit d r u (u/2).
Hypothesis U2 : 2<=u.
Hypothesis UM : u<m.
Hypothesis Pos : (valueAt d r (m-1) 0<=APz (dP d))%Z.
Hypothesis Two : jT+1<=u/2 /\ (tollL (dP d)<=valueAt d r u jT)%Z.
Theorem cut_guard_lean (k:nat) mg (v:lin3e257_budget.fields) (fr:lin3f27_link.front) lo hi :
 7<=k -> i<=k -> dP d=PL k (S i) -> (lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u) ->
 lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3i42_link.botOKG (dP d) (FE,3) v ->
 Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+lin3f27_link.rowGrow d r u m+3<=lin3e714_train.limit (dP d) ->
 lin3i42_link.rowGuardG mg d r u m v (fr,3) lo hi.
Proof.
 intros K I EP Lean R0 R1 Bg Lo Hi. unfold lin3i42_link.rowGuardG. cbv zeta.
 destruct Lean as (_ & HA & HB & HC).
 assert (P128:128<=dP d).
 { rewrite EP. pose proof (lin3i43_lean.pl_grow k i) as G.
   pose proof (proj1 (lin3e707_token.large_scale k ltac:(lia))) as B. revert G. cbn [lin3e38_lvl.PL]. unfold Pnx,PK. lia. }
 pose proof (lin3xe5_cut.cut_positive d r u m jT V P4 Ra U2 UM Pos Two) as CP.
 split;[exact R0|]. split;[exact R1|]. split;[exact P128|].
 split;[intros _;exact (conj P128 (conj Lu (conj HA (conj HB HC))))|]. split;[exact (lin3xe5_cut.cut_layers1 d r i u m jT V P4 Rs Li Ra Lu Mk Tl Pf U2 UM Pos Two)|].
 split;[exact (lin3xe5_cut.cut_last d r u m jT V P4 Rs U2 UM Two)|].
 destruct (savedCount d r u (u/2) (m-u)) as [|c] eqn:Ec;[exfalso;lia|].
 split;[unfold lin3i42_link.gapsOKG;cbn [fst snd];destruct fr;auto|].
 split;[intros _;destruct fr;cbn;split;try reflexivity;discriminate|].
 split;[|exact (conj Lo Hi)].
 replace (m-u) with (S (m-1-u)) by lia. exact Bg.
Qed.
End Cut.
End lin3yb7_cut.

Module lin3yb7_ready.
(* The date premise of the line's row laws.
   dateOK k i u : 13 <= u and lin3xy9_clock.readyAt k i (u-2) (two dates earlier: lin3xz0_cell reads the slot at u-3); date_ready : readyAt k i u.
   date_up : a later date keeps it. date_lean : the four lean facts. date_age : the bound on the age. date_top : every row of the line has it, from the
   top date. rowSlots : the slots of the rows. *)
Import lin3e41_tow.
Local Notation readyAt := lin3xy9_clock.readyAt.
Definition dateOK (k i u:nat) : Prop := 13<=u /\ readyAt k i (u-2).
Theorem date_ready k i u : dateOK k i u -> readyAt k i u.
Proof. intros (_ & H). exact (lin3xy9_clock.ready_up k i (u-2) u (Nat.le_sub_l _ _) H). Qed.
Theorem date_up k i u v : u<=v -> dateOK k i u -> dateOK k i v.
Proof. intros H (A & B). split;[lia|exact (lin3xy9_clock.ready_up k i (u-2) (v-2) ltac:(lia) B)]. Qed.
Theorem date_lean d r k i u : 7<=k -> i<=k -> dP d=lin3e38_lvl.PL k (S i) -> dlam d=lin3e39_inst.lamT i -> dkap d=lin3e39_inst.kapT k i ->
 lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> dateOK k i u ->
 lin3f56_lean.clearOK d r u /\ lin3f27_link.paidOK d r u /\ lin3f27_link.midOK d r u /\ lin3f27_link.leanOK d r u.
Proof. intros K I P L Kp A R H%date_ready. exact (lin3xy9_clock.ready_lean d r k i u K I P L Kp A R H). Qed.
Theorem date_age k d i u : dh d<=4*k+20 -> dateOK k i u -> S (dh d)<=lin3e579_speed.speed i*(u-u/2).
Proof. intros A H%date_ready. exact (lin3xy9_clock.ready_age k i u (dh d) A H). Qed.
(* the same from the top date alone, for any m *)
Theorem date_top k m i : 7<=k -> i+5<=k -> 49<=lin3yb1_date.lU k m (k-5) -> dateOK k (S i) (lin3yb1_date.lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as L. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as F. pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate)) as P.
 split;[lia|]. exists (13*4^(k-5-i)). split;[exact (lin3xw7_ready.room k i (PeanoNat.Nat.lt_le_incl _ _ K) I)|lia].
Qed.
(* The slots alone. *)
Definition rowSlots (q2:nat) (qf:nat->nat) : Prop := q2<=3 /\ forall j,qf j<=3.
Theorem line_slots k m : rowSlots (lin3yb1_date.s2 k m) (lin3yb1_date.sf k m).
Proof. split;[|intro j];(unfold lin3yb1_date.s2,lin3yb1_date.sf,lin3yb1_date.sl;match goal with |- ?a mod 4<=3 => pose proof (Nat.mod_upper_bound a 4 ltac:(discriminate)) end;lia). Qed.
End lin3yb7_ready.

Module lin3xy1_due1.
(* One row of the line unpaid at an even first date: its place in the list of rows (shape_u) and its slot (slot_u). The marker bound K0 of the row's
   rectangle satisfies 7+4h+q <= 2 K0. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone
 lin3e9_inv lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e302_pure lin3e38_lvl lin3h32_line lin3h36_four lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation viable := lin3e664_prefix.viable.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma toll11 P : lin3e42_fast.RegA P -> tollL P<=11*4^Z.of_nat P. Proof. exact (lin3x04_spent.toll_eleven P). Qed.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m jT K0:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+1)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W xs (8+4*h+1) K0.
Hypothesis HK0 : (8+4*h<=2*K0)%nat.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis J : (S x<m)%nat.
Hypothesis Edge : 15*lin3e772_index.chargeAt P (rowPrice d r x)<=352*4^Z.of_nat P.
Hypothesis Mid : lin3e774_residue.middle P (rowPrice d r x) -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P (rowPrice d r x)).
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis Low : rowPrice d r x<tollL P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Lemma even_x : (x mod 2=0)%nat.
Proof. unfold thirdDate. replace (9+4*h+1)%nat with (0+(5+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Hr : (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Proof. pose proof (proj2 (proj2 Co)) as H. unfold lin3e573_order.capital,lin3e27_geo.vL in H. rewrite Z.add_comm. exact H. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3xf4_cut.marked_even d r x even_x Mk). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3xf4_cut.half_even x even_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 pose proof (Nat.Div0.mul_div_le a 2) as Hd. revert HK0 Ha Hd. generalize (a/2)%nat. clear. intros. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma price0 : 0<=rowPrice d r x.
Proof. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))). Qed.
Lemma paid_x : lin3xf4_cut.paidOnce d r x h 1.
Proof.
 pose proof sizeA as Rg. destruct (lin3i12_rows.none_bottom d r h Rg P4 lam2 (fun a Ha=>early a ltac:(clear - Ha;lia))) as [_ [[G0 _] _]].
 exists (lin3e288_reserve.hold P (lin3e566_stream.rowGap d r h) (rowPrice d r (thirdDate h))).
 split;[exact (lin3i41_prices.fields_fee d r h lam2)|]. split;[exact (conj price0 (conj Edge Mid))|]. split;[exact Low|].
 apply (lin3e772_rich.full_paid P (rowPrice d r x) _ _ Rg).
 - unfold lin3e288_reserve.rich. refine (Z.le_trans _ _ _ _ G0). unfold Pnx. rewrite !lin3e93_sweep.p4_eq.
   replace (Z.of_nat (4*P+8)) with (8+(2*Z.of_nat P+(Z.of_nat P+Z.of_nat P))) by lia. rewrite !Z.pow_add_r by (clear - Ep;lia). change (4^8) with 65536.
   assert (A:1<=4^(2*Z.of_nat P)) by (pose proof (Z.pow_pos_nonneg 4 (2*Z.of_nat P) ltac:(clear;lia) ltac:(clear - Ep;lia));(clear - H;lia)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B. revert A B. generalize (4^(2*Z.of_nat P)) (4^Z.of_nat P). clear. intros a b A B.
   assert (C:0<=b*b) by (apply Z.mul_nonneg_nonneg;lia). revert C. generalize (b*b). intros c C. nia.
 - exact (proj1 (lin3e570_block.price_bounds _ _ _ (fund (thirdDate h) ltac:(clear;lia)))).
 - pose proof Edge as E. unfold lin3e772_index.chargeAt in E. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as B. clear - E B. lia.
Qed.
Lemma shape_u l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xf4_cut.cutsU P0 g ((d,r)::l) h0 m mA ((d,r,S x,m,lin3xf4_cut.spentOf d r x)::ws).
Proof.
 intros E0 Eg MA C. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (Fi & Fo & Du1 & _).
 pose proof (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk) as Du.
 apply (lin3xf4_cut.cu_spent P0 g d r l h0 h m mA i 1 ws E0 Eg (proj1 (proj2 R)));
  [|exact C|clear;lia|intros v Hv;apply fund;clear - Hv;lia|exact V|exact El|exact Ra|exact Lu|exact Hr|exact Du|exact Du1|exact even_x|exact J|exact MA|exact paid_x|exact Tl|exact Fi|exact Fo|exact Mk].
 apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj HK0;lia.
Qed.
Lemma slot_u : botOKG P (FE,3%nat) (lin3xf4_cut.spentOf d r x).
Proof.
 replace x with (S (thirdDate h)) by lia. apply (lin3xf4_slot.spent_slot d r h Pl sizeA lam2).
 - intros a Ha. apply early. lia.
 - replace (S (thirdDate h)) with x by lia. split;[exact price0|]. pose proof (toll11 P sizeA) as T. pose proof Low as L. clear - T L. lia.
Qed.
End Two.
End lin3xy1_due1.

Module lin3xy1_due2.
(* One row of the line unpaid at an odd first date: its place in the list of rows (shape_x) and its slot (slot_x). The marker bound K0 of the row's
   rectangle satisfies 7+4h+q <= 2 K0. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone
 lin3e9_inv lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e302_pure lin3e38_lvl lin3h32_line lin3h36_four lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation viable := lin3e664_prefix.viable.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q m jT K0:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+q)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis Q : q=0%nat \/ q=2%nat.
Hypothesis R : rowRect d W xs (8+4*h+q) K0.
Hypothesis HK0 : (7+4*h+q<=2*K0)%nat.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis Ub : lin3yb7_ready.dateOK k i x.
Hypothesis J : (S x<m)%nat.
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Lemma odd_x : (x mod 2=1)%nat.
Proof. unfold thirdDate. destruct Q as [->| ->];[replace (9+4*h+0)%nat with (1+(4+2*h)*2)%nat by lia|replace (9+4*h+2)%nat with (1+(5+2*h)*2)%nat by lia];rewrite Nat.Div0.mod_add;reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Hr : (dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0.
Proof. pose proof (proj2 (proj2 Co)) as H. unfold lin3e573_order.capital,lin3e27_geo.vL in H. rewrite Z.add_comm. exact H. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3e695_turn.marked_later d r (S x) (proj1 V) Hr (lin3w18_low.aligned_next d r x (proj1 V) ltac:(pose proof x9;lia) odd_x Mk)). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma u2 : (2<=S x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3w18_low.half_odd x odd_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)).
Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 pose proof (Nat.Div0.mul_div_le a 2) as Hd. revert HK0 Ha Hd. generalize (a/2)%nat. clear. intros. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma price0 : 0<=rowPrice d r x.
Proof. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))). Qed.
Lemma first1 : lin3v18_second.layerOK d r (S x) (x/2).
Proof.
 pose proof (lin3xe5_cut.first_cut1 d r (S x) m jT P4 Ra u2 J Tw) as F. rewrite (lin3w18_low.half_odd x odd_x) in F. exact F.
Qed.
Lemma shape_x l P0 g h0 mA ws : P0=dP d -> (forall v,(v<mA)%nat -> g v=lin3e570_row.rowIn d r v) -> (m<=mA)%nat ->
 lin3w09_cut.cutsL (Pnx (dP d)) (lin3e570_ready.childClock d r) l h0 h h ws ->
 lin3xb7_cut.cutsX P0 g ((d,r)::l) h0 m mA ((d,r,S x,m,lin3w36_row.crossOf d r x)::ws).
Proof.
 intros E0 Eg MA C. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (_ & Fo & Du1 & _).
 pose proof (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk) as Du.
 apply (lin3xb7_cut.cx_cross P0 g d r l h0 h m mA i q ws E0 Eg (proj1 (proj2 R)));
  [|exact C|clear - Q;lia|intros v Hv;apply fund;clear - Hv;lia|exact V|exact El|exact Ra|exact Lu|exact Hr|exact Du|exact Du1|exact odd_x|exact J|exact MA|exact Cap|exact first1|exact Fo|exact Mk].
 apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj HK0;lia.
Qed.
Lemma slot_x : botOKG P (FE,3%nat) (lin3w36_row.crossOf d r x) /\ lin3i42_link.botG (FE,3%nat) (lin3w36_row.crossOf d r x)=(lin3xt3_lcut.dueFront q,3%nat).
Proof.
 pose proof sizeA as Rg. pose proof (conj price0 Cap) as Yb. destruct Q as [Eq|Eq].
 - destruct (lin3i12_rows.none_bottom d r h Rg P4 lam2 (fun a Ha=>early a ltac:(clear - Ha;lia))) as [F T]. rewrite Eq in *.
   assert (E0:(thirdDate h+0)%nat=thirdDate h) by (clear;lia). rewrite E0 in *.
   pose proof (proj1 (proj1 Rg)) as Sz. pose proof (lin3e714_train.big_price (dP d) ltac:(clear - Sz;lia)) as Bp. pose proof (lin3f54_fee.next_scale (dP d)) as S4.
   unfold lin3w36_row.crossOf. rewrite F. destruct T as [[G0 G1] Gr]. set (G:=lin3e566_stream.rowGap d r h) in *.
   assert (Lo:64*lin3e93_sweep.p4 (dP d)+4<=Z.of_N G) by (clear - G0 S4 Bp;lia).
   destruct (lin3v15_empty.hold_cap (dP d) G _ (proj1 Rg) Lo Yb) as [_ [Kz K1]].
   pose proof (lin3v15_empty.hold_res (dP d) G _ (proj1 Rg) Lo Yb) as Kr.
   assert (Rr:lin3e105_skel.rN (lin3e288_reserve.hold (dP d) G (rowPrice d r (thirdDate h)))=3%nat) by (rewrite Kr;exact Gr).
   split;[|cbn [lin3i42_link.botG fst snd];rewrite Rr;reflexivity].
   cbn [lin3i42_link.botOKG fst snd]. split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|].
   unfold lin3i42_link.feeRange. clear - Kz K1 G0 G1 S4 Bp. lia.
 - pose proof (lin3v18_slot.cross_word d r h Rg P4 lam2 (rowPrice d r x) ltac:(intros a Ha;apply early;rewrite Eq;exact Ha) Yb) as H.
   unfold lin3w36_row.crossOf. rewrite Eq in H |- *. destruct (lin3e729_caller.returnFields d r (thirdDate h+2)) as [[[nn G] a] b]. exact H.
Qed.
End Two.
End lin3xy1_due2.

Module lin3xy1_row.
(* One row of the line: its slot and front (slot_any, front_cut), a paid row (line_tall) and a tied row (tie_free3). *)
Import Znumtheory Zpow_facts lin3e9_unit lin3f10_guard lin3e41_tow lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e27_geo
 lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e302_pure lin3e38_lvl lin3h32_line lin3h36_four lin3i27_rect lin3i40_toll lin3x12_guard.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation midF := lin3x20_guard.midF.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Notation gaps_mid := lin3x20_guard.gaps_mid.
Local Notation free2G := lin3x14_guard.free2G.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q K0:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) K0.
Hypothesis HK0 : (7+4*h+q<=2*K0)%nat.
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Lemma slot_any : (q<=3)%nat -> botOKG (dP d) (FE,3%nat) (cutFields d r h q).
Proof.
 intro Q. destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in R |- *. rewrite lin3i41_prices.fields_none. split;[|exact I].
   exact (lin3i41_prices.guard_none d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R |- *. exact (proj1 (lin3i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))). }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E in R |- *. exact (lin3i43_slots.slot_word k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)). }
 assert (E:q=3%nat) by lia. rewrite E in R |- *. exact (lin3i43_slots.slot_pair k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)).
Qed.
Lemma front_cut m f : (q<=3)%nat -> (u<m)%nat -> rowFrontG d r u m (cutFields d r h q) f=(cutFront q,3%nat).
Proof.
 intros Q H. pose proof (lin3i43_slots.coord_lam d i El) as L.
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in H |- *. exact (lin3w08_guard.front_none _ _ _ _ _ _ H). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R,H |- *. pose proof (proj2 (lin3i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))) as Rn.
   unfold lin3i42_link.rowFrontG. destruct (m-(thirdDate h+1))%nat eqn:M;[exfalso;lia|]. rewrite (lin3i41_prices.fields_fee d r h L).
   unfold lin3i42_link.botG. rewrite Rn. reflexivity. }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E. unfold lin3i42_link.rowFrontG. rewrite (lin3i41_prices.fields_word d r h L). reflexivity. }
 assert (E:q=3%nat) by lia. rewrite E in H |- *. exact (lin3w08_guard.front_pair _ _ _ _ _ _ H L).
Qed.
Theorem line_tall (m:nat) (mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> lin3yb7_ready.dateOK k i u -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3xt0_tall.linkAt mg (d,r,u,m,cutFields d r h q) (fr,3%nat) (lin3x12_guard.cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos Ub R0 R1.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ Hk) y)).
 assert (HK:(u/2<=S K0)%nat).
 { unfold thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 pose proof (lin3i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(pose proof (proj1 Ub);lia) ltac:(unfold thirdDate;clear;lia) HK) as Pf.
 pose proof (front_cut m (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. replace (m-u)%nat with (S (m-u-1)) in Fr by lia. cbn [lin3i42_link.midG] in Fr.
 apply lin3xt0_tall.guard_link;[exact UM|exact Fr|]. intros lo hi Lo Hi.
 exact (lin3xt0_tall.tall_guard_lean d r i u m (conj V (conj P4 Rs)) El Ra Lu Mk Tl Pf ltac:(pose proof (proj1 Ub);lia) UM Pos k mg _ fr lo hi (PeanoNat.Nat.lt_le_incl _ _ Hk) HI Ep (lin3yb7_ready.date_lean d r k i u Hk HI Ep El Ek (conj V (conj P4 Rs)) Ra Ub) R0 R1
   (slot_any Q) Lo ltac:(clear - Hi;lia)).
Qed.
Lemma slot_mid fr : (q<=3)%nat -> lin3v11_tie.botOKG2 (dP d) (midF fr,3%nat) (cutFields d r h q) /\
 lin3v11_tie.botG2 (midF fr,3%nat) (cutFields d r h q)=(tieFront3 q fr,3%nat).
Proof.
 intro Q3.
 pose proof (slot_any Q3) as B.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 pose proof (lin3i43_slots.coord_lam d i El) as L.
 assert (M:midF fr=FE \/ midF fr=F1) by (destruct fr;auto).
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in B |- *. rewrite lin3i41_prices.fields_none in B |- *. unfold tieFront3. destruct B as (T & _).
   destruct M as [-> | ->];(split;[split;[exact T|exact I]|reflexivity]). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in B,R |- *. pose proof (proj2 (lin3i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(clear;lia) ltac:(clear - HK0;lia))) as Rn.
   rewrite (lin3i41_prices.fields_fee d r h L) in B |- *. unfold tieFront3,lin3v11_tie.botOKG2,lin3v11_tie.botG2,lin3i42_link.botOKG,lin3i42_link.botG in *.
   destruct B as (_ & _ & B3 & B4). rewrite Rn.
   destruct M as [-> | ->];(split;[split;[reflexivity|split;[discriminate|split;[exact B3|exact B4]]]|reflexivity]). }
 assert (S:exists n G a g,cutFields d r h q=(n,G,a,Some g) /\ match a with None=>q=2%nat | Some _=>q=3%nat end).
 { destruct (Nat.eq_dec q 2) as [E|N2].
   - rewrite E. rewrite (lin3i41_prices.fields_word d r h L). do 4 eexists. split;[reflexivity|reflexivity].
   - assert (E:q=3%nat) by (clear - Q3 N0 N1 N2;lia). rewrite E. rewrite (lin3i43_slots.fields_pair d r h L). do 4 eexists. split;[reflexivity|reflexivity]. }
 destruct S as (n & G & a & g & Ef & Eq). rewrite Ef in B |- *. destruct (lin3v11_tierows.slot_F1 _ _ _ _ _ B P4) as (B1 & F).
 destruct M as [E | E];unfold tieFront3;rewrite E.
 - split;[exact (lin3v11_tie.botOK_2 _ _ _ B)|]. rewrite (lin3v11_tie.botG_2 _ _ _ B). destruct a;rewrite Eq;reflexivity.
 - split;[exact B1|]. rewrite F. destruct a;rewrite Eq;reflexivity.
Qed.
Theorem tie_free3 mg fr : (q<=3)%nat -> 1<=mg<=mg -> free2G mg d r u u (cutFields d r h q) (fr,3%nat) (tieFront3 q fr,3%nat).
Proof.
 intros Q3 Mg. destruct (gaps_mid h q fr) as (Eg & Og). destruct (slot_mid fr Q3) as (Bg & Fb).
 assert (R0:lin3f10_guard.rOK mg) by (unfold lin3f10_guard.rOK;clear - Mg;lia). assert (R1:lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 assert (Pf:lin3e725_tag.pricesFit d r u (u/2)).
 { apply (lin3i41_prices.rect_fit d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u);[unfold thirdDate;clear;lia|].
   unfold thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 split.
 - intros lo hi Lo Hi. pose proof (lin3w03_size.tie_grow d r u) as G.
   apply lin3v11_tierows.guard_tie2;[exact R0|exact R1|exact (lin3w08_guard.p128 d W x _ _ R)|exact Pf|exact Og|rewrite Eg;exact Bg|exact Lo|].
   revert Hi G. generalize (rowGrow d r u u) (limit (dP d)). clear. intros. lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2)%nat. cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
End Coord.
End lin3xy1_row.

Module lin3yb1_again.
(* One more visit of row two of the line (the low root of remainder 3 spends the call row).
   keepRow : a row that can go on at every later date. gone_free : the link of an unpaid row over its last date with marker 0 gone, from the guard of the
   same row one date earlier. Any deck. *)
Import Individual62 lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound
 lin3e664_head lin3e664_prefix lin3e664_solid lin3e695_drop lin3e695_turn lin3e695_edge lin3e716_rear lin3e716_turn lin3e716_iter lin3e766_roll
 lin3e318_three lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation spentMark := lin3exv_edge.spentMark.
Definition keepRow (d:ldat) (r:Z) (u m:nat) : Prop := u<m /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Theorem keep_cut d r i h1 q m : lin3xg2_row.cutFit d r i h1 q m -> keepRow d r (thirdDate h1+q) m.
Proof.
 intros ((Hq & Fu) & (Vi & L & Ra & Li & Du) & Hu & Fit & Fo & Mk). split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
Qed.
(* The extra visit with marker 0 gone, from the row's guard one date earlier (deadline h1) *)
Local Opaque wideMarker valueAt tollL lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Theorem gone_link d r u h1 v f mg fr : plainRow d r -> lin3f56_lean.clearOK d r u -> 5<=h1 -> keepRow d r u h1 -> lin3h97_row.rowOK d r u -> lin3h97_scan.guardsW d r u (u/2) (h1-u) -> pricesFit d r h1 (savedCount d r u (u/2) (h1-u)) ->
 (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r h1 -> lin3i42_link.botOKG (dP d) (FE,3) v -> lin3i42_link.botG (FE,3) v=f -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,r,u,S h1,v) (fr,3) f.
Proof.
 intros Pl Cl H5 (U & Vi & Rp & _ & Kp) Ok Gd Tg Au (Ov & C64 & A0 & A1) Bk Bf Nf R0 R1.
 assert (Z0:wideMarker d r h1=0) by exact (lin3x92_cap.marker_gone d r h1 Ov).
 assert (Two:1<wideMarker d r (h1-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);lia|lia|lia]).
 assert (Sv:savedCount d r u (u/2) (h1-u)=wideMarker d r (h1-1)) by (replace (h1-u) with (S (h1-1-u)) by lia;rewrite lin3i43_root.saved_last;f_equal;lia).
 assert (Dg:lin3e716_turn.digitOK d r h1) by (destruct (Kp (h1-u)) as (_ & _ & _ & D & _);replace (u+(h1-u)) with h1 in D by lia;exact D).
 pose proof (proj1 Ok) as Wd.
 intros fl lo hi ws Lo Hi Rest. refine (lin3xi2_link.link_gone mg d r u h1 _ (fr,3) fl lo hi ws _ _).
 - unfold lin3xi2_link.rowGuardN. cbv zeta.
   split;[exact R0|]. split;[exact R1|]. split;[exact Wd|]. split;[exact U|]. split;[exact Ok|]. split;[exact Gd|]. split;[exact Tg|].
   split;[rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|]. split.
   { intros T y Hy. refine (lin3x92_scan.zero_fee d r u h1 y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 T _).
     assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
     rewrite lin3e93_sweep.p4_eq. lia. }
   split;[reflexivity|]. split;[exact Nf|]. split;[exact (lin3v11_tie.botOK_2 _ _ _ Bk)|]. split;[exact Lo|lia].
 - rewrite (lin3v11_tie.botG_2 _ _ _ Bk),Bf. exact Rest.
Qed.
(* from the free guard (unpaid row) *)
Theorem gone_free d r u h1 v f mg fr : lin3x12_guard.freeG mg d r u h1 v (fr,3) f -> rowGrow d r u h1+4<=lin3e714_train.limit (dP d) ->
 plainRow d r -> lin3f56_lean.clearOK d r u -> 5<=h1 -> keepRow d r u h1 -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d r h1 -> fr<>FV -> linkAt mg (d,r,u,S h1,v) (fr,3) f.
Proof.
 intros G W Pl Cl H5 Kp Au Sp Nf. pose proof (proj1 Kp) as U.
 destruct (G (Z.to_nat (mg-536870912)+(Pnx (dP d)+39)) 0 (le_n _) W) as (Gu & Fr). unfold lin3i42_link.rowGuardG in Gu. cbv zeta in Gu.
 destruct Gu as (R0 & R1 & _ & Ok & Gd & Tg & _ & _ & Bk & _). unfold lin3i42_link.rowFrontG in Fr.
 replace (h1-u) with (S (h1-1-u)) in Bk,Fr,Ok by lia. cbn [lin3i42_link.midG] in Bk,Fr.
 exact (gone_link d r u h1 v f mg fr Pl Cl H5 Kp (Ok ltac:(lia)) Gd Tg Au Sp Bk Fr Nf R0 R1).
Qed.

(* Any row of lin3xt3_lcut goes on. *)
Theorem keep_one P g d r h m mA u fv : lin3xt3_lcut.oneRow P g d r h m mA (d,r,u,m,fv) -> keepRow d r u m.
Proof.
 intros [C|[C|C]].
 - inversion C as [|P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Du Hu Hm Fit Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
   exact (keep_later d r (thirdDate h1+q) _ i Vi L Ra Du (Nat.Div0.div_le_upper_bound (thirdDate h1+q) 2 (thirdDate h1+q) ltac:(clear;lia)) Fit Fo Mk).
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Lay Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,lin3e565_seed.thirdDate;clear;lia).
   exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (lin3xb7_cut.fits_low d r x Od Lay) Fo
    (marked_later d r (S x) (proj1 Vi) Hr (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk))).
 - inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Tl Fi Fo Mk];subst.
   split;[exact Hu|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|]. set (x:=thirdDate h1+q) in *.
   exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo (lin3xf4_cut.marked_even d r x Od Mk)).
Qed.
End lin3yb1_again.

Module lin3xy1_one.
(* The gate of a row of the line (gate_rect), its cut (fit_rect) and its place in the list of rows when it is unpaid at its first date (one_due). The
   marker bound K0 of the row's rectangle satisfies 7+4h+q <= 2 K0. *)
Import Individual62 lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound
 lin3e664_head lin3e664_prefix lin3e664_solid lin3e695_drop lin3e695_turn lin3e695_edge lin3e716_rear lin3e716_turn lin3e716_iter lin3e766_roll
 lin3e318_three lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place lin3e570_chain lin3e583_block lin3yb1_again.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Section Rect.
Local Notation rowGate := lin3xg2_row.rowGate.
Local Notation cutFit := lin3xg2_row.cutFit.
Variables (d:ldat) (r W:Z) (x:nat->Z) (h1 q K0:nat).
Hypothesis R : lin3x17_row.rowRect d W x (8+4*h1+q) K0.
Hypothesis HK0 : 7+4*h1+q<=2*K0.
Hypothesis E : x 0%nat=r.
Lemma gate_rect : rowGate d r h1.
Proof.
 subst r. split;[exact (proj1 (proj2 R))|]. apply lin3w09_cut.routes_paid. intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x _ _ R j);clear - Hj HK0;lia.
Qed.
Lemma fund_rect : q<=3 -> forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v.
Proof.
 subst r. intros Hq v Hv. unfold thirdDate in Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x _ _ R v);[clear - Hv;lia|].
 pose proof (Nat.Div0.mul_div_le v 2) as Hd. revert HK0 Hv Hd. generalize (v/2). clear. intros. lia.
Qed.
Theorem fit_rect i m : q<=3 -> dlam d=lamT i -> rapid d -> linedUp d -> lin3e579_class.compatible d ->
 S (dh d)<=lin3e579_speed.speed i*((thirdDate h1+q)-(thirdDate h1+q)/2) -> (lin3e227_upper.tollL (dP d)<=rowPrice d r (thirdDate h1+q))%Z ->
 thirdDate h1+q<m -> cutFit d r i h1 q m.
Proof.
 intros Hq L Ra Li Co Age T Hu. pose proof (fund_rect Hq) as Fu. subst r. pose proof (lin3i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i (proj1 V) Co L Age) as M. destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 exact (conj (conj Hq Fu) (conj (conj V (conj L (conj Ra (conj Li Du)))) (conj Hu (conj F (conj Fo M))))).
Qed.
End Rect.
Section Due.
Local Notation goodAt d y := (lin3e774_residue.middle (dP d) y -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) y)).
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation compatible := lin3e579_class.compatible.
Lemma one_due ka (i:nat) d W xs h q mm P0 g i0 K0 : 7<=ka -> 7+4*h+q<=2*K0 -> (i<=ka)%nat -> dlam d=lamT i -> dkap d=kapT ka i -> dP d=lin3e38_lvl.PL ka (S i) -> lin3x17_row.rowRect d W xs (8+4*h+q) K0 -> rapid d -> linedUp d -> compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> lin3yb7_ready.dateOK ka i (thirdDate h+q) ->
 S (thirdDate h+q)<mm -> lin3xt3_lrows.dueKind i0 d (xs O) (thirdDate h+q) q -> (q=1 -> goodAt d (rowPrice d (xs O) (thirdDate h+q))) -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+q)))%Z ->
 (exists jT,jT+1<=S (thirdDate h+q)/2 /\ (tollL (dP d)<=lin3e573_order.valueAt d (xs O) (S (thirdDate h+q)) jT)%Z) ->
 P0=dP d -> (forall v,v<mm -> g v=rowIn d (xs O) v) ->
 lin3xt3_lcut.oneRow P0 g d (xs O) h mm mm (d,xs O,S (thirdDate h+q),mm,lin3xt3_lcut.dueOf d (xs O) (thirdDate h+q)).
Proof.
 intros K7 HK0 I El Ek Ep R Ra Li Co Mny Ag Bg Lt2 Du Gd Tl (jT & J1 & T1) EP Eg. right.
 destruct Du as [(Q & Edg & Cp & Lw & _)|(Q & Cp)].
 - right. rewrite (lin3xt3_lcut.due_even d _ h q Q). specialize (Gd Q). subst q.
   exact (lin3xy1_due1.shape_u ka i d W xs h mm jT K0 K7 I El Ek Ep R ltac:(clear - HK0;lia) Ra Li Co Mny Ag Lt2 Edg Gd Lw Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
 - left. rewrite (lin3xt3_lcut.due_odd d _ h q Q).
   exact (lin3xy1_due2.shape_x ka i d W xs h q mm jT K0 K7 I El Ep Q R HK0 Ra Li Co Ag Bg Lt2 Cp Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
Qed.
End Due.
End lin3xy1_one.

Module lin3xy1_orbit.
(* The orbit of the line's rows, from rectangles with marker bound (8+4h+q)/2: the tower of cut rows, the visits it passes on, and the tied rows above
   it. *)
(* A tied row's step, for any marker bound. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate
 lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation callG := lin3i36_line.callG.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation towerV := lin3i36_visit.towerV.
Local Notation callV := lin3i36_line.callV.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Lemma tie_stepK d r h k q (l':rowsT) qs' P g u W x U K :
 lin3x17_row.rowRect d W x U K -> x 0=r -> P=dP d -> u=thirdDate h -> (forall i, g i=rowIn d r i) ->
 lin3i37_bridge.tcnt l' qs'=k -> q<=3 -> 8+4*(h+k)+q<=U -> 7+4*(h+k)+q<=2*K ->
 lin3i37_bridge.tieOK l' qs' (Pnx (dP d)) (childClock d r) h ->
 lin3i37_bridge.tieOK ((d,r,h)::l') (q::qs') P g u.
Proof.
 intros R E EP Eu Eg Ek Hq HU HK OK. subst r. cbn [lin3i37_bridge.tieOK tl hd]. rewrite Ek.
 split;[exact EP|]. split;[exact Eu|]. split;[exact Eg|]. split;[exact (proj1 (proj2 R))|].
 split;[intros i Hi;apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R i);clear - Hi HU HK;lia|].
 split;[exact Hq|]. split;[|exact OK].
 intros v Hv. unfold thirdDate in Hv. apply (lin3ex6u_c_h50_bridge.rect_fund d W x U K R v);[clear - Hv HU Hq;lia|].
 pose proof (Nat.Div0.mul_div_le v 2) as Hd. revert HK Hv Hd. generalize (v/2). clear. intros. lia.
Qed.
Lemma half2 h q : 7+4*h+q<=2*((8+4*h+q)/2).
Proof. pose proof (Nat.div_mod_eq (8+4*h+q) 2). pose proof (Nat.mod_upper_bound (8+4*h+q) 2 ltac:(discriminate)). lia. Qed.
Lemma markers h q : 4+2*h<=(8+4*h+q)/2.
Proof. pose proof (half2 h q). lia. Qed.
Section Rows.
Variables (n M m h2x q2 c:nat) (Hf qf:nat->nat).
Local Notation ka := (level n).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation bT := (lin3i27_grow.baseT n d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation Mj := (Mf h2x Hf).
Local Notation ten := (lin3i37_inst.rowsTen n d2 ds).
Local Notation qsj := (qsL qf).
Hypothesis K : 9<=ka.
Hypothesis EM : ka=M+6.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Room : forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true n Q.
Hypothesis Ch : lin3xg2_rows.rowChainG M m h2x q2 c Hf qf.
Hypothesis Sl : lin3yb7_ready.rowSlots q2 qf.
Hypothesis Ti : rowTies M c Hf qf.
Hypothesis Rect : forall j,j<=M -> lin3x17_row.rowRect (ds j) (lin3ex6u_y01h_rows.rowW ka j) (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)) (8+4*Hf j+qf j) ((8+4*Hf j+qf j)/2).
Hypothesis Two : lin3x17_row.rowRect d2 (lin3h32_rows.W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) (8+4*h2x+q2) ((8+4*h2x+q2)/2).
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma cM : c<M. Proof. exact (proj2 (proj2 Ch)). Qed.
Let late : forall j,j<=c -> thirdDate (Hf j)+qf j<=Mj j.
Proof. intros j J. exact (proj1 (proj2 Ch) j (Nat.lt_le_incl _ _ (Nat.le_lt_trans _ _ _ J cM))). Qed.
Let size := lin3xg2_orbit.size n K.
Let link := lin3xg2_orbit.link n K.
Let base := lin3xg2_orbit.base n.
Let chain_two := lin3xg2_orbit.chain_two n K.
Let link_two := lin3xg2_orbit.link_two n K.
Let below_two := lin3xg2_orbit.below_two n.
Let call_all := lin3xg2_orbit.call_all n m K Lim.
Let two_late : thirdDate h2x+q2<m := proj1 Ch.
Let quota : forall j,qf j<=3 := proj2 Sl.
Let tie_at := lin3xg2_orbit.tie_at M c Hf qf Ti.
Let tie_count := lin3xg2_orbit.tie_count n M c Hf qf Ti.
Let two_rapid := lin3xg2_orbit.two_rapid n K.
Let two_size := lin3xg2_orbit.two_size n K.
Let compatible_two := lin3xg2_orbit.compatible_two n K.
Lemma towerC a : forall i P g, i+S a=S c -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 towerV (rowsC n d2 ds i (S a)) P g (Mj i) (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Mj (S c)).
Proof.
 pose proof cM as CM. induction a as [|a IH];intros i P g Ei EP Eg.
 - assert (i=c) by (clear - Ei;lia). subst i. pose proof (late c (le_n _)) as Lt.
   apply (lin3i37_inst.tv_rect' (ds c) (bT c) _ _ _ _ _ _ _ (Mj c) (Hf c) _ _ _ (Rect c (Nat.lt_le_incl _ _ CM)) (base c) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|apply markers|]. apply lin3i36_visit.tv_nil. apply le_n.
 - assert (J:i<=c) by (clear - Ei;lia). assert (JM:i<=M) by (clear - J CM;lia). assert (J95:i<=195+ka) by (clear - JM EM K;lia). pose proof (late i J) as Lt.
   apply (lin3i37_inst.tv_rect' (ds i) (bT i) _ _ _ _ _ _ _ (Mj i) (Hf i) _ _ _ (Rect i JM) (base i) EP (fun v _=>Eg v));
   [clear - Lt;lia|clear;lia|apply markers|].
   exact (IH (S i) _ _ ltac:(clear - Ei;lia) (size i J95) (fun v=>link i v J95)).
Qed.
Lemma tower_u : towerV ((d2,amK)::rowsC n d2 ds 0 (S c)) (Pnx (upperP ka)) (callG n) m (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c).
Proof.
 pose proof two_late as Lt.
 apply (lin3i37_inst.tv_rect' d2 amK _ _ _ _ _ _ _ m h2x _ _ _ Two eq_refl below_two call_all);
  [clear - Lt;lia|clear;lia|apply markers|].
 exact (towerC c 0 _ _ eq_refl (eq_sym (proj1 chain_two)) link_two).
Qed.
Lemma visits_all FbN : visitsV (Pnx (dP (ds c))) (childClock (ds c) (bT c)) (Hf c) (stackV (callV n FbN) ((d2,amK)::rowsC n d2 ds 0 (S c))).
Proof.
 apply (lin3i36_visit.tower_visits _ _ _ _ _ _ _ _ tower_u).
 exact (lin3x24_calls.call_visitsV n (4*m+11) K7 Lim Room FbN m (le_n _)).
Qed.
Lemma ties_ok a : forall i P g, i+a=M -> c<i -> P=dP (ds i) -> (forall v,g v=rowIn (ds i) (bT i) v) ->
 lin3i37_bridge.tieOK (ten i (S a)) (qsj i (S a)) P g (13*4^(S a)-3).
Proof.
 induction a as [|a IH];intros i P g Ei Ci EP Eg.
 - assert (i=M) by (clear - Ei;lia). subst i. rewrite <-(lin3i37_inst.third_ten 0).
   destruct (lin3i35_ten.tower_ten n 80 80 0 K Lf) as (_ & T & _).
   assert (E6:ka-6=M) by (clear - EM;lia). rewrite E6 in T.
   destruct (T M (le_n _)) as (RA & Pay & _). rewrite Nat.sub_diag in Pay.
   change (3*4^0-3+4^0*10) with 10 in Pay.
   cbn [lin3i37_inst.rowsTen qsL lin3i37_bridge.tieOK lin3i37_bridge.tcnt tl hd].
   split;[exact EP|]. split;[reflexivity|]. split;[exact Eg|]. split;[exact RA|].
   split;[intros v Hv;apply Pay;change (13*4^0-3+0) with 10 in Hv;exact Hv|].
   split;[exact (quota M)|]. split;[|exact I].
   pose proof (Rect M (le_n _)) as R. rewrite (proj1 (proj2 Ti)) in R. rewrite <-(base M).
   intros v Hv. change (13*4^0-3+0) with 10 in Hv. unfold thirdDate in Hv.
   apply (lin3ex6u_c_h50_bridge.rect_fund (ds M) _ _ _ _ R v);[clear - Hv;lia|].
   apply Nat.Div0.div_le_mono. clear - Hv. lia.
 - rewrite <-(lin3i37_inst.third_ten (S a)).
   pose proof (tie_count a (S i) ltac:(clear - Ei;lia) ltac:(clear - Ci;lia)) as E. rewrite <-(tie_at i ltac:(clear - Ei Ci;lia)) in E.
   assert (Ji:i<=M) by (clear - Ei;lia). assert (J95:i<=195+ka) by (clear - Ji EM K;lia).
   pose proof (Rect i Ji) as R. rewrite <-E in R.
   exact (tie_stepK (ds i) (bT i) (13*4^(S a)-3) (lin3i37_bridge.tcnt (ten (S i) (S a)) (qsj (S i) (S a))) (qf i) (ten (S i) (S a)) (qsj (S i) (S a)) P g _ _ _ _ _
    R (base i) EP eq_refl Eg eq_refl (quota i) (le_n _) (half2 _ _)
    (IH (S i) _ _ ltac:(clear - Ei;lia) ltac:(clear - Ci;lia) (size i J95) (fun v=>link i v J95))).
Qed.
(* A tied row as a kind of lin3xg2_kind. *)

Theorem kind_tie j : j<=M -> dt Hf qf j=Mj j -> lin3xg2_kind.kindAt n h2x c Hf qf j (lin3x20_guard.tieFront3 (qf j)).
Proof.
 intros JM Eq. pose proof (Rect j JM) as R. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). unfold lin3xg2_kind.kindAt. rewrite <-Eq. rewrite <-(base j). split.
 - intros _. exact (lin3xg2_row.pass_tie _ _ (Hf j) (qf j) (proj2 Sl j) (lin3xy1_one.fund_rect _ _ _ _ _ _ _ R (half2 _ _) eq_refl (proj2 Sl j))).
 - intros mg fr Mg. right. exact (lin3xy1_row.tie_free3 ka (S (S j)) (ds j) _ _ (Hf j) (qf j) _ K7 El Ek Ep R (half2 _ _) mg fr (proj2 Sl j) Mg).
Qed.

End Rows.
End lin3xy1_orbit.

Module lin3yb1_carry.
(* One row left unpaid at a date 0 mod 4 (slot 3), any deck.  The visit at that date passes through the row and is one more ordinary visit of the row above it. The tape law is lin3e774_pass.train_parent. carry_rowK: the word above the row changes by the walk Child, the row starts at S x with the bare gap (bareOf).
   carryEnd / carry_end: the same as a fact of a row, with the date after it kept. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick
 lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound lin3e716_rear lin3e716_iter
 lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn lin3e9_unit lin3e9_inv.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation rapid := lin3e318_three.rapid.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation trainPrice := lin3e774_inside.trainPrice.
Definition bareOf (d:ldat) (r:Z) (x h:nat) : lin3e257_budget.fields := lin3f34_rows.extraFields (dP d) (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
(* first date x = thirdDate h+3: the fee is there, the price is in the train band under the toll, the word above can take the visit, and what is handed up is the row's own call number h *)
Definition passOnce (d:ldat) (r:Z) (x h:nat) : Prop := let g:=lin3e570_slots.feeAt d r (thirdDate h) in exists gf,
 lin3i38_kept.cutFields d r h 3=((thirdDate h+3)/2,lin3e525_tick.sixGap (dP d),Some g,Some gf) /\
 trainPrice d (rowPrice d r x) /\ (rowPrice d r x<tollL (dP d))%Z /\ lin3e769_ready.slotReady (dP d) (rowPrice d r x) g /\
 (0<=lin3e230_cost.thirdGap (dP d) gf)%Z /\ lin3e525_tick.further (dP d) (rowPrice d r x) g gf=childClock d r h.
Theorem carry_visit d r x h z R v T' gf (g:=lin3e570_slots.feeAt d r (thirdDate h)) j :
 viable d r -> rapid d -> durable d r x -> markedFrom d r x -> 0<x -> x mod 2=0 ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> lin3e769_ready.slotReady (dP d) (rowPrice d r x) g -> (0<=lin3e230_cost.thirdGap (dP d) gf)%Z ->
 present d r x z -> visible z=(j,lin3e525_tick.sixGap (dP d),Some g,Some gf) ->
 walks (Pnx (dP d)) (lin3e525_tick.further (dP d) (rowPrice d r x) g gf) [] (runsZ (Pnx (dP d)) (List.tl z) R) v T' ->
 exists w,walks (dP d) (rowIn d r x) z R w T' /\ kept d r (S x) (S x/2) T' w (slotRuns (dP d) (bareOf d r x h) (runsZ (Pnx (dP d)) v T')).
Proof.
 intros V Rap Du Mk X0 Ev Band Lt Check Room Z0 View Child. set (T:=runsZ (Pnx (dP d)) (List.tl z) R) in *.
 pose proof (proj2 Z0) as Stock. unfold lin3e558_quiet.stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj2 Stock).
 pose proof (lin3e732_parent.clock_keep d r x z R Z0) as Old. rewrite View in Old. fold T in Old.
 pose proof (lin3e774_pass.train_parent d r x z g gf T v T' V Du Mk Z0 Band W Check Room Child) as Act. cbv zeta in Act.
 assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r x (x/2)++[lin3e525_tick.sixGap (dP d)],Some g,Some gf)] T).
 { rewrite (proj2 Old). cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite (lin3xf4_cut.half_even x Ev). eexists. split;[exact (lin3v09_root.walk_tail (dP d) _ z R _ T _ T' Eq Act)|]. split.
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [J|J].
   + pose proof (proj1 (lin3e695_edge.first_iff d r x V Rap) (or_introl J)) as B. change (tollL (dP d)<=rowPrice d r x)%Z in B. lia.
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - cbn [runsZ]. rewrite lin3e323_base.split_trail. unfold bareOf,lin3f34_rows.extraFields. reflexivity.
Qed.
Theorem carry_rowK A d r i m h R t c v T' :
 let x:=thirdDate h+3 in
 visitsV (dP d) (rowIn d r) m A ->
 (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r x -> durable d r (S x) -> S x<m ->
 passOnce d r x h -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c -> walks (Pnx (dP d)) (childClock d r h) [] (runsZ (Pnx (dP d)) t R) v T' ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (bareOf d r x h) (runsZ (Pnx (dP d)) v T'))).
Proof.
 intros x V Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk (z & O & Start) Child.
 assert (Od:x mod 2=0) by (unfold x,thirdDate;replace (9+4*h+3) with (0+(6+2*h)*2) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z 3 false 0 (le_n _) Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold x in Act,Pw.
 destruct (proj1 (proj2 V) R (thirdDate h) z c 3 false 0 w ltac:(fold x;lia) ltac:(lia) Start Act) as (c1 & Run1 & Start1). fold x in Start1.
 assert (X0:0<x) by (unfold x,thirdDate;lia).
 destruct Cap as (gf & Efs & Band & Lt & Check & Room & Sent).
 rewrite <-Sent in Child.
 assert (Child2:walks (Pnx (dP d)) (lin3e525_tick.further (dP d) (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)) gf) [] (runsZ (Pnx (dP d)) (List.tl w) R) v T') by (rewrite Tw,Et;exact Child).
 destruct (carry_visit d r x h w R v T' gf _ Vi Ra Du Mk X0 Od Band Lt Check Room Pw (eq_trans Vw Efs) Child2) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 pose proof (lin3xf4_cut.marked_even d r x Od Mk) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
(* the same as a fact of the row: v, T' = what the extra visit makes of the word above *)
Definition carryEnd (d:ldat) (r:Z) (h u m:nat) (fv:lin3e257_budget.fields) : Prop := forall A R t c v T',
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h t c -> walks (Pnx (dP d)) (childClock d r h) [] (runsZ (Pnx (dP d)) t R) v T' ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (runsZ (Pnx (dP d)) v T'))) /\
  (u<m /\ viable d r /\ rapid d /\ linedUp d) /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Theorem carry_end d r i m h (x:=thirdDate h+3) :
 (forall v,thirdDate h<=v<x -> rowFund d r v) -> viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r x -> durable d r (S x) -> S x<m ->
 passOnce d r x h -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 carryEnd d r h (S x) m (bareOf d r x h).
Proof.
 intros Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk A R t c v T' V O Child.
 destruct (carry_rowK A d r i m h R t c v T' V Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk O Child) as (T & post & dst & Run & End & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. split;[exact (conj Hm (conj Vi (conj Ra Li)))|].
 assert (Od:x mod 2=0) by (unfold x,thirdDate;replace (9+4*h+3) with (0+(6+2*h)*2) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo (lin3xf4_cut.marked_even d r x Od Mk)).
Qed.
End lin3yb1_carry.

Module lin3yb1_bare.
(* The numbers of a row that carries at x = thirdDate h + 3, on a price rectangle (any level k, any row index i) (slot 3).
   pass_x : lin3yb1_carry.passOnce, from 2 price <= 11 4^P, the class of the price in the short window (Mid) and the word above ready (Rdy).
   bare_free : the line guard of the row from S x on, front FE. *)
Import Znumtheory Zpow_facts lin3e35_kap lin3e9_unit lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone
 lin3e9_inv lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e302_pure lin3e38_lvl lin3h32_line lin3h36_four lin3i27_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation viable := lin3e664_prefix.viable.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Section Extend.
(* The word above is ready, from a route. *)
Local Open Scope nat_scope.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.sentAt lin3e570_slots.feeAt.
Lemma extend_route d r h (u:=lin3e566_core.localDate (S h)) :
 lin3e42_fast.RegA (dP d) -> lin3e583_block.routePaid d r h -> (forall v,u<=v<u+3 -> lin3e570_row.rowFund d r v) -> (0<=rowPrice d r (u+3))%Z ->
 lin3e566_stream.rowReady d r h /\ (0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r u (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 intros R A F X. pose proof (lin3e583_block.route_lv _ _ _ A) as D. pose proof (proj1 (proj2 D)) as L. pose proof (lin3e583_block.route_rich _ _ _ R A) as G.
 pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F u ltac:(lia)))) as P0. pose proof (lin3e570_block.price_bounds _ _ _ (F (S u) ltac:(lia))) as P1. pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (lin3e583_block.route_prices _ _ _ A)|].
   rewrite <-lin3e566_stream.step_core by exact L. split;[|exact G].
   destruct (lin3e570_block.row_diagonal d r (S h) L) as (B & C & E & H).
   unfold lin3e549_fee.payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H. exact (conj P0 (conj P1 (conj P2 X))).
 - unfold lin3e570_slots.savedAt. apply lin3e288_reserve.rich_gap;[exact R|exact G|exact P0|]. pose proof (lin3e288_class.max_width _ D). lia.
Qed.
Lemma sent_def d r t G : lin3e525_tick.further (dP d) (rowPrice d r (t+3)) (lin3e570_slots.feeAt d r t) (lin3e570_slots.savedAt d r t G)=lin3e570_slots.sentAt d r t G.
Proof. reflexivity. Qed.
Lemma sent_gen d r h : (2<=dlam d)%Z -> (forall j,j<=h -> lin3e566_stream.rowReady d r j) ->
 lin3e525_tick.further (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h)) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h))=childClock d r h.
Proof.
 intros L Rd. rewrite sent_def,lin3e768_prior.date_three,lin3e570_block.sent_gap by exact L. exact (lin3e566_weight.stream_law d r h Rd).
Qed.
End Extend.
Section Two.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h m jT:nat).
Local Notation r := (xs 0%nat).
Local Notation x := (thirdDate h+3)%nat.
Local Notation P := (dP d).
Hypothesis K : (7<=k)%nat.
Hypothesis I : (i<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W xs (8+4*h+3) (5+2*h).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Mny : 4*dM d<=4^Z.of_nat (dP d).
Hypothesis Age : (S (dh d)<=lin3e579_speed.speed i*(x-x/2))%nat.
Hypothesis J : (S x<m)%nat.
Hypothesis Cap : rowPrice d r x<=APz P.
Hypothesis C11 : 2*rowPrice d r x<=11*4^Z.of_nat P.
Hypothesis Low : rowPrice d r x<tollL P.
Hypothesis Tl : tollL P<=rowPrice d r (S x).
Hypothesis Tw : (jT+1<=S x/2)%nat /\ tollL P<=valueAt d r (S x) jT.
Lemma even_x : (x mod 2=0)%nat.
Proof. unfold thirdDate. replace (9+4*h+3)%nat with (0+(6+2*h)*2)%nat by lia. rewrite Nat.Div0.mod_add. reflexivity. Qed.
Lemma V : viable d r. Proof. exact (lin3i37_row.rect_viable d W xs _ _ R). Qed.
Lemma Mk : lin3e695_turn.markedFrom d r x. Proof. exact (lin3i37_row.marked_age d r x i (proj1 V) Co El Age). Qed.
Lemma x9 : (9<=x)%nat. Proof. unfold thirdDate. lia. Qed.
Lemma Mk1 : lin3e695_turn.markedFrom d r (S x). Proof. exact (lin3xf4_cut.marked_even d r x even_x Mk). Qed.
Lemma P4 : (dP d mod 4=0)%nat. Proof. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma Rs y : (dlam d*y+dkap d) mod 4=3. Proof. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y). Qed.
Lemma Pl : lin3e725_tag.plainRow d r. Proof. exact (conj V (conj P4 Rs)). Qed.
Lemma fits1 : pricesFit d r (S x) (S x/2)%nat.
Proof.
 pose proof (Nat.Div0.mul_div_le x 2) as Hx. rewrite (lin3xf4_cut.half_even x even_x). apply lin3e725_tag.tags_before;[exact Pl|pose proof x9;lia|]. intros j Hj.
 refine (Z.le_trans _ _ _ _ Cap). change (rowPrice d r x) with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x j x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(clear - Hj Hx;lia) ltac:(clear - Hx;lia) (le_n _) ltac:(clear - Hj;lia)).
Qed.
Lemma fund a : (a<x)%nat -> lin3e570_row.rowFund d r a.
Proof.
 intro Ha. apply (lin3ex6u_c_h50_bridge.rect_fund d W xs _ _ R a);unfold thirdDate in Ha;[clear - Ha;lia|].
 apply (Nat.le_trans _ ((1+(5+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Ha;lia|]. rewrite Nat.div_add by discriminate. clear. change (1/2)%nat with 0%nat. lia.
Qed.
Lemma early a : (1<=a<x)%nat -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a).
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0].
 split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 exact (lin3e725_tag.plain_digit d r a (a/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le a 2);clear - Ha H;lia)).
Qed.
Lemma lam2 : 2<=dlam d. Proof. rewrite El. apply lin3e40_w4.lamT_ge. Qed.
Lemma sizeA : lin3e42_fast.RegA P. Proof. exact (proj1 (proj2 R)). Qed.
Lemma price0 : 0<=rowPrice d r x.
Proof. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))). Qed.
Lemma good_paid (j:nat) : (j<=h)%nat -> lin3e583_block.routePaid d r j.
Proof. intro Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W xs _ _ R j);clear - Hj;lia. Qed.
Lemma t_local : thirdDate h=lin3e566_core.localDate (S h). Proof. exact (lin3e768_prior.date_three h). Qed.
Lemma ready_room : (forall j,(j<=h)%nat -> lin3e566_stream.rowReady d r j) /\ 0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)).
Proof.
 destruct (extend_route d r h sizeA (good_paid h (le_n _)) ltac:(intros j Hj;apply fund;rewrite <-t_local in Hj;clear - Hj;lia) ltac:(rewrite <-t_local;exact price0)) as (A & B).
 rewrite <-t_local in B. split;[|exact B].
 intros j Hj. destruct (Nat.eq_dec j h) as [->|N];[exact A|]. exact (lin3e583_block.route_ready d r j sizeA (good_paid j Hj) (good_paid (S j) ltac:(clear - Hj N;lia))).
Qed.
Lemma sent_up : lin3e525_tick.further P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h))=childClock d r h.
Proof. exact (sent_gen d r h lam2 (proj1 ready_room)). Qed.
Hypothesis Mid : lin3e774_residue.middle P (rowPrice d r x) -> lin3e774_land.good P (dh d) (lin3e774_residue.startT P (rowPrice d r x)).
(* The word above takes the visit: childReady at the hit value, from the row's own test *)
Local Notation bT := (rowPrice d r (S (thirdDate h))).
Local Notation cT := (rowPrice d r (S (S (thirdDate h)))).
Local Notation NN := (2*S (dP d)+2)%nat.
Lemma base_r : lin3h32_line.massG d W 1 r.
Proof. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) as B. specialize (B 0%nat (Nat.le_0_l _)). change (Z.of_nat 0) with 0 in B. rewrite Z.pow_0_r in B. exact B. Qed.
Lemma mass_u u a : (a<=u)%nat -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) u a) (valueAt d r u a).
Proof.
 intro A. pose proof (lin3i43_cut.mass_at d r u a (proj1 R) A) as V. pose proof base_r as B. unfold lin3h32_line.massG in *. rewrite Z.mul_1_l in B. rewrite B in V. exact V.
Qed.
Lemma half_b : ((S (thirdDate h))/2=5+2*h)%nat. Proof. unfold thirdDate. symmetry. apply (Nat.div_unique _ 2 _ 0);lia. Qed.
Lemma half_c : ((S (S (thirdDate h)))/2=5+2*h)%nat. Proof. unfold thirdDate. symmetry. apply (Nat.div_unique _ 2 _ 1);lia. Qed.
Lemma mass_b : lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) bT.
Proof. change bT with (valueAt d r (S (thirdDate h)) (S (thirdDate h)/2)). rewrite half_b. replace (S (thirdDate h)) with (10+4*h)%nat by (unfold thirdDate;lia). apply mass_u. lia. Qed.
Lemma mass_c : lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) cT.
Proof. change cT with (valueAt d r (S (S (thirdDate h))) (S (S (thirdDate h))/2)). rewrite half_c. replace (S (S (thirdDate h))) with (S (10+4*h))%nat by (unfold thirdDate;lia). apply mass_u. lia. Qed.
Lemma early_cap a : (1<=a<x)%nat -> 0<=rowPrice d r a /\ 4*rowPrice d r a<=4^Z.of_nat P /\ rowPrice d r a<=rowPrice d r x.
Proof.
 intro Ha. destruct (lin3e570_block.price_bounds _ _ _ (fund a ltac:(clear - Ha;lia))) as [L0 U0]. split;[exact L0|]. split;[pose proof Mny as M;clear - M U0;lia|].
 change (valueAt d r a (a/2)<=valueAt d r x (x/2)). apply (lin3e573_order.mark_order d r a (a/2) x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))));[apply Nat.Div0.div_le_upper_bound;lia|apply Nat.Div0.div_le_upper_bound;lia|lia|apply Nat.Div0.div_le_mono;lia].
Qed.
Lemma hit_here : lin3e229_hit.hitValue P (rowPrice d r x) (Z.of_N (lin3e570_slots.feeAt d r (thirdDate h)))=lin3e229_hit.hitY P bT cT (rowPrice d r x) /\
 4*Z.of_nat NN+8<=lin3e229_hit.hitY P bT cT (rowPrice d r x) /\ 8*lin3e229_hit.hitY P bT cT (rowPrice d r x)+8<=23*4^Z.of_nat NN.
Proof.
 destruct (early_cap (S (thirdDate h)) ltac:(clear;lia)) as (B0 & B1 & B2). destruct (early_cap (S (S (thirdDate h))) ltac:(clear;lia)) as (C0 & C1 & _).
 split.
 - unfold lin3e570_slots.feeAt. rewrite (lin3e271_full.train_price d _ _ (proj1 R) B0 C0). exact (lin3e229_hit.hit_closed _ _ _ _ (proj1 sizeA)).
 - apply (lin3x93_route.hit_band23 P bT cT (rowPrice d r x) (proj1 sizeA) B0 B1 C0 C1 B2).
   pose proof C11 as C. pose proof (Z.pow_le_mono_r 4 2 (Z.of_nat P) ltac:(lia) ltac:(pose proof (proj1 (proj2 (proj2 R)));lia)) as Q8. change (4^2) with 16 in Q8.
   revert C Q8. generalize (rowPrice d r x) (4^Z.of_nat P). intros p A C Q8. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) C). pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) Q8). lia.
Qed.
(* from a test up to 23/8 (rows two and three) *)
Theorem rdy_room : (0<=lin3e229_hit.hitY P bT cT (rowPrice d r x) -> 8*lin3e229_hit.hitY P bT cT (rowPrice d r x)+8<=23*4^Z.of_nat NN -> lin3e582_route.childReady NN (lin3e229_hit.hitY P bT cT (rowPrice d r x))) ->
 lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Proof. intro H. destruct hit_here as (E & A & B). unfold lin3e769_ready.slotReady. rewrite E. apply H;[lia|exact B]. Qed.
(* any row: the rectangle's own test, up to 5/2, i.e. price < 5 4^P *)
Theorem rdy_five : rowPrice d r x<5*4^Z.of_nat P -> lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Proof.
 intro H5. destruct hit_here as (E & A & _). unfold lin3e769_ready.slotReady. rewrite E. assert (Y0:0<=lin3e229_hit.hitY P bT cT (rowPrice d r x)) by lia.
 destruct (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 R)))))) (10+4*h)%nat (5+2*h)%nat bT cT (rowPrice d r x) ltac:(lia) mass_b mass_c Y0) as (a & j & t & W0).
 intros q rho g Eq Two Rho G Psi. refine (lin3e580_sound.all_sound q _ rho g _ a j t Eq Two Rho G Psi Y0 _ W0).
 destruct (early_cap (S (thirdDate h)) ltac:(clear;lia)) as (B0 & _ & B2). destruct (early_cap (S (S (thirdDate h))) ltac:(clear;lia)) as (C0 & _ & _).
 unfold lin3e229_hit.hitY. replace (Z.of_nat NN) with (Z.of_nat P+Z.of_nat P+4) by lia. rewrite !Z.pow_add_r by (clear - Ep;lia). change (4^4) with 256. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as A0.
 pose proof price0 as P0. revert H5 B0 B2 A0 C0 P0. generalize (rowPrice d r x) bT cT (4^Z.of_nat P). intros p b c X0. intros H5 B0 B2 A0 C0 P0.
 pose proof (Z.mul_le_mono_nonneg_l (32+128*(p-b)) (640*X0-96) X0 A0 ltac:(lia)) as M. lia.
Qed.
Hypothesis Rdy : lin3e769_ready.slotReady P (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
Lemma band : lin3e774_inside.trainPrice d (rowPrice d r x).
Proof.
 split;[exact price0|]. split;[|exact Mid]. unfold lin3e772_index.chargeAt,lin3e774_residue.scale. pose proof C11 as C. pose proof (lin3w11_rows.size_pow _ (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia)))) as Sz. rewrite <-Ep in Sz. clear - C Sz. lia.
Qed.
Theorem pass_x : lin3yb1_carry.passOnce d r x h.
Proof.
 pose proof ready_room as (_ & Rm). exists (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h)).
 split.
 - rewrite <-(lin3i49_form.ret_cut d r h 3 ltac:(lia)). pose proof (lin3e768_prior.phase_three d r x) as Pt.
   assert (Tx:lin3e565_tail.thirdLength x=h) by (unfold lin3e565_tail.thirdLength,thirdDate;symmetry;apply (Nat.div_unique _ _ _ 3);lia).
   cbv zeta in Pt. rewrite Tx in Pt. exact (Pt eq_refl).
 - split;[exact band|]. split;[exact Low|]. split;[exact Rdy|]. split;[exact Rm|exact sent_up].
Qed.
Lemma slot_x : botOKG P (FE,3%nat) (lin3yb1_carry.bareOf d r x h).
Proof.
 unfold lin3yb1_carry.bareOf,lin3f34_rows.extraFields. cbn [lin3i42_link.botOKG]. split;[|exact Logic.I].
 destruct (extend_route d r h sizeA (good_paid h (le_n _)) ltac:(intros j Hj;apply fund;rewrite <-t_local in Hj;clear - Hj;lia) ltac:(rewrite <-t_local;exact price0)) as (_ & _).
 unfold lin3e768_pass.backGap. change 2%N with (Z.to_N 2).
 assert (Y3:rowPrice d r x mod 4=3) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 rewrite <-Z2N.inj_sub by lia. apply lin3x93_wide.rich_taggedW.
 exact (lin3x93_wide.wide_bandW (dP d) _ _ _ sizeA P4 (early (S (thirdDate h)) ltac:(clear;lia)) (early (S (S (thirdDate h))) ltac:(clear;lia)) (conj price0 (conj C11 Y3))).
Qed.
Theorem row_carries mm : (S x<mm)%nat -> lin3yb1_carry.carryEnd d r h (S x) mm (lin3yb1_carry.bareOf d r x h) /\ lin3yb1_again.keepRow d r (S x) mm.
Proof.
 intro Hm. destruct (lin3i37_row.turn_atoms d r (S x) i V Ra El Lu Mk1 Tl) as (Fi & Fo & Du1 & _).
 split.
 - apply (lin3yb1_carry.carry_end d r i mm h);[intros a Ha;apply fund;clear - Ha;lia|exact V|exact El|exact Ra|exact Lu|exact (lin3i37_row.durable_marked d r x (proj1 V) (proj1 Lu) Mk)|exact Du1|exact Hm|exact pass_x|exact Tl|exact Fi|exact Fo|exact Mk].
 - split;[exact Hm|]. split;[exact V|]. split;[exact Ra|]. split;[exact Lu|].
   exact (lin3e716_iter.keep_later d r (S x) _ i V El Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1).
Qed.
End Two.
End lin3yb1_bare.

Module lin3yb1_crows.
(* The link of a row of the line when the row below may carry: linkC b d r u m0 mm v f, with b = true when the row's deadline is one later than its own. *)
(* 2. The ledger.  uu j, vv j = the date and the word row j+3 starts with; u2, v2 = those of row two *)
Import Znumtheory Zpow_facts lin3e35_kap lin3r_rules lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3h17_e546_gate
 lin3h22_values lin3ex6u_y01h_orbit lin3ex6u_y01h_free.
Local Open Scope nat_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Rows.
(* one row: passes (or carries), can go on if the row below carries, link with its true deadline *)
Definition linkC (b:bool) (d:ldat) (r:Z) (u m0 mm:nat) v (f:lin3f27_link.front->lin3f27_link.front) : Prop := forall mg fr,(1<=mg)%Z -> (b=true -> fr<>FV) -> rowGrow d r u m0+4<=lin3e714_train.limit (dP d) ->
 lin3x12_guard.freeG mg d r u mm v (fr,3) (f fr,3) \/ lin3x14_guard.free2G mg d r u mm v (fr,3) (f fr,3) \/ lin3xt0_tall.linkAt mg (d,r,u,mm,v) (fr,3) (f fr,3).

End Rows.
End lin3yb1_crows.

Module lin3yb1_four.
(* Row two's marker 0 one date later, at S m, when the root is the low one of remainder 3 (C = 4m+15). The identity between two neighbouring rows, at t = m+4, links it to the root's own price rootX k = value at (C, marker (C+1)/2), so rootX <= 15 X gives two cases and no gap: saved, or gone with the numbers a gone row needs (lin3exv_edge.spentMark).
   The line's masses are massR / 16336; before_dk is lin3exv_edge.before_small for any mass. *)
Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e40_w4 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured
 lin3e504_hist lin3e547_product lin3e549_second lin3e555_order lin3e573_order lin3e9_unit lin3w11_mass lin3w11_rows lin3exv_law lin3exv_rows
 lin3exv_edge.
Local Open Scope Z_scope.
Local Opaque lamT kapT.
Theorem before_dk k j d r W h : (7<=k)%nat -> LvD d -> dlam d=lamT (S j) -> dkap d=kapT k (S j) -> dP d=PL k (S (S j)) -> vL (lamT (S j)) (kapT k (S j)) r=W -> (2<=h)%nat ->
 valueAt d r h 0<=64*4^Z.of_nat (dP d) -> valueAt d r (h-1) 0<=4^Z.of_nat (dP d) /\ valueAt d r (h-1) 1<=4^Z.of_nat (dP d).
Proof.
 intros K D El Ek Ep B H V. pose proof (lin3i43_cut.mass_at d r h 0 D ltac:(lia)) as E0. pose proof (lin3i43_cut.mass_at d r (h-1) 0 D ltac:(lia)) as E1. pose proof (lin3i43_cut.mass_at d r (h-1) 1 D ltac:(clear - H;lia)) as E2.
 rewrite El,Ek,B in E0,E1,E2. unfold vL in E0,E1,E2.
 pose proof (kap_small k (S j) (PeanoNat.Nat.lt_le_incl _ _ K)) as Kp. pose proof (below_small k j (PeanoNat.Nat.lt_le_incl _ _ K)) as Bs. unfold below in Bs.
 rewrite Ep in V|-*. pose proof (lam_big (S j)) as L. change (2^20) with 1048576 in L.
 rewrite gain_base in E0,E1. unfold gainAt in E2. replace (h-1-1)%nat with (h-2)%nat in E2 by (clear - H L;lia). change (Z.of_nat 1) with 1 in E2. rewrite Z.pow_1_r in E2.
 replace (Z.of_nat h) with (Z.succ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. replace (Z.of_nat (h-1)) with (Z.succ (Z.of_nat (h-2))) in E1 by (clear - H L;lia).
 rewrite (Z.pow_succ_r _ (Z.succ (Z.of_nat (h-2)))) in E0 by lia. rewrite (Z.pow_succ_r _ (Z.of_nat (h-2))) in E0,E1 by (clear - L;lia). unfold muL in E2.
 assert (Kx:kapT k (S j)<=(lamT (S j)-1)*4^Z.of_nat (PL k (S (S j)))).
 { refine (Z.le_trans _ _ _ (proj2 Kp) _). apply Z.mul_le_mono_nonneg_l;[lia|]. rewrite (size_S k (S j)).
   assert (1<=4^Z.of_nat (PL k (S j))) by (apply (Z.pow_le_mono_r 4 0);lia). set (y:=4^Z.of_nat (PL k (S j))) in *. clearbody y. replace (y^4) with (y*(y*(y*y))) by ring. assert (1<=y*(y*y)) by (clear - H0 L; nia). clear - E0 H0 H1 Kp L;nia. }
 assert (X0:0<4^Z.of_nat (PL k (S (S j)))) by (apply Z.pow_pos_nonneg;(clear;lia)).
 revert V E0 E1 E2 Kx Kp L X0. generalize (valueAt d r h 0) (valueAt d r (h-1) 0) (valueAt d r (h-1) 1) (4^Z.of_nat (PL k (S (S j)))) (kapT k (S j)) (lamT (S j)) (lamT (S j)^Z.of_nat (h-2)) W.
 clear. intros v0 v1 v2 X kp l g M V E0 E1 E2 Kx (Kp & _) L X0.
 assert (A:l*(l*(g*M))<=(l-1)*(65*X)) by (replace (l*(l*(g*M))) with (l*(l*g)*M) by ring;rewrite <-E0;nia).
 assert (B:l*(g*M)<=65*X) by nia.
 assert (C:l*(4*(g*M))<=260*X) by lia.
 split.
 - assert (D:(l-1)*v1<=65*X) by (replace (l*g*M) with (l*(g*M)) in E1 by ring;lia). (clear - C E1 Kp Kx L X0; nia).
 - assert (D:(l-1)*v2<=4*(65*X)) by (replace ((4*l-3)*g*M) with (4*(l*(g*M))-3*(g*M)) in E2 by ring;assert (0<=g*M \/ g*M<0) by (clear; lia);(clear - C E2 Kp L X0; nia)). nia.
Qed.
(* the root's own price and row two's marker 0 one date later *)
Theorem root_four k m x' : (7<=k)%nat -> lin3yb1_own.rootC k=(4*m+15)%nat -> 16336*vL (lamT 1) (kapT k 1) x'=lG k 0 (S m) 0 -> linked k 0 (lin3yb1_root.rootX k) x'.
Proof.
 intros K EC E'. set (d:=lowD k 3). set (r:=@lin3h15_e504_hist.due true k 0%nat). set (t:=(m+4)%nat).
 assert (Ex:lin3yb1_root.rootX k=valueAt d r (4*t-1) (2*t)).
 { unfold lin3yb1_root.rootX. rewrite EC. replace (4*m+15)%nat with (4*t-1)%nat by (unfold t;lia).
   assert (Mk:lin3e259_index.markerAt 2 (4*t-1)=(2*t)%nat) by (unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;symmetry;apply (Nat.div_unique (4*t-1+1) 2 (2*t) 0);unfold t;lia).
   rewrite Mk. reflexivity. }
 rewrite Ex. set (x:=valueAt d r (4*t-1) (2*t)).
 pose proof (proj1 (proj1 (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)))) as D.
 pose proof (mass_mark d r (4*t-1) (2*t) D ltac:(unfold t;lia)) as V. fold x in V.
 unfold d in V. rewrite !lin3w13_rootg.cap_row,lin3w13_rootg.lam_row in V.
 assert (V1:vL (lamT 0) (kapT k 0) x=gainAt (lamT 0) (4*t-1) (2*t)*lin3h68_root.startMassL true k).
 { change (lamT 0) with lam2. change (kapT k 0) with (kap2K k). unfold lin3h68_root.startMassL. rewrite !lin3w13_rootg.cap_form. exact V. }
 clear V. pose proof (lin3yb1_zero.mass_root k t ltac:(unfold t;lia)) as Ma. replace (t-3)%nat with (S m) in Ma by (unfold t;lia). rewrite <-E' in Ma.
 rewrite <-(lin3xt8_root.line_root_mass k ltac:(lia)) in Ma. split.
 - assert (N:0<=vL (lamT 0) (kapT k 0) x) by (rewrite V1;apply Z.mul_nonneg_nonneg;[apply lin3exv_edge.gain_nn,lamT_ge|exact (Z.lt_le_incl _ _ (lin3h68_root.start_positive true k ltac:(lia)))]). unfold vL in N. exact N.
 - change (Z.sub (lamT 0) 1*x+kapT k 0) with (vL (lamT 0) (kapT k 0) x). change ((lamT 1-1)*x'+kapT k 1) with (vL (lamT 1) (kapT k 1) x'). rewrite V1.
   revert Ma. generalize (mm (lamT 0)^3) (Sp (lamT 0)*Gr (lamT 0) (4^Z.of_nat (PL k 1))) (vL (lamT 1) (kapT k 1) x') (gainAt (lamT 0) (4*t-1) (2*t)) (lin3h68_root.startMassL true k). clear. intros a b c g s H.
   apply (Z.mul_reg_l _ _ 16336 ltac:(lia)). replace (16336*(a*c)) with (a*(16336*c)) by ring. rewrite H. ring.
Qed.
(* Two cases: saved, or gone. *)
Theorem two_spent k m d r W : (7<=k)%nat -> lin3yb1_own.rootC k=(4*m+15)%nat -> LvD d -> dlam d=lamT 1 -> dkap d=kapT k 1 -> dP d=PL k 2 -> vL (lamT 1) (kapT k 1) r=W -> 16336*W=massR k 0 -> (1<=m)%nat ->
 lin3yb1_root.rootX k<=15*4^Z.of_nat (upperP k) -> valueAt d r (S m) 0<=AP (dP d) \/ spentMark d r (S m).
Proof.
 intros K EC D El Ek Ep B Em M1 C.
 assert (E':16336*vL (lamT 1) (kapT k 1) (valueAt d r (S m) 0)=lG k 0 (S m) 0).
 { pose proof (lin3i43_cut.mass_at d r (S m) 0 D ltac:(lia)) as V. rewrite El,Ek,B in V. rewrite V. unfold lin3yb1_date.lG. rewrite <-Em. ring. }
 pose proof (next_cap k 0 _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (root_four k m _ K EC E') 15 ltac:(lia) C) as U.
 assert (X0:0<4^Z.of_nat (PL k 2)) by (apply Z.pow_pos_nonneg;lia).
 assert (V:valueAt d r (S m) 0<=64*4^Z.of_nat (dP d)) by (rewrite Ep;lia).
 destruct (before_dk k 0 d r W (S m) K D El Ek Ep B ltac:(lia) V) as (A & A'). rewrite <-Ep in X0.
 destruct (Z.le_gt_cases (valueAt d r (S m) 0) (AP (dP d))) as [S0|G];[left;exact S0|right]. unfold spentMark. lia.
Qed.
Lemma room_ap k j : (7<=k)%nat -> 11*4^Z.of_nat (PL k (S (S j)))<=2*AP (PL k (S (S j))).
Proof. intro K. rewrite (lin3h78_wide.ap_form _ (regPL k (S (S j)) ltac:(lia))). pose proof (size_pow _ (size_ge k j (PeanoNat.Nat.lt_le_incl _ _ K))). lia. Qed.
End lin3yb1_four.

Module lin3xy1_cone.
(* One untied row of the line, unpaid at its date: due_kind (date 1, 2 or 3 mod 4) and carry_kind (date 0 mod 4), with a deadline u + 2 <= D0. *)
(* The free guard of a row at its second date S x, for any deadline above it (S x <= mm) *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Notation FE := lin3f27_link.FE.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Free.
Variables (k i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q m jT K0:nat).
Local Notation r := (xs 0).
Local Notation x := (thirdDate h+q).
Hypothesis K : 7<=k.
Hypothesis HK0 : 7+4*h+q<=2*K0.
Hypothesis I : i<=k.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) K0.
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Lu : lin3e695_drop.linedUp d.
Hypothesis Age : S (dh d)<=lin3e579_speed.speed i*(x-x/2).
Hypothesis Ub : lin3yb7_ready.dateOK k i x.
Hypothesis J : S x<=m.
Hypothesis Tl : (tollL (dP d)<=rowPrice d r (S x))%Z.
Hypothesis Tw : jT+1<=S x/2 /\ (tollL (dP d)<=valueAt d r (S x) jT)%Z.
Hypothesis Zero : (valueAt d r m 0<=AP (dP d))%Z.
Lemma guard2 mg fr v : (1<=mg<=mg)%Z -> lin3e695_turn.markedFrom d r (S x) -> lin3e725_tag.pricesFit d r (S x) (S x/2) -> lin3i42_link.botOKG (dP d) (FE,3) v ->
 forall lo hi,Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo -> hi+rowGrow d r (S x) (S m)+4<=lin3e714_train.limit (dP d) -> lin3i42_link.rowGuardG mg d r (S x) (S m) v (fr,3) lo hi.
Proof.
 intros Mg Mk Pf Sl lo hi Lo Hi. pose proof (lin3i37_row.rect_viable d W xs _ _ R) as Vi.
 assert (A:lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 apply (lin3w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|lia|]. destruct (lin3i43_rows.rOKn 1 ltac:(lia)) as (R0 & R1).
 assert (P4:dP d mod 4=0) by (rewrite Ep;apply lin3i43_rows.pl_mod). assert (Pl:lin3e725_tag.plainRow d r) by (split;[exact Vi|split;[exact P4|intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y)]]).
 apply (lin3yb7_cut.cut_guard_lean d r i (S x) (S m) jT Vi) with (k:=k);[rewrite Ep;apply lin3i43_rows.pl_mod|intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ K) y)|exact El|exact Ra|exact Lu|exact Mk|exact Tl|exact Pf|unfold thirdDate;clear;lia|clear - J;lia
  |replace (S m-1) with m by (clear;lia);exact Zero|exact Tw|exact K|exact I|exact Ep|exact (lin3yb7_ready.date_lean d r k i (S x) K I Ep El Ek Pl Ra (lin3yb7_ready.date_up k i x (S x) (le_S _ _ (le_n _)) Ub))|exact R0|exact R1|exact Sl|clear - Lo;lia|clear - Hi;lia].
Qed.
End Free.
Lemma due_free ka (i:nat) d W xs h q mm i0 mg fr K0 : 7<=ka -> 7+4*h+q<=2*K0 -> i<=ka -> dlam d=lamT i -> dkap d=kapT ka i -> dP d=PL ka (S i) -> lin3x17_row.rowRect d W xs (8+4*h+q) K0 -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> lin3yb7_ready.dateOK ka i (thirdDate h+q) ->
 S (thirdDate h+q)<=mm -> lin3xt3_lrows.dueKind i0 d (xs O) (thirdDate h+q) q -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+q)))%Z ->
 (exists jT,jT+1<=S (thirdDate h+q)/2 /\ (tollL (dP d)<=valueAt d (xs O) (S (thirdDate h+q)) jT)%Z) ->
 (valueAt d (xs O) mm 0<=AP (dP d))%Z -> (1<=mg<=mg)%Z ->
 lin3x12_guard.freeG mg d (xs O) (S (thirdDate h+q)) (S mm) (lin3xt3_lcut.dueOf d (xs O) (thirdDate h+q)) (fr,3) (lin3xt3_lcut.dueFront q,3).
Proof.
 intros K7 HK0 I El Ek Ep R Ra Li Co Mny Ag Bg Lt Du Tl (jT & J1 & T1) Ze Mg lo hi Lo Hi.
 assert (J2:forall y,S y<S (S y)) by (clear;lia). assert (Et:exists t,S mm-S (thirdDate h+q)=S t) by (exists (mm-S (thirdDate h+q));clear - Lt;lia). destruct Et as (t & Et).
 destruct Du as [(Q & Edg & Cp & Lw & Md)|(Q & Cp)].
 - rewrite (lin3xt3_lcut.due_even d _ h q Q). subst q. set (x:=thirdDate h+1) in *.
   split.
   + apply (guard2 ka i d W xs h 1 mm jT K0);try assumption;[exact (conj J1 T1)|eapply lin3xy1_due1.Mk1 with (m:=S (S x));eauto;clear - HK0;lia|eapply lin3xy1_due1.fits1 with (m:=S (S x));eauto;clear - HK0;lia|eapply lin3xy1_due1.slot_u with (m:=S (S x));eauto;clear - HK0;lia].
   + unfold lin3i42_link.rowFrontG. rewrite Et. destruct (lin3e767_fund.phase_one d (xs 0) x) as [].
     * unfold x,lin3e565_tail.thirdLength,thirdDate. pose proof (Nat.div_mod (9+4*h+1-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (9+4*h+1-9) 4 ltac:(clear;lia)). clear - Ag H H0 Lt x;lia.
     * unfold x,lin3xf4_cut.spentOf. rewrite lin3i49_form.ret_cut by lia. rewrite (lin3i41_prices.fields_fee d (xs 0) h ltac:(rewrite El;apply lin3e40_w4.lamT_ge)). reflexivity.
 - rewrite (lin3xt3_lcut.due_odd d _ h q Q). set (x:=thirdDate h+q) in *.
   assert (Sl:lin3i42_link.botOKG (dP d) (FE,3) (lin3w36_row.crossOf d (xs 0) x) /\ lin3i42_link.botG (FE,3) (lin3w36_row.crossOf d (xs 0) x)=(lin3xt3_lcut.dueFront q,3)) by (eapply lin3xy1_due2.slot_x with (m:=S (S x));eauto).
   split.
   + apply (guard2 ka i d W xs h q mm jT K0);try assumption;[exact (conj J1 T1)|eapply lin3xy1_due2.Mk1 with (m:=S (S x));eauto|eapply lin3xy1_due2.fits1 with (m:=S (S x));eauto|exact (proj1 Sl)].
   + unfold lin3i42_link.rowFrontG. rewrite Et. exact (proj2 Sl).
Qed.
Lemma bare_free k i d W xs h m jT : 7<=k -> i<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W xs (8+4*h+3) (5+2*h) -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+3-(thirdDate h+3)/2) -> lin3yb7_ready.dateOK k i (thirdDate h+3) -> S (thirdDate h+3)<=m ->
 (rowPrice d (xs O) (thirdDate h+3)<=AP (dP d))%Z -> (2*rowPrice d (xs O) (thirdDate h+3)<=11*4^Z.of_nat (dP d))%Z -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+3)))%Z ->
 jT+1<=S (thirdDate h+3)/2 /\ (tollL (dP d)<=valueAt d (xs O) (S (thirdDate h+3)) jT)%Z -> (valueAt d (xs O) m 0<=AP (dP d))%Z ->
 forall mg fr,(1<=mg<=mg)%Z -> lin3x12_guard.freeG mg d (xs O) (S (thirdDate h+3)) (S m) (lin3yb1_carry.bareOf d (xs O) (thirdDate h+3) h) (fr,3) (FE,3).
Proof.
 intros K I El Ek Ep R Ra Lu Co Mny Ag Ub J Cap C11 Tl Tw Ze mg fr Mg lo hi Lo Hi. set (x:=thirdDate h+3) in *. assert (J2:S x<S (S x)) by (clear;lia).
 split.
 - apply (guard2 k i d W xs h 3 m jT (5+2*h));try assumption;[clear;lia|eapply lin3yb1_bare.Mk1 with (m:=S (S x));eauto|eapply lin3yb1_bare.fits1 with (m:=S (S x));eauto|eapply lin3yb1_bare.slot_x with (m:=S (S x));eauto].
 - unfold lin3i42_link.rowFrontG. destruct (S m-S x) as [|t] eqn:Et;[clear - Et J;lia|]. reflexivity.
Qed.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Hypothesis K : 9<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Bw : lin3e27_geo.vL (lamT (S i)) (kapT ka (S i)) r=W.
Hypothesis Mp : (0<W)%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (lin3yb7_ready.date_age ka d (S i) u Dh Big). Qed.
Lemma Bg : lin3yb7_ready.dateOK ka (S i) u. Proof. exact Big. Qed.
Lemma u5 : 5<=u. Proof. unfold thirdDate. clear. lia. Qed.
Lemma Au : (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z. Proof. rewrite Ep. exact (lin3yb1_four.room_ap ka i K7). Qed.
Lemma keep_more a b w : keepRow d r w a -> a<=b -> keepRow d r w b.
Proof. intros (A & B) H. exact (conj (Nat.lt_le_trans _ _ _ A H) B). Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) (PeanoNat.Nat.lt_le_incl _ _ K7) y). Qed.
(* A row that has paid. *)

(* A row that has not paid. *)
Hypothesis V8 : (4^Z.of_nat (dP d)<=8*rowPrice d r u)%Z.
Hypothesis Eg : u+2<=D0.
Lemma Next : (tollL (dP d)<=rowPrice d r (S u))%Z /\ exists jT,jT+1<=S u/2 /\ (tollL (dP d)<=valueAt d r (S u) jT)%Z.
Proof. destruct (lin3yb1_paid.next_paidW ka i d r W u K7 (proj1 R) El Ek Ep Bw Mp u5 V8) as (A & _ & B). exact (conj A B). Qed.
Lemma Lt1 : S u<pm. Proof. exact Upm. Qed.
(* One more visit of a row whose guard is the free one. *)
Lemma free_more v f mg fr : (1<=mg)%Z -> lin3x12_guard.freeG mg d r (S u) D0 v (fr,3) (f,3) -> rowGrow d r (S u) D0+4<=lin3e714_train.limit (dP d) -> keepRow d r (S u) pm -> spentMark d r D0 -> fr<>lin3f27_link.FV ->
 lin3xt0_tall.linkAt mg (d,r,S u,S D0,v) (fr,3) (f,3).
Proof.
 intros Mg Fg Wn Kp Sp Nf. pose proof Pl as P0.
 destruct (lin3yb7_ready.date_lean d r ka (S i) (S u) K7 I Ep El Ek P0 Ra (lin3yb7_ready.date_up ka (S i) u (S u) (le_S _ _ (le_n _)) Bg)) as (Cl & _).
 exact (lin3yb1_again.gone_free d r (S u) D0 _ _ mg fr Fg Wn P0 Cl ltac:(pose proof u5 as U5;clear - U5 Eg;lia) (keep_more pm D0 (S u) Kp (proj1 Pm)) Au Sp Nf).
Qed.
Theorem due_kind : forall i0,lin3xt3_lrows.dueKind i0 d r u q -> (q=1 -> lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 rowEnd d r h (S u) pm (lin3xt3_lcut.dueOf d r u) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3xt3_lcut.dueOf d r u) (fun _=>lin3xt3_lcut.dueFront q)).
Proof.
 intros i0 Du Gd. destruct Next as (Tl & Fi).
 pose proof (lin3xy1_one.one_due ka (S i) d W xs h q pm (dP d) (lin3e570_row.rowIn d r) i0 _ K7 (lin3xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg Lt1 Du Gd Tl Fi eq_refl (fun v _=>eq_refl)) as O1.
 pose proof (lin3yb1_again.keep_one _ _ _ _ _ _ _ _ _ O1) as Kp.
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3x12_guard.freeG mg d r (S u) D0 (lin3xt3_lcut.dueOf d r u) (fr,3) (lin3xt3_lcut.dueFront q,3)).
 { intros mg fr Mg. pose proof (due_free ka (S i) d W xs h q (D0-1) i0 mg fr _ K7 (lin3xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Zero (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg;lia). exact F. }
 split;[exact (lin3ya3_rows.end_one d r h (S u) pm _ O1)|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (due_free ka (S i) d W xs h q D0 i0 mg fr _ K7 (lin3xy1_orbit.half2 _ _) I El Ek Ep R Ra Li Co Mny Age Bg ltac:(clear - Eg;lia) Du Tl Fi Sv (conj Mg (Z.le_refl _))).
 - right;right. exact (free_more _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
(* A row that carries. *)
Hypothesis Low : (rowPrice d r u<tollL (dP d))%Z.
Theorem carry_kind : q=3 -> (rowPrice d r u<=AP (dP d))%Z -> (2*rowPrice d r u<=11*4^Z.of_nat (dP d))%Z ->
 (lin3e774_residue.middle (dP d) (rowPrice d r u) -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) (rowPrice d r u))) ->
 (rowPrice d r u<5*4^Z.of_nat (dP d))%Z \/ (forall b c,lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (10+4*h) (5+2*h)) b -> lin3h32_line.massG d W (lin3h32_line.cfL (dlam d) (S (10+4*h)) (5+2*h)) c ->
   (0<=lin3e229_hit.hitY (dP d) b c (rowPrice d r u))%Z -> (8*lin3e229_hit.hitY (dP d) b c (rowPrice d r u)+8<=23*4^Z.of_nat (2*S (dP d)+2))%Z -> lin3e582_route.childReady (2*S (dP d)+2) (lin3e229_hit.hitY (dP d) b c (rowPrice d r u))) ->
 lin3yb1_carry.carryEnd d r h (S u) pm (lin3yb1_carry.bareOf d r u h) /\ keepRow d r (S u) pm /\ linkC false d r (S u) D0 D0 (lin3yb1_carry.bareOf d r u h) (fun _=>FE) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r (S u) D0 (S D0) (lin3yb1_carry.bareOf d r u h) (fun _=>FE)).
Proof.
 intros Q3. pose proof R as R'. pose proof Age as Ag. pose proof Bg as Bg'. pose proof Eg as Eg'. pose proof Lt1 as Lt'. destruct Next as (Tl & jT & Fi). pose proof Low as Lw. pose proof free_more as Fm.
 rewrite Q3 in *. replace ((8+4*h+3)/2) with (5+2*h) in R' by (apply (Nat.div_unique _ 2 _ 1);clear;lia). intros Cp C11 Gd Rd.
 assert (Rdy:lin3e769_ready.slotReady (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h))).
 { destruct Rd as [Rd|Rd].
   - exact (lin3yb1_bare.rdy_five ka (S i) d W xs h (S D0) jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi Rd).
   - apply (lin3yb1_bare.rdy_room ka (S i) d W xs h (S D0) jT K7 I Ep R' Mny Ag ltac:(clear - Eg';lia) C11 Fi). apply Rd.
     + exact (lin3yb1_bare.mass_b ka (S i) d W xs h (S D0) jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi).
     + exact (lin3yb1_bare.mass_c ka (S i) d W xs h (S D0) jT K7 I Ep R' Ag ltac:(clear - Eg';lia) Fi). }
 destruct (lin3yb1_bare.row_carries ka (S i) d W xs h (S D0) jT K7 I El Ep R' Ra Li Co Ag ltac:(clear - Eg';lia) C11 Lw Tl Fi Gd Rdy pm Lt') as (Ce & Kp).
 assert (F0:forall mg fr,(1<=mg)%Z -> lin3x12_guard.freeG mg d r (S (thirdDate h+3)) D0 (lin3yb1_carry.bareOf d r (thirdDate h+3) h) (fr,3) (FE,3)).
 { intros mg fr Mg. pose proof (bare_free ka (S i) d W xs h (D0-1) jT K7 I El Ek Ep R' Ra Li Co Mny Ag Bg' ltac:(clear - Eg';lia) Cp C11 Tl Fi Zero mg fr (conj Mg (Z.le_refl _))) as F.
   replace (S (D0-1)) with D0 in F by (clear - Eg';lia). exact F. }
 split;[exact Ce|]. split;[exact Kp|]. split;[intros mg fr Mg _ _;left;exact (F0 mg fr Mg)|].
 intros Sv mg fr Mg Nf Wn. destruct Sv as [Sv|Sp].
 - left. exact (bare_free ka (S i) d W xs h D0 jT K7 I El Ek Ep R' Ra Li Co Mny Ag Bg' ltac:(clear - Eg';lia) Cp C11 Tl Fi Sv mg fr (conj Mg (Z.le_refl _))).
 - right;right. exact (Fm _ _ mg fr Mg (F0 mg fr Mg) Wn Kp Sp (Nf eq_refl)).
Qed.
End One.
End lin3xy1_cone.

Module lin3xy1_kind.
(* The numbers that decide the kind of each row of the line from its date: prices at the row's own marker (price_ok, Px2, Px) and marker 0 at the last
   date (zero_two, zero_row). *)
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation threshold := lin3e304_many.threshold.
Local Notation lU := lin3yb1_date.lU.
Local Notation lM := lin3yb1_date.lM.
Local Notation sl := lin3yb1_date.sl.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section Kind.
Variables (n m c:nat).
Local Notation ka := (level n).
Local Notation M := (level n-6).
Local Notation U := (lU (level n) m).
Local Notation D := (lM (level n) m).
Local Notation h2x := (lin3yb1_date.h2 (level n) m).
Local Notation q2 := (lin3yb1_date.s2 (level n) m).
Local Notation Hf := (lin3yb1_date.hf (level n) m).
Local Notation qf := (lin3yb1_date.sf (level n) m).
Local Notation d2 := (lin3e41_fin.d3K (level n) 80 80 0).
Local Notation ds := (dscG (level n)).
Local Notation amK := (@lin3h22_values.amountAt true (level n) 0).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR n d2 ds j)).
Local Notation Mj := (Mf h2x Hf).
Hypothesis K : 9<=ka.
Hypothesis Lf : lin3ex6_open.openReady ka.
Hypothesis Lim : forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true ka Q.
Hypothesis Tp : lin3yb1_date.topDatesL ka m.
Hypothesis NT : U 0<m.
Hypothesis CM : c<M.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let K9 : 9<=ka. Proof. clear - K. lia. Qed.
Let EM := lin3yb1_kind.EM n K.
Let low := lin3yb1_kind.low n m K Tp.
Let date_of := lin3yb1_kind.date_of n m c K Tp NT CM.
Let two_dt := lin3yb1_kind.two_dt n m K Tp.
Let row_dt := lin3yb1_kind.row_dt n m K Tp.
Lemma row_mj j : Mj j=D (S j). Proof. exact (lin3yb1_date.row_dead ka m j). Qed.
Let Ch := lin3yb1_kind.Ch n m c K Tp NT CM.
Let base2 := lin3yb1_kind.base2 n m K Lim.
Let front_top := lin3yb1_kind.front_top n m c K Tp NT CM.
Let half := lin3yb1_kind.half n m c K NT CM.
(* One date before the row's date the price at the row's own marker is under the ceiling, at every slot. *)
Lemma price_ok i : i+5<=ka -> (lG ka i (8+4*thirdLength (U i)+sl (U i)) ((8+4*thirdLength (U i)+sl (U i))/2)<16336*threshold ka (S i))%Z.
Proof.
 intro I. destruct (date_of i I) as (E & Q). apply lin3yb1_date.ok_mass. apply (proj2 (proj2 (lin3yb1_date.date_line ka m i))). unfold thirdDate in E. lia.
Qed.
Lemma Px2 : (lG ka 0 (lin3ex6u_y01h_rows.U2 h2x q2) (lin3ex6u_y01h_rows.U2 h2x q2/2)<16336*threshold ka 1)%Z.
Proof. exact (price_ok 0 ltac:(lia)). Qed.
Lemma Px j : j<=M -> (lG ka (S j) (lin3ex6u_y01h_rows.Uf Hf qf j) (lin3ex6u_y01h_rows.Uf Hf qf j/2)<16336*threshold ka (S (S j)))%Z.
Proof. intro J. exact (price_ok (S j) ltac:(lia)). Qed.
Definition Rect := lin3xy1_rect.rects n M m h2x q2 c Hf qf K EM Lf Lim Ch Px2 Px.
Definition Two := lin3xy1_rect.rect_down n M m h2x q2 c Hf qf K EM Lim Ch Px2.
Lemma base_row j : j<=M -> lin3e27_geo.vL (lamT (S (S j))) (kapT ka (S (S j))) (xs j 0)=lin3ex6u_y01h_rows.rowW ka j.
Proof.
 intro J. pose proof (lin3i40_toll.base_mass _ _ _ _ _ (Rect j J)) as B. destruct (lin3xg2_rows.coords n j) as (El & Ek & _). rewrite El,Ek in B. exact B.
Qed.
Lemma val_two u a : a<=u -> valueAt d2 amK u a=lin3yb1_date.lX ka 0 u a.
Proof.
 intro A. destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & _).
 exact (lin3yb1_rect.value_is ka 0 d2 _ u a _ (proj1 Two) El Ek base2 (lin3x12_line.line_two ka K7) A).
Qed.
Lemma zero_two : (valueAt d2 amK m 0<=AP (dP d2))%Z.
Proof.
 destruct (lin3i43_rows.coord2 ka 80 80 0) as (El & Ek & Ep). rewrite Ep. apply (lin3yb1_zero.cap_root ka m _ K7 (Lim (4*m+11) (le_n _))).
 pose proof (lin3i43_cut.mass_at d2 amK m 0 (proj1 Two) ltac:(lia)) as V. rewrite El,Ek,base2 in V. rewrite V. unfold lin3yb1_date.lG. rewrite <-(lin3x12_line.line_two ka K7). ring.
Qed.
Lemma zero_row j : j<=M -> (valueAt (ds j) (xs j 0) (Mj j-1) 0<=AP (dP (ds j)))%Z.
Proof.
 intro J. destruct (lin3xg2_rows.coords n j) as (El & Ek & Ep). rewrite Ep. rewrite row_mj. change (D (S j)) with (thirdLength (U j)).
 set (u:=U j). pose proof (low j ltac:(lia)) as L. fold u in L. set (t:=(u-1)/4).
 assert (T3:3<=t) by (unfold t;apply (Nat.div_le_lower_bound _ 4 3);lia).
 assert (E:thirdLength u-1=t-3) by (unfold lin3e565_tail.thirdLength,t;pose proof (Nat.div_mod_eq (u-1) 4);pose proof (Nat.mod_upper_bound (u-1) 4 ltac:(clear;lia));
   pose proof (Nat.div_mod_eq (u-9) 4);pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(clear;lia));(clear - H H0 H1 H2 K9 L u;lia)).
 rewrite E. assert (Ok:lin3yb1_date.lOk ka j (4*t)=true) by (apply (proj2 (proj2 (lin3yb1_date.date_line ka m j)));fold u;unfold t;pose proof (Nat.mul_div_le (u-1) 4);lia).
 destruct j as [|j'].
 - destruct (lin3i43_rows.coord2 ka 80 80 0) as (El2 & Ek2 & _).
   exact (lin3yb1_kind.zero_dk ka 0 d2 amK _ (ds 0) (xs 0 0) _ t K7 (proj1 Two) El2 Ek2 base2 (lin3x12_line.line_two ka K7) (proj1 (Rect 0 J)) El Ek (base_row 0 J) (lin3xg2_rows.row_mass n K 0) T3 Ok).
 - destruct (lin3xg2_rows.coords n j') as (El1 & Ek1 & _).
   exact (lin3yb1_kind.zero_dk ka (S j') (ds j') (xs j' 0) _ (ds (S j')) (xs (S j') 0) _ t K7 (proj1 (Rect j' ltac:(lia))) El1 Ek1 (base_row j' ltac:(lia)) (lin3xg2_rows.row_mass n K j')
     (proj1 (Rect (S j') J)) El Ek (base_row (S j') J) (lin3xg2_rows.row_mass n K (S j')) T3 Ok).
Qed.
End Kind.
End lin3xy1_kind.

Module lin3xy2_tape.
(* The line's rows with leaning rows among them, tape side (register and word only; no level, no price, no reading). A leaning row is not a rowD: it goes
   on from date S u with a rear Z that is not a slot. item = an ordinary row with an optional rear; None = the row as it is.
   endM : a row under its own deadline, any kind. turn_end : any visit at the row's date that leaves a kept rear Z gives endM (lean, strip and train
   visits are such turns). visited_keepM : one visit more. rows_consM : a passing row below any items. *)
Import lin3r_rules lin3e41_tow lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e565_seed lin3e570_row lin3e659_bound lin3e664_solid
 lin3e664_prefix lin3e695_drop lin3e716_iter lin3e716_turn lin3e716_rear lin3e318_three lin3i36_visit lin3i38_kept lin3b2_rle lin3e34_tr lin3e551_read
 lin3e594_prefix lin3e570_quiet lin3e695_turn lin3e695_edge lin3e664_head.
Local Notation rowD := lin3f27_fold.rowD.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowFund := lin3e570_row.rowFund.
Local Notation tapeMap := (list run -> list run).
Definition item : Type := (rowD * option tapeMap)%type.
(* the first date after the row's own turn, and what stands behind its gaps *)
Definition fromM (u:nat) (o:option tapeMap) : nat := match o with None => u | Some _ => S u end.
Definition slotM (d:ldat) (v:fields) (o:option tapeMap) : tapeMap := match o with None => slotRuns (dP d) v | Some Z => Z end.
Definition runM (d:ldat) (r:Z) (u m:nat) (v:fields) (o:option tapeMap) (T:list run) : list run := afterPasses d r (fromM u o) (u/2) m (slotM d v o T).
Definition itemRuns (w:item) : tapeMap := match w with ((d,r,u,m,v),o) => runM d r u m v o end.
Fixpoint mRuns (L:list item) (T:list run) : list run := match L with [] => T | w::L' => itemRuns w (mRuns L' T) end.
Definition mBump (L:list item) : list item := match L with [] => [] | ((d,r,u,m,v),o)::L' => ((d,r,u,S m,v),o)::L' end.
Definition plain (ws:list rowD) : list item := map (fun w=>(w,None)) ws.
Lemma runs_plain ws T : mRuns (plain ws) T=lin3f27_fold.rowsRuns ws T.
Proof. induction ws as [|[[[[d r] u] m] v] ws IH];[reflexivity|]. cbn [plain map mRuns lin3f27_fold.rowsRuns]. fold (plain ws). rewrite IH. reflexivity. Qed.
Lemma runs_app L L' T : mRuns (L++L') T=mRuns L (mRuns L' T).
Proof. induction L as [|w L IH];[reflexivity|]. cbn [app mRuns]. rewrite IH. reflexivity. Qed.
(* One row. *)
Definition keepM (d:ldat) (r:Z) (u m:nat) (o:option tapeMap) : Prop :=
 fromM u o<m /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (fromM u o+a) (savedCount d r (fromM u o) (u/2) a)).
Definition endM (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o (runsZ (Pnx (dP d)) t R))) /\ keepM d r u m o.
Definition passM (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := forall A R t c,
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h1 t c ->
 exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ (dP d) post T=runM d r u m v o (runsZ (Pnx (dP d)) t R).
Lemma end_plain d r h1 u m v : lin3ya3_rows.rowEnd d r h1 u m v -> endM d r h1 u m v None.
Proof.
 intros E A R t c V O. destruct (E A R t c V O) as (T & post & dst & Run & End & Kp & (Hu & Vi & Ra & Li) & Next). exists T,post,dst.
 split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. exact (conj Hu (conj Vi (conj Ra (conj Li Next)))).
Qed.
Lemma kept_runM d r u m v o T post X : fromM u o<m ->
 kept d r m (wideMarker d r (m-1)) T post (rearAfter d r (fromM u o) (u/2) (m-fromM u o) (slotM d v o X)) -> runsZ (dP d) post T=runM d r u m v o X.
Proof.
 intros Hu Kp. pose proof (proj2 Kp) as W. rewrite W. unfold runM,lin3e766_roll.afterPasses.
 assert (Sv:savedCount d r (fromM u o) (u/2) (m-fromM u o)=wideMarker d r (m-1)).
 { destruct (m-fromM u o) as [|j] eqn:Ej;[exfalso;clear - Ej Hu;lia|]. cbn [savedCount]. f_equal. clear - Ej Hu. lia. }
 rewrite Sv. reflexivity.
Qed.
Theorem end_passM d r h1 u m v o : endM d r h1 u m v o -> passM d r h1 u m v o.
Proof.
 intros E A R t c V O. destruct (E A R t c V O) as (T & post & dst & Run & End & Kp & (Hu & _)). exists T,post,dst.
 split;[exact (progress_evstep _ _ _ Run)|]. split;[exact End|]. exact (kept_runM d r u m v o T post _ Hu Kp).
Qed.
Lemma pass_plain d r h1 u m v : lin3xg2_row.rowPass d r h1 u m v -> passM d r h1 u m v None.
Proof. exact (fun H=>H). Qed.
(* Any turn at the date u = third h1 + q that leaves a kept rear is a row end *)
Definition turnsTo (d:ldat) (r:Z) (u:nat) (Z0:tapeMap) : Prop := forall T z j G a b,
 lin3e729_caller.returnedRow d r u z [] -> lin3e729_caller.returnFields d r u=(j,G,a,b) ->
 exists w Y,lin3e672_lean.walks (dP d) (rowIn d r u) [(passGaps d r u (u/2)++[G],a,b)] T w Y /\ kept d r (S u) (u/2) Y w (Z0 T).
Theorem turn_end d r h1 q m v Z0 : let u:=thirdDate h1+q in
 q<=3 -> (forall x,thirdDate h1<=x<u -> rowFund d r x) -> keepM d r u m (Some Z0) -> turnsTo d r u Z0 -> endM d r h1 u m v (Some Z0).
Proof.
 intros u Hq Fu Kp Turn A R t c V O. pose proof Kp as (Hm & Vi & Ra & Li & Next). cbn [fromM] in Hm,Next. pose proof V as (F & Flat & Walk).
 pose proof (flexible_over A d r F R h1 t c (runsZ (Pnx (dP d)) t R) [] O eq_refl) as (z & Ov & Start).
 set (R1:=runsZ (Pnx (dP d)) t R) in *. destruct Ov as (Pz & Ez & Et).
 destruct (risesK d r (thirdDate h1) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw). fold u in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R1 u w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|]. unfold u. rewrite Nat.add_0_r. exact Start.
   - destruct (Flat R1 (thirdDate h1) z c (S q) false 0 w ltac:(fold u;clear - Hm;lia) ltac:(clear;lia) Start Act) as (c1 & Run & Nx).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Nx]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (Vis:visible w=lin3e729_caller.returnFields d r u) by (unfold u;rewrite (lin3i49_form.ret_cut d r h1 q ltac:(clear - Hq;lia));exact Vw).
 rewrite Et in Tw. pose proof (lin3e732_parent.clock_keep d r u w R1 Pw) as Old. rewrite Vis,Tw in Old. change (runsZ (Pnx (dP d)) [] R1) with R1 in Old.
 assert (Rt:lin3e729_caller.returnedRow d r u w []) by exact (conj Pw (conj Vis Tw)).
 destruct (lin3e729_caller.returnFields d r u) as [[[j G] a] b] eqn:EF.
 destruct (Turn R1 w j G a b Rt EF) as (w2 & Y & Act2 & Kp2).
 assert (Eq:runsZ (dP d) w R1=runsZ (dP d) [(passGaps d r u (u/2)++[G],a,b)] R1).
 { rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ (Nat.lt_le_incl _ _ Hm) (F _ _ _ _ _ _ Start1 Eq) Act2) as (c2 & Run2 & Start2).
 remember (m-S u-1) as s eqn:Es. assert (Em:m=S u+S s) by (clear - Es Hm;lia). clear Es. subst m.
 destruct (run_keptP A d r (S u) (u/2) Y w2 c2 _ (S u+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & K3).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|]. split;[|exact Kp].
 cbn [fromM slotM]. replace (S u+S s-1) with (S u+s) by (clear;lia). replace (S u+S s-S u) with (S s) by (clear;lia). exact K3.
Qed.
(* One visit more. *)
Local Transparent lin3e716_iter.rearAfter lin3e716_iter.savedCount.
Theorem visited_keepM d r u M v o U : keepM d r u M o ->
 exists w T,lin3e672_lean.walks (dP d) (rowIn d r M) [] (runM d r u M v o U) w T /\ runsZ (dP d) w T=runM d r u (S M) v o U.
Proof.
 intros (J & V & A & Ln & Ready). unfold runM. set (B:=slotM d v o U). set (x:=fromM u o) in *. set (y:=u/2) in *.
 destruct (M-x) as [|a] eqn:Ea;[lia|]. assert (EM:x+a=M-1) by lia.
 destruct (Ready (S a)) as (Mle & Fits & Fc & Digit & Permit).
 replace (x+S a) with M in Mle,Fits,Fc,Digit,Permit by lia. set (h:=savedCount d r x y (S a)) in *.
 assert (Eh:h=wideMarker d r (M-1)) by (unfold h;cbn [savedCount];rewrite EM;reflexivity).
 set (Q:=rearAfter d r x y (S a) B) in *.
 assert (OutE:afterPasses d r x y M B=lin3e20_zone.trailRuns (passGaps d r M h) Q) by (unfold lin3e766_roll.afterPasses;rewrite Ea;reflexivity).
 assert (I:intact d r M h) by (rewrite Eh;pose proof (proj1 (proj2 (usable d r (M-1) V))) as Us;replace (S (M-1)) with M in Us by lia;exact Us).
 assert (Old:kept d r M h Q [(passGaps d r M h,None,None)] Q) by (split;[exact I|];cbn [runsZ runsA runsB];reflexivity).
 destruct (turn_kept _ _ _ _ _ _ _ V A Ln Permit Old Mle Fits Fc Digit) as (Y & pre & T1 & post & Eq & Act & Out).
 exists post,T1. split.
 - refine (lin3v09_root.walk_tail (dP d) _ [] _ pre Y post T1 _ Act). rewrite <-Eq,OutE. cbn [runsZ runsA runsB]. reflexivity.
 - rewrite (proj2 Out). unfold lin3e766_roll.afterPasses. replace (S M-x) with (S (S a)) by lia. cbn [savedCount rearAfter].
   replace (x+S a) with M by lia. fold h Q. reflexivity.
Qed.
(* Lists of rows. *)
Definition rowsPassM (P:nat) (g:nat->Z) (l:list (ldat*Z)) (h m mA:nat) (L:list item) : Prop := forall A R t c,
 visitsV P g mA A -> stackV A l R h t c -> exists T post dst,c -[tm]->* dst /\ A T m post dst /\ runsZ P post T=mRuns L (runsZ (topP P l) t R).
Theorem rows_nilM P g h mA : rowsPassM P g [] h h mA [].
Proof. intros A R t c _ S0. exists R,t,c. split;[constructor|]. split;[exact S0|reflexivity]. Qed.
Theorem rows_consM P g d r l h h1 u m mA v o L :
 P=dP d -> (forall x,x<mA -> g x=rowIn d r x) -> lin3xg2_row.rowGate d r h1 -> thirdDate h1<=m -> m<=mA ->
 passM d r h1 u m v o -> rowsPassM (Pnx (dP d)) (childClock d r) l h h1 h1 L -> rowsPassM P g ((d,r)::l) h m mA (((d,r,u,m,v),o)::L).
Proof.
 intros -> Eg [Rg Pay] Hu Hm RP Up A R t c V S0. cbn [stackV] in S0. pose proof (visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg (Nat.le_trans _ _ _ Hu Hm) Pay V1) as V2.
 destruct (Up _ _ _ _ V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (RP A T1 post1 c1 (visits_less _ _ _ _ _ Hm V1) O1) as (T & post & dst & Run2 & End & W).
 exists T,post,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact End|]. cbn [mRuns itemRuns topP]. rewrite <-W1. exact W.
Qed.
(* the word above a carrying row: the head visited once more *)
Definition liftM (b:bool) (L:list item) : list item := if b then mBump L else L.
Definition endBM (b:bool) (d:ldat) (r:Z) (h1 u m:nat) (v:fields) (o:option tapeMap) : Prop := if b then lin3yb1_carry.carryEnd d r h1 u m v /\ o=None else endM d r h1 u m v o.
End lin3xy2_tape.

Module lin3yb1_spare.
(* A paid line row visited once more with marker 0 gone, no markers to spare asked.
   gone_paid6 : for any marker bound K0 of the rectangle with 7+4h+q <= 2 K0. paid_kind6 : the row's end, keep and link, its raised link from "marker 0
   at the deadline saved or spent" alone. *)
Module Gone.
Import lin3e20_zone lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3e695_drop lin3e716_iter lin3e318_three
 lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FV := lin3f27_link.FV.
Local Notation linkAt := lin3xt0_tall.linkAt.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Opaque valueAt wideMarker.
Theorem gone_paid6 k i (d:ldat) W (x:nat->Z) h q h1 mg fr K0 : 7+4*h+q<=2*K0 -> 7<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W x (8+4*h+q) K0 ->
 i<=k -> q<=3 -> rapid d -> linedUp d -> lin3e579_class.compatible d -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> (tollL (dP d)<=rowPrice d (x 0%nat) (thirdDate h+q))%Z -> 5<=h1 ->
 keepRow d (x 0%nat) (thirdDate h+q) h1 -> (valueAt d (x 0%nat) (h1-1)%nat 0%nat<=AP (dP d))%Z -> lin3yb7_ready.dateOK k i (thirdDate h+q) -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d (x 0%nat) h1 ->
 fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,x 0%nat,thirdDate h+q,S h1,lin3i38_kept.cutFields d (x 0%nat) h q) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros HK0 Hk El Ek Ep R HI Q Ra Lu Co Age Tl H5 Kp Pos Ub Au Sp Nf R0 R1. pose proof (proj1 Kp) as UM. set (u:=thirdDate h+q) in *. set (r:=x 0%nat) in *.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,((dlam d*y+dkap d) mod 4=3)%Z) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ Hk) y)).
 assert (HK:(u/2<=S K0)%nat).
 { unfold u,lin3e565_seed.thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 pose proof (lin3i37_row.rect_viable d W x _ _ R) as V. assert (Pl:plainRow d r) by exact (conj V (conj P4 Rs)).
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) ltac:(unfold u,lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 destruct (lin3yb7_ready.date_lean d r k i u Hk HI Ep El Ek Pl Ra Ub) as (Cl & HA & HB & HC).
 pose proof (lin3e38_lvl.regPL k (S i) ltac:(lia)) as Rz. rewrite <-Ep in Rz.
 assert (Big:976<=dP d) by exact (proj1 Rz). assert (P1:128<=dP d) by (clear -Big;lia).
 pose proof (lin3h78_wide.toll_form _ Rz) as Tf. pose proof (lin3h78_wide.ap_form _ Rz) as Af. pose proof (lin3w11_rows.size_pow _ (proj1 Rz)) as S0.
 assert (T0:(0<=tollL (dP d))%Z) by lia. assert (Ap:(AP (dP d)<rowPrice d r u)%Z) by lia.
 destruct (lin3e663_drift.reached_bar d r u (u/2) (le_n _) Ap) as (Fo & _).
 pose proof (lin3e716_turn.digits_from d r i u V El Mk Fo h1 ltac:(clear -UM;lia)) as Dg.
 assert (T1:1<wideMarker d r (h1-1)).
 { destruct Sp as (_ & _ & A0 & A1). apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h1-1) 2 2);(clear - H5;lia)|(clear - Pos r;lia)|(clear - A1 Af Big S0 r;lia)]. }
 pose proof (lin3xt0_tall.tall_layers d r i u h1 Pl El Ra Lu Mk Tl Pf ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM Pos) as Gd.
 pose proof (lin3xt0_tall.last_tall d r u h1 Pl ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM) as La. pose proof (lin3xt0_tall.saved_tall d r u h1 ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM) as St.
 assert (Et:exists a,h1-u=S a) by (exists (h1-u-1);(clear - UM u;lia)). destruct Et as (a & Et). rewrite Et in Gd,La,St. assert (Em:u+S a=h1) by (clear -Et UM;lia).
 pose proof (lin3xy1_row.front_cut k i d W x h q K0 Hk El Ek Ep R HK0 h1 (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. fold u r in Fr. replace (h1-u)%nat with (S a) in Fr by (symmetry;exact Et). cbn [lin3i42_link.midG] in Fr.
 exact (lin3xy0_link.tall_gone_link d r u h1 a _ mg fr _ R0 R1 Big Pl (conj P1 (conj Lu (conj HA (conj HB HC)))) Cl Dg Em Gd La ltac:(rewrite St;exact T1) T0 Sp (lin3xy1_row.slot_any k i d W x h q K0 Hk El Ek Ep R HK0 Q) Fr Nf).
Qed.
End Gone.
Import Gone Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3ex6u_y01h_free lin3e35_kap.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation linkC := lin3yb1_crows.linkC.
Local Notation keepRow := lin3yb1_again.keepRow.
Local Notation rowEnd := lin3ya3_rows.rowEnd.
Local Opaque lin3e227_relay.balanceAt lin3h22_values.amountAt.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Hypothesis K : 9<=ka.
Hypothesis I : S i<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma Age : S (dh d)<=lin3e579_speed.speed (S i)*(u-u/2). Proof. exact (lin3yb7_ready.date_age ka d (S i) u Dh Big). Qed.
Lemma Bg : lin3yb7_ready.dateOK ka (S i) u. Proof. exact Big. Qed.
Lemma u5 : 5<=u. Proof. unfold thirdDate. clear. lia. Qed.
Lemma Au : (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z. Proof. rewrite Ep. exact (lin3yb1_four.room_ap ka i K7). Qed.
Lemma keep_more a b w : keepRow d r w a -> a<=b -> keepRow d r w b.
Proof. intros (A & B) H. exact (conj (Nat.lt_le_trans _ _ _ A H) B). Qed.
Lemma Pl : lin3e725_tag.plainRow d r.
Proof. split;[exact (lin3i37_row.rect_viable _ _ _ _ _ R)|]. split;[rewrite Ep;apply lin3i43_rows.pl_mod|]. intro y. rewrite El,Ek. exact (lin3e735_plain.tier_residue ka (S i) (PeanoNat.Nat.lt_le_incl _ _ K7) y). Qed.
Lemma rok1 mg : (1<=mg)%Z -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1). Proof. unfold lin3f10_guard.rOK. lia. Qed.
(* Paid *)
Theorem paid_kind6 : (tollL (dP d)<=rowPrice d r u)%Z ->
 rowEnd d r h u pm (cutFields d r h q) /\ keepRow d r u pm /\ linkC false d r u D0 D0 (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q) /\
 ((valueAt d r D0 0<=AP (dP d))%Z \/ spentMark d r D0 -> linkC true d r u D0 (S D0) (cutFields d r h q) (fun _=>lin3x12_guard.cutFront q)).
Proof.
 intro Tl. pose proof (lin3xy1_one.fit_rect d r W xs h q _ R (lin3xy1_orbit.half2 _ _) eq_refl (S i) pm Q El Ra Li Co Age Tl Upm) as Ft. pose proof (lin3yb1_again.keep_cut d r (S i) h q pm Ft) as Kp.
 split;[exact (lin3ya3_rows.end_cut d r (S i) h q pm Ft)|]. split;[exact Kp|]. split.
 - intros mg fr Mg _ _. right;right. destruct (rok1 mg Mg) as (R0 & R1).
   exact (lin3xy1_row.line_tall ka (S i) d W xs h q _ K7 El Ek Ep R (lin3xy1_orbit.half2 _ _) D0 mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) Zero Bg R0 R1).
 - intros Sv mg fr Mg Nf _. right;right. destruct (rok1 mg Mg) as (R0 & R1). destruct Sv as [Sv|Sp].
   + refine (lin3xy1_row.line_tall ka (S i) d W xs h q _ K7 El Ek Ep R (lin3xy1_orbit.half2 _ _) (S D0) mg fr I Q Ra Li Co Age Tl ltac:(clear - Upm Pm;lia) _ Bg R0 R1).
     replace (S D0-1) with D0 by (clear;lia). exact Sv.
   + refine (gone_paid6 ka (S i) d W xs h q D0 mg fr _ (lin3xy1_orbit.half2 _ _) K7 El Ek Ep R I Q Ra Li Co Age Tl ltac:(pose proof u5 as U5;clear - U5 Upm Pm;lia) (keep_more pm D0 u Kp (proj1 Pm)) Zero Bg Au Sp (Nf eq_refl) R0 R1).
Qed.
End One.
End lin3yb1_spare.

Module lin3xz5_price.
(* The prices of the line's rows, 2-adically and against the toll. Row i of level k, i + 5 <= k; its deck has the size, factor and shift of rD k i, only
   its start differs (massR k i / 16336).
   date_far : k + i + 11 <= 2^(i+1) (u - u/2) at u = lU k m i, every row, from 49 <= lU k m (k-5) alone (the premise of lin3xz3_adic.row_adicAt2). The
   plain 2 (k + i + 11) <= u fails at the tied rows of the top (date 49 at i = k-5, k >= 10).
   deck_far, deck_under : on any deck with those three, any start, any date far enough: 8 LpN f < |toll - price|, so price < toll gives price + 8 LpN f
   <= toll; f = lin3xz4_num.fr k i = 8 (k + i) + 80.
   line_floor : lin3xx3_fit.floorOK for the line's size. *)
Import lin3e41_tow lin3e20_zone.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation LpN := lin3b1_jump.LpN.
Local Notation lU := lin3yb1_date.lU.
Local Notation lSz := lin3yb1_date.lSz.
Local Notation fr := lin3xz4_num.fr.
Local Notation rowPrice := lin3e570_row.rowPrice.
Definition farAt (k i u:nat) : Prop := (Z.of_nat k+Z.of_nat i+11<=2^Z.of_nat (S i)*Z.of_nat (u-u/2))%Z.
Theorem date_far k m i : 7<=k -> i+5<=k -> 49<=lU k m (k-5) -> farAt k i (lU k m i).
Proof.
 intros K I T. pose proof (lin3yb1_date.low_top k m T i I) as F. pose proof (lin3xy9_clock.Fl_four (k-5-i)) as Fo. set (u:=lU k m i) in *. unfold farAt.
 assert (D1:23*4^(k-5-i)<=u-u/2) by (pose proof (Nat.pow_nonzero 4 (k-5-i) ltac:(discriminate));pose proof (Nat.div_mod_eq u 2);lia).
 set (a:=k-5-i) in *.
 assert (G:(Z.of_nat k+Z.of_nat i+11<=2^Z.of_nat (S i)*(23*Z.of_nat (4^a)))%Z).
 { assert (E1:(Z.of_nat i+1<=2^Z.of_nat i)%Z) by (pose proof (Z.pow_gt_lin_r 2 (Z.of_nat i) ltac:(lia) ltac:(lia));lia).
   assert (E2:a+1<=4^a) by (pose proof (Nat.pow_gt_lin_r 4 a ltac:(lia));lia). assert (Ek:k=a+5+i) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. assert (E3:(1*Z.of_nat (4^a)<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (E4:(2^Z.of_nat i*1<=2^Z.of_nat i*Z.of_nat (4^a))%Z) by (apply Z.mul_le_mono_nonneg_l;lia). lia. }
 assert (Tj:(0<=2^Z.of_nat (S i))%Z) by (apply Z.pow_nonneg;lia). eapply Z.le_trans;[exact G|]. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Theorem line_floor k i : 7<=k -> i+5<=k -> lin3xx3_fit.floorOK (lSz k i) (fr k i).
Proof. intros K I. pose proof (lin3xz4_num.row_floor k i (PeanoNat.Nat.lt_le_incl _ _ K) I) as H. rewrite (lin3xu0_row.row_size k i (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) in H. exact H. Qed.
Section Deck.
Variables (k i:nat) (d:ldat) (r:Z) (u:nat).
Hypothesis K : 7<=k.
Hypothesis I : i+5<=k.
Hypothesis Ld : LvD d.
Hypothesis El : dlam d=lin3e39_inst.lamT (S i).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S i).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S i)).
Hypothesis Far : farAt k i u.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation a0 := (Z.of_nat k+Z.of_nat i+11)%Z.
Local Notation Ww := (lin3xy4_adic.Wd k (S i)).
Theorem deck_far : (8*Z.of_N (LpN (fr k i))<Z.abs (tollL P-y))%Z.
Proof.
 pose proof (lin3xy4_adic.wd_cone k (PeanoNat.Nat.lt_le_incl _ _ K) (S i)) as C. rewrite <-Ep in C. destruct C as ((w & W0 & Ew) & W1 & W2 & P0).
 pose proof (lin3xz4_num.room_pk k i (PeanoNat.Nat.lt_le_incl _ _ K) I) as R. pose proof (lin3xz4_num.row_big k i (PeanoNat.Nat.lt_le_incl _ _ K) I) as RB. rewrite (lin3xu0_row.row_size k i (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)),<-Ep in RB.
 assert (Dy:(2^(16*a0) | y-lin3e39_inst.cT k (S i))%Z).
 { pose proof (Nat.Div0.mul_div_le u 2) as H2. unfold farAt in Far. refine (lin3xz0_cell.row_adic k i d r u (u/2) a0 (16*a0) (PeanoNat.Nat.lt_le_incl _ _ K) Ld El Ek _ _ R _);lia. }
 pose proof (lin3xy4_adic.wd_fix k (16*a0) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Fx0.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 specialize (Fx0 ltac:(lia) (S i)).
 pose proof (lin3h78_wide.toll_form (lin3e38_lvl.PL k (S (S i))) (lin3e38_lvl.regPL k (S (S i)) ltac:(lia))) as T. rewrite <-Ep in T.
 assert (Vx:(2^(16*a0) | 4^Z.of_nat P)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
 set (z:=(3*(tollL P-y)-(Ww-9*Z.of_nat P-20))%Z).
 assert (Dz:(2^(16*a0) | z)%Z).
 { replace z with (32*4^Z.of_nat P-3*(y-lin3e39_inst.cT k (S i))-(3*lin3e39_inst.cT k (S i)+Ww))%Z by (unfold z;lia).
   apply Z.divide_sub_r;[apply Z.divide_sub_r;[apply Z.divide_mul_r,Vx|apply Z.divide_mul_r,Dy]|exact Fx0]. }
 assert (Nz:z<>0%Z) by (unfold z;lia).
 pose proof (lin3xz4_num.div_gap (2^(16*a0)) z ltac:(apply Z.pow_pos_nonneg;(clear - Dy Dz Fx0 K Vx z;lia)) Dz Nz) as G.
 pose proof (lin3e17_law.LpN_Z (fr k i)) as Lh. rewrite lin3xx0_root.pow4_two in Lh by lia.
 pose proof (lin3xy4_adic.size_top k (S (S i)) ltac:(lia)) as Tp. rewrite <-Ep in Tp. set (p:=Z.of_nat P) in *.
 set (e:=(Z.of_nat k+Z.of_nat i)%Z) in *.
 assert (E1:(2^(16*(e+11))=2^14*2^(16*e+162))%Z) by (rewrite <-Z.pow_add_r by (clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia);f_equal;unfold e;(clear - Dy Dz Fx0 Vx e p z;lia)).
 assert (E2:(2^(2*Z.of_nat (S (fr k i)))=2^(16*e+162))%Z) by (f_equal;unfold e,lin3xz4_num.fr;lia).
 assert (P2:(p*p<=2^(16*e+162))%Z).
 { transitivity (2^(2*(Z.of_nat k+Z.of_nat (S (S i)))+4)*2^(2*(Z.of_nat k+Z.of_nat (S (S i)))+4))%Z;[apply Z.mul_le_mono_nonneg;(clear - Dy Dz Fx0 P0 Tp Vx e p z;lia)|].
   rewrite <-Z.pow_add_r by (clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia). apply Z.pow_le_mono_r;unfold e;(clear - Dy Dz Fx0 K Nz P0 Vx e p z;lia). }
 rewrite E1 in G. rewrite E2 in Lh. change (2^14)%Z with 16384%Z in G. unfold z in G. revert G Lh P2 W1 W2 P0. generalize (2^(16*e+162))%Z (p*p)%Z. clear. intros. lia.
Qed.
Corollary deck_under : (y<tollL P)%Z -> (y+8*Z.of_N (LpN (fr k i))<=tollL P)%Z.
Proof. intro L. pose proof deck_far. lia. Qed.
End Deck.
End lin3xz5_price.
