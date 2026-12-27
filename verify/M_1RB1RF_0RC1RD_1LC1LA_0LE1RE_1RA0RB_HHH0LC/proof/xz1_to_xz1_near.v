(* 5 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget
 e26_to_e485_digits e27_to_e38_up e27_to_xv8_fall e305_to_e311_small e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law
 e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join
 e522_to_e566_weight e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e697_to_h22_four
 e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly e736_to_x05_slot
 e741_to_v11_wordall e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall e83_to_e89_tokj ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core
 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid exw_to_xz3_num f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot
 i03_to_zf0_contact i12_to_w12_guards v18_to_xf4_cut w22_to_xh1_guard x11_to_xv9_layers x11_to_xx1_num x48_to_xw8b_two xd0_to_zg_restnum
 xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xv9_to_xw4b_read xw2_to_xw2_room xx3_to_xz3_train xx3_to_xz4_read
 xy4_adic_to_rest xy4_to_xz4_num xy4_to_ze1_read xy6_to_ze2_read xz0_to_ze2_plain xz1_saved_to_strip xz1_to_xz1_band xz1_to_xz4_law xz1_to_zg_row
 xz6_num_to_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xz6_cell.
(* The collision cell one before its last date.  Any row (d,r), date x = 0 mod 4, last date S x, 399.9 X < 15 A <= 472 X.
     edgeCell d r x i : the premises: sizes, readyRow d r i x (S x), the price band, windowed, the missed dates, clearOK.  No date bound but 12 <= x.
     apart d r x      : the one number premise: the rest of the fee is in neither thin set (KE side lin3xw8b_num.thin7, K1 side lin3xz6_num.thinG);
     cell_apart       : apart from the ladder's sizes dlam = lamT (S j), dkap = kapT k (S j), dP = PL k (S (S j)) and k + j + 6 <= 2^(j+1) (S t - S t / 2), t the date of the fee (lin3xz0_cell.row_adic);
     cell_visit1      : the visit.   The walks over the slot: lin3xz1_near.near_walk. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Definition cell1 d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ x mod 4=0 /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\
 (x mod 2=0 /\ (y<=AP P)%Z /\ (lin3xu2_core.onStrip P 0 y /\ x mod 4=0) /\ 2<=dh d /\ dh d+0<P /\ 0<=P/2 /\ lin3xu2_seed.windowed P (dh d) y) /\
 (y<tollL P)%Z /\ (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition edgeCell d r (x i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ x mod 4=0 /\ (dM d<y)%Z /\
 (3999*X<150*(12*Z.of_nat P+16+4*y))%Z /\ (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z /\ 2<=dh d /\ dh d<P /\ lin3xu2_seed.windowed P (dh d) y /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Lemma cell_one d r x i : edgeCell d r x i -> cell1 d r x i.
Proof.
 intros (RA & Pl & Kp & Rd & X12 & M4 & Q & Lo & Hi & H2 & H3 & W & Ea & Cl). pose proof (proj1 RA) as Rg. pose proof (proj1 Rg) as Big. pose proof (lin3w11_rows.size_pow _ Big) as Sp.
 pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3h78_wide.toll_form _ Rg) as Tl. unfold cell1. cbv zeta.
 split;[exact RA|]. split;[exact Pl|]. split;[exact Kp|]. split;[exact Rd|]. split;[exact M4|]. split;[exact X12|]. split;[exact Q|]. split;[lia|]. split;[lia|]. split.
 - split;[pose proof (Nat.div_mod_eq x 4);replace x with (2*(x/4)*2) by lia;apply Nat.Div0.mod_mul|]. split;[lia|]. split;[split;[|exact M4]|].
   + assert (E1:(lin3e774_residue.scale (dP d)=4*lin3e774_residue.scale (dP d-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
     unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart,lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. rewrite !lin3e774_residue.scaleS. replace (S (dP d-1)) with (dP d) by lia.
     change (4^Z.of_nat (dP d))%Z with (lin3e774_residue.scale (dP d)) in *. lia.
   + split;[exact H2|]. split;[lia|]. split;[lia|exact W].
 - split;[lia|]. split;[exact Ea|exact Cl].
Qed.
Section Cell.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : cell1 d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Lemma even : lin3xw4_even.evenRow d r x i.
Proof.
 destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & _ & A12 & _).
 assert (Y0:(0<=y)%Z) by (cbv zeta in A8;lia).
 exact (conj A1 (conj A2 (conj A3 (conj (fun _=>A4 ltac:(lia)) (conj A6 (conj A7 (conj Y0 (conj A9 (conj (proj1 A10) A12))))))))).
Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof. exact (lin3xw4_even.old_intact d r x i even). Qed.
Lemma strip : lin3xy4_cell.stripRow d y x.
Proof. destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & A & _). exact A. Qed.
Lemma low_slot : exists e a b,lin3xt9_core.ddSlot P y e a b.
Proof. exact (lin3xy4_cell.low_even d r x i even strip). Qed.
Lemma row_mod : (y mod 4=3)%Z.
Proof. exact (lin3xw4_even.row_mod d r x i even). Qed.
(* the slot at date t + 3 : the fee, the older word, and that the visit is paid *)
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)).
Local Notation fee := (lin3e271_full.train_cost P (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t)))).
Theorem slot_cell : x=t+3 -> exists j gf,lin3e729_caller.returnFields d r x=(j,lin3e525_tick.sixGap P,Some fee,Some gf) /\ lin3e776_enough.enoughSlot P fee /\ lin3e723_intro.priceB P gf /\ lin3e723_intro.residueB P gf=3.
Proof. exact (lin3xw4_even.fee_third d r x i even). Qed.
End Cell.
Definition apart d r (x:nat) : Prop := let P:=dP d in let t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x) in
 let g1:=lin3xy4_rest.restForm P (lin3e570_row.rowPrice d r x) (lin3e570_row.rowPrice d r (S t)) (lin3e570_row.rowPrice d r (S (S t))) in
 ~lin3xw8b_num.thin7 P (Z.to_N g1) /\ ~lin3xz6_num.thinG P (Z.to_N g1).
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Hypothesis H : cell1 d r u i.
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
Lemma phase_c : u=t+3.
Proof. pose proof H as (_ & _ & _ & _ & M4 & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma early_at a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact (E a). Qed.
Lemma u_far : 12<=u. Proof. pose proof H as (_ & _ & _ & _ & _ & U & _). exact U. Qed.
Lemma Y0 : (0<=y)%Z. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & A & _). lia. Qed.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma rest_at : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof. exact (lin3xy4_cell.rest_even d r u i (even d r u i H) phase_c Lo Hi). Qed.
Hypothesis Apart : apart d r u.
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Lemma cell_pick : lin3xw8b_num.room7 P (Z.to_N g1) 1 \/ lin3xw8b_num.rung_takes P (Z.to_N g1).
Proof. exact (lin3xy4_cell.pick_even d r u i (even d r u i H) (strip d r u i H) phase_c Lo Hi (proj1 Apart)). Qed.
Lemma cell_pick1 : lin3xz6_num.roomG P (Z.to_N g1) 1 \/ lin3xz6_num.rungG_takes P (Z.to_N g1).
Proof.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof phase_c. pose proof (early_at (S t) ltac:(lia)) as Yb. pose proof (early_at (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3e724_tok.gold P _ _ RA D4 Yb Zb) as (_ & Fr). pose proof (lin3e722_place.good_fee P _ _ RA D4 Yb Zb) as (Fu & _). change (Z.to_N _) with fee in Fu. change (lin3e271_full.train_cost P _ _) with fee in Fr.
  pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by lia. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. pose proof (lin3xy4_cell.need_at P RA) as Ne0. pose proof (lin3xz6_num.need_G P ltac:(clear - Big;lia) Ne0) as Ne.
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in D4. destruct D4 as [zz Ez]. exists (Z.of_nat zz). clear - Ez;lia. }
 destruct (lin3xz6_num.pickG P (Z.to_N g1) ltac:(lia) Ne) as [T|R].
 - intros _. rewrite Z2N.id by lia. destruct Md as (zz & Md). rewrite Eg. pose proof (lin3s7_blk.LpN_S (2*P+1)) as L4. replace (S (2*P+1)) with (2*P+2) in L4 by (clear;lia). clear - Fr C4 Ne Ne0 Md L4. lia.
 - rewrite Z2N.id by lia. clear - Cb Eg Fu Pos;lia.
 - exfalso. exact (proj2 Apart T).
 - exact R.
Qed.
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof. exact (lin3xy4_cell.read_even d r u i (even d r u i H) (strip d r u i H) phase_c Lo Hi (proj1 Apart) mg). Qed.
Theorem cell_front x0 mg : x0<=1 -> rOK mg -> rOK (mg+1) -> lin3xz1_drops.f1Read x0 P mg lin3f27_link.FV slot.
Proof.
 intros X01 R0 R1 q s Q1 Q2 Fr.
  destruct (slot_cell d r u i H phase_c) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (low_slot d r u i H) as Sl. pose proof (row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct cell_pick1 as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xz6_read.read_dropG x0 mg P (Z.to_N (v-2)) _ _ 1 q s ltac:(clear - Big;lia) R0 R1 Hm Tk T0 Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;(clear - R1;lia)).
   destruct (lin3xu3_core.lone_word (mg+1) P (1-x0) (q+2*P+6) e1 gf (Nat.le_sub_l 1 x0) R ltac:(clear - Big;lia) D4 (proj1 (proj2 RA)) ltac:(clear - Big Pos Q1;lia) ltac:(clear - Big Pos Q2;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e,(q+4*P+12+(1-x0)). split;[exact (lin3xu3_core.StepX_trans x0 _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x0 _ _ _ It))|]. split;[|split;[(clear - Big Pos;lia)|split;[(clear - Gg Pos;lia)|]]].
   + replace (q+4*P+12+(1-x0)) with (q+2*P+6+(1-x0)+(2*P+3)+3) by lia. destruct x0;exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia.
     rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xz6_read.read_collG x0 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e,(q+4*P+12+(1-x0)). split;[exact S1|]. split;[clear -Me;destruct x0;exact Me|]. split;[(clear - Big Pos;lia)|]. split;[lia|].
   intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Row.
Section Apart.
Variables (k j:nat) (d:ldat) (r:Z) (u i:nat).
Hypothesis K : 6<=k.
Hypothesis J : j+4<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S j)).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Local Notation Kc := (5*lin3xy4_adic.Wd k (S j)-27*Z.of_nat (dP d)-42)%Z.
Hypothesis H : cell1 d r u i.
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
Hypothesis Far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma dates_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z /\ (a0<=2^Z.of_nat (S j)*Z.of_nat (S (S t)-S (S t)/2))%Z.
Proof.
 split;[exact Far|]. eapply Z.le_trans;[exact Far|]. apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|]. pose proof (Nat.div_mod_eq (S t) 2). pose proof (Nat.div_mod_eq (S (S t)) 2). pose proof (Nat.mod_upper_bound (S t) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S t)) 2 ltac:(lia)). lia.
Qed.
Lemma price_adic : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z.
Proof.
 pose proof dates_far as (D1 & D2). pose proof (lin3xy4_cell.room_pk k j K J) as R. pose proof (proj1 (proj1 (proj1 (proj2 H)))) as Ld. assert (T0:(0<=2^Z.of_nat (S j))%Z) by (apply Z.pow_nonneg;lia).
 split;[refine (lin3xz0_cell.row_adic k j d r (S t) (S t/2) a0 (16*a0) K Ld El Ek _ _ R _)|refine (lin3xz0_cell.row_adic k j d r (S (S t)) (S (S t)/2) a0 (16*a0) K Ld El Ek _ _ R _)];try (apply Nat.Div0.div_le_upper_bound;lia);lia.
Qed.
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. exact (lin3xy4_cell.thin_none k j P y b c K J Ep price_adic (proj1 H) (proj2 (proj2 (rest_at d r u i H Lo Hi)))). Qed.
Theorem rest_thinG : ~lin3xz6_num.thinG P (Z.to_N g1).
Proof.
 destruct (lin3xy4_cell.thin_nums k j P y b c K J Ep price_adic) as (A1 & A2 & A3 & A4 & A5 & A6). pose proof (proj1 (proj1 (proj1 H))) as Big.
 exact (lin3xz6_num.thinG_none P Kc (8*a0) g1 A1 A2 A3 A4 A5 (proj2 (proj2 (rest_at d r u i H Lo Hi))) (lin3xz6_num.need_G P ltac:(lia) (lin3xy4_cell.need_at P (proj1 H))) A6).
Qed.
Theorem cell_apart : apart d r u.
Proof. exact (conj rest_thin rest_thinG). Qed.
End Apart.
Section Law.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis E : edgeCell d r x i.
Hypothesis Apart : apart d r x.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r x)).
Lemma band : (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*y))%Z /\ (15*(12*Z.of_nat P+16+4*y)<=472*4^Z.of_nat P)%Z.
Proof. destruct E as (_ & _ & _ & _ & _ & _ & _ & Lo & Hi & _). exact (conj Lo Hi). Qed.
Theorem cell_visit1 A R z c0 : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c0 -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c0 -[lin3r_rules.tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slot R)) (S x) [] dst.
Proof.
 intros Fl Wk St Rt. pose proof (cell_one d r x i E) as H. pose proof (old_intact d r x i H) as Old. destruct (slot_cell d r x i H (phase_c d r x i H)) as (js & gf & F & Fee & _).
 pose proof H as (_ & Pl & _ & Rdy & _ & X12 & Q & _ & _ & (Ev & Cap & (On & _) & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 apply (lin3xx7_strip.deep_visit (fun P0=>lin3xu2_row.cascadeBack P0 0) A d r i x (S x) R z c0 Fl Wk ltac:(lia) Rdy Q ltac:(lia) Cap Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
 exact (lin3xx7_strip.low_walk d r x V Rp Du Old ltac:(lia) ltac:(lia) Cap H2 0 N1 W On).
Qed.
Lemma cell_slot mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (cell_read d r x i (cell_one d r x i E) (proj1 band) (proj2 band) Apart mg R0 R1). Qed.
Lemma cell_E mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (cell_slot mg R0 R1)). Qed.
Lemma cell_front1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg lin3f27_link.FV slot.
Proof. intros R0 R1. exact (lin3xz1_walk.slotF1_of _ _ _ _ (cell_front d r x i (cell_one d r x i E) (proj1 band) (proj2 band) Apart 1 mg (le_n _) R0 R1)). Qed.
End Law.
End lin3xz6_cell.

Module lin3ze2_cellrow.
(* The collision cell one before its last date (lin3xz6_cell.cell1) read by the child: cell_read from KE / KV head 0, exit FV; from K1 head 1: lin3xz6_cell.cell_front 0, exit FV.
   The number premise is lin3xz6_cell.apart.   The row (d,r) and the date are arguments. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Section Row.
Variables (d:ldat) (r:Z) (u i:nat).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Hypothesis H : lin3xz6_cell.cell1 d r u i.
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Hypothesis Apart : lin3xz6_cell.apart d r u.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1. intros q s Q1 Q2 Fr.
  destruct (lin3xz6_cell.slot_cell d r u i H (lin3xz6_cell.phase_c d r u i H)) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof (lin3xz6_cell.rest_at d r u i H Lo Hi) as ((v & Ec) & Eg & Pos). pose proof (lin3xz6_cell.u_far d r u i H) as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xz6_cell.low_slot d r u i H) as Sl. pose proof (lin3xz6_cell.row_mod d r u i H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W (lin3xz6_cell.Y0 d r u i H) Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct (lin3xz6_cell.cell_pick d r u i H Lo Hi Apart) as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xw8b_read.read_drop7 0 mg P (Z.to_N (v-2)) nil (2*P+2) _ _ 1 q s (Nat.le_0_l _) ltac:(clear - Big;lia) R0 R1 ltac:(constructor;[exact Hm|constructor]) Tk T0 eq_refl ltac:(cbn [length];(clear;lia)) Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;(clear - Big Pos;lia))) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;(clear - R1;lia)).
   destruct (lin3xu3_core.lone_word (mg+1) P 1 (q+2*P+6+0) e1 gf ltac:(clear;lia) R ltac:(clear - Big;lia) D4 (proj1 (proj2 RA)) ltac:(clear - Big Pos Q1;lia) ltac:(clear - Big Pos Q2;lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e,(q+4*P+13). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 0 _ _ _ It))|]. split.
   + replace (q+4*P+13) with (q+2*P+6+0+1+(2*P+3)+3) by lia. exact End.
   + split;[lia|]. split;[(clear;lia)|].
     intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (S (2*P+2)) by (clear;lia).
     cbn [List.app] in D1. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xw8b_read.read_coll7 0 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s (Nat.le_0_l _) ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e,(q+4*P+13). split;[exact S1|]. split.
   + exact Me.
   + split;[(clear - Big Pos;lia)|]. split;[(clear;lia)|].
     intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by (clear;lia). exact (D1 T).
Qed.
End Row.
End lin3ze2_cellrow.

Module lin3ze2_missed.
(* The slot of a missed row (price over AP, unpaid; lin3xz1_miss.missDate, lin3xz1_far.farDate) read by the child: from KE / KV (eRead 0, exit leanFront) and from F1 (f1Read 0, exit missF1).
   The row (d,r) and the date are arguments. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e573_order lin3e93_sweep lin3e525_tick.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque p4 valueAt tollL lin3e659_bound.wideMarker lin3e729_caller.returnFields lin3e570_row.rowPrice.
Section Far.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz1_far.farDate d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Theorem far_reads mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg (lin3xv4_link.leanFront x) slot /\ lin3xz1_drops.f1Read 0 P mg (lin3xz1_miss.missF1 x) slot.
Proof.
 intros R0 R1. split;[|exact (lin3xz1_far.far_one d r x i f H 0 mg (Nat.le_0_l _) R0 R1)]. pose proof H as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs. pose proof (proj1 Rs) as Big.
 pose proof (lin3xz1_far.slot_ok d r x i f H) as Sl. destruct (lin3xz1_far.drop_nums d r x i f H) as (N3 & N4).
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & F0 & _).
 destruct (lin3xz4_read.tail_ok P f _ y G Fo Rs Big A B N3 N4) as (Fl & Ll & Lr). pose proof (lin3xz4_read.rest_low P f _ y G Fo Big N3 Gg) as Rf. pose proof (lin3xz4_read.rest_res P f _ y G Big N3 Gg) as Rr.
 intros w s Q Lim St. rewrite <-F0. destruct (lin3ze2_read.lean_zeroX P f Fo _ y G mg sa sb w s Big N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
Qed.
End Far.
Section Miss.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_miss.missDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Local Notation slot := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r x)).
Theorem miss_reads mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg (lin3xv4_link.leanFront x) slot /\ lin3xz1_drops.f1Read 0 P mg (lin3xz1_miss.missF1 x) slot.
Proof.
 intros R0 R1. split;[|exact (lin3xz1_miss.miss_one d r x i H 0 mg (Nat.le_0_l _) R0 R1)]. pose proof (proj1 (proj1 (proj1 H))) as Big.
 pose proof (lin3xz1_miss.slot_ok d r x i H) as Sl. destruct (lin3xz1_miss.drop_nums d r x i H) as (N3 & _). pose proof (lin3xz1_miss.miss_fit d r x i H) as Ft. cbv zeta in Ft.
 unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[j G] sa] sb]. destruct Sl as (Gg & Rd & F0 & _). destruct (Ft G Gg) as (Fo & Fl & Ll & Lr & Rf & Rr).
 intros w s Q Lim St. rewrite <-F0. destruct (lin3ze2_read.lean_zeroX P _ Fo _ y G mg sa sb w s Big N3 Fl Ll Lr Rf Rr R0 R1 Rd Q ltac:(lia) St) as (o & l & e & z & Run & M & Wz & D). exists o,l,e,z. split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
Qed.
End Miss.
End lin3ze2_missed.

Module lin3ze3_band.
(* The band's slot read by the child (StepOKL, head digits 0 at KE and 1 at K1).
   lin3xz3_band.bandRow, any row, any floor f.   band_zero : from KE or KV (lin3xz3_band.band_reads at head 0);   from F1: lin3xz1_band.band_one 0;   band_short : both, as lin3ya4_short0 asks them.  Exit front bandFront both times. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Section Band.
Variables (d:ldat) (r:Z) (x i f:nat).
Hypothesis H : lin3xz3_band.bandRow d r x i f.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Theorem band_zero mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof.
 intros R0 R1 q s Q1 Q2 Fr. destruct (lin3xz3_band.band_reads d r x i f H 0 mg ltac:(lia) R0 R1) as (gr & G1 & G0 & A).
 destruct (A q s Q1 ltac:(lia) Fr) as (o & l & e & B1 & B2 & B3). exists o,l,e,(q+gr). split;[exact B1|]. split;[|split;[lia|split;[lia|exact B3]]].
 destruct (lin3xz3_band.bandFront P y x);[contradiction B2|exact B2|exact B2].
Qed.
Theorem band_short mg : rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x) /\ lin3xz1_drops.f1Read 0 P mg (lin3xz3_band.bandFront P y x) (lin3xz3_band.bandSlot f d r x).
Proof. intros R0 R1. split;[exact (band_zero mg R0 R1)|exact (lin3xz1_band.band_one d r x i f H 0 mg (Nat.le_0_l _) R0 R1)]. Qed.
End Band.
End lin3ze3_band.

Module lin3xz1_near.
(* A row one short of its deadline (date u, deadline S u), unpaid, any deck: one list of cases for pinch, fold, line and child.
   nearPrem d r u i fb fr : what is asked of the row (d,r) at date u; fb, fr the floors of the two missed bands.   Its instances: lin3xz1_rows (the rows rD k j), lin3yb9_near (the line's rectangles).
   nearSlot d r u S0 f f1 : the slot S0 with its visit, its saved gaps, and its readings by both registers: exit f from KE / KV, f1 from F1.
   near_row   : price under the toll: a nearSlot, or the carrying row (date 0 mod 4, 15 A <= 352 X), whose readings are carry_read;   near_walk : the walks at the deadlines S u and S (S u). *)
Import lin3b2_rle lin3e41_tow lin3e20_zone.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation tm := lin3r_rules.tm.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e729_caller.returnFields.
Definition nearReads P S0 f f1 : Prop := forall mg,rOK mg -> rOK (mg+1) ->
 (lin3xz1_walk.slotE P mg f S0 /\ lin3xz1_walk.slotF1 P mg f1 S0) /\ lin3xz1_drops.eRead 0 P mg f S0 /\ lin3xz1_drops.f1Read 0 P mg f1 S0.
Definition nearSlot d r (u:nat) (S0:list run->list run) f f1 : Prop :=
 (forall A R z c,lin3e666_tail.flexible (dP d) A -> lin3e674_clock.walkingVisits (dP d) (lin3e570_row.rowIn d r) (S u) A -> A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
  exists dst,c -[tm]->* dst /\ A (afterPasses d r (S u) (u/2) (S u) (S0 R)) (S u) [] dst) /\
 lin3e725_tag.pricesFit d r (S u) (u/2) /\ (u mod 4=3 -> f=F1) /\ nearReads (dP d) S0 f f1.
Record nearPrem d r (u i fb fr:nat) : Prop := {
 n_reg : lin3e42_fast.RegA (dP d); n_plain : lin3e725_tag.plainRow d r; n_kap : (0<=dkap d)%Z; n_ready : lin3e729_row.readyRow d r i u (S u); n_date : 13<=u; n_stop : lin3e647_price.priceStop d r (S u) u;
 n_early : forall a,1<=a<u -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a); n_clear : lin3f56_lean.clearOK d r (S u);
 n_scale : 2<=dh d /\ 3*dh d+4<=dP d; n_wind : lin3xu2_seed.windowed (dP d) (dh d) (rowPrice d r u);
 n_band : dh d<fb /\ lin3xz3_num.adicAt (dP d) fb (rowPrice d r u);
 n_far : (rowPrice d r u<tollL (dP d))%Z -> (rowPrice d r u+8*Z.of_N (lin3b1_jump.LpN fr)<=tollL (dP d))%Z; n_floor : lin3xx3_fit.floorOK (dP d) fr;
 n_train : (15*chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z -> lin3e774_inside.trainPrice d (rowPrice d r u);
 n_apart : lin3xz6_cell.edgeCell d r u i -> lin3xz6_cell.apart d r u }.
Section Near.
Variables (d:ldat) (r:Z) (u i fb fr:nat).
Hypothesis H : nearPrem d r u i fb fr.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Let RA := n_reg _ _ _ _ _ _ H.
Let Pl := n_plain _ _ _ _ _ _ H.
Let Rdy := n_ready _ _ _ _ _ _ H.
Let Tail := conj (n_early _ _ _ _ _ _ H) (n_clear _ _ _ _ _ _ H).
Lemma near_over : (dM d<y)%Z.
Proof. destruct (n_stop _ _ _ _ _ _ H) as (_ & [E|E] & _);[lia|exact E]. Qed.
Lemma near_sizes : 976<=P /\ (AP P=8*X-3*Z.of_nat P-12)%Z /\ (3*tollL P=32*X-9*Z.of_nat P-20)%Z /\ (65536*(Z.of_nat P+2)<X)%Z /\ (AP P<tollL P)%Z.
Proof.
 pose proof (proj1 RA) as Rs. pose proof (lin3h78_wide.ap_form _ Rs) as A. pose proof (lin3w11_rows.size_pow _ (proj1 Rs)) as B. pose proof (lin3h78_wide.toll_form _ Rs) as T.
 split;[exact (proj1 Rs)|]. split;[exact A|]. split;[exact T|]. split;[exact B|]. clear -A B T. lia.
Qed.
Lemma near_digits : lin3e716_turn.digitOK d r (S u).
Proof.
 destruct (Rdy (Nat.lt_succ_diag_r u)) as (V & L & Rp & Du & _ & Mk).
 pose proof (lin3e766_growth.restart_visits d r i u V L Rp Du Mk near_over 0) as (_ & _ & _ & Dg & _). rewrite Nat.add_0_r in Dg. exact Dg.
Qed.
Hypothesis Tl : (y<tollL P)%Z.
Theorem near_walk S0 f f1 mg fe lo hi : lin3e725_tag.pricesFit d r (S u) (u/2) -> nearReads P S0 f f1 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo ->
 (hi+lin3f27_link.rowGrow d r u (S u)+4<=lin3e714_train.limit P -> lin3xv4_link.walkB mg P (fe,3) (lin3xz1_walk.edgeF f f1 fe,3) lo hi (lin3f27_link.rowGrow d r u (S u)) 1 (fun T=>afterPasses d r (S u) (u/2) (S u) (S0 T))) /\
 (0<wideMarker d r (S u) \/ lin3exv_edge.spentMark d r (S u) -> fe<>FV -> hi+lin3f27_link.rowGrow d r u (S (S u))+4<=lin3e714_train.limit P ->
  lin3xv4_link.walkB mg P (fe,3) (f,3) lo hi (lin3f27_link.rowGrow d r u (S (S u))) 1 (fun T=>afterPasses d r (S u) (u/2) (S (S u)) (S0 T))).
Proof.
 intros Tg Rd R0 R1 Lo. pose proof near_sizes as (Big & _). pose proof (n_date _ _ _ _ _ _ H) as U. destruct (Rd mg R0 R1) as ((RE & RF) & _). destruct (Rdy (Nat.lt_succ_diag_r u)) as (_ & _ & Rp & _ & Li & _). split.
 - intro Hi. exact (lin3xz1_walk.zero_walk d r u Big ltac:(lia) Tg S0 f f1 mg fe lo hi RE RF R0 Lo Hi).
 - intros [W0|Sp] Nf Hi.
   + exact (lin3xz1_saved.saved_raised d r u i Pl Rdy ltac:(lia) near_over Tg W0 S0 f mg fe lo hi Big (proj2 Tail) RE R0 R1 Lo Hi).
   + exact (lin3xz1_walk.raised_walk d r u Big ltac:(lia) Tg Pl Rp Li (proj2 Tail) near_digits S0 f mg fe lo hi RE Sp Nf R0 Lo Hi).
Qed.
Lemma low_plain : (y<=AP P)%Z -> lin3xz1_plain.plainDate d r u i.
Proof. intro Cap. pose proof (n_date _ _ _ _ _ _ H) as U. assert (U12:12<=u) by lia. exact (conj RA (conj Pl (conj Rdy (conj U12 (conj Cap (conj Tl Tail)))))). Qed.
Lemma lean_three : u mod 4=3 -> lin3xv4_link.leanFront u=F1. Proof. intro M. unfold lin3xv4_link.leanFront. rewrite M. reflexivity. Qed.
(* ---- prices over AP *)
Theorem near_missed : (AP P<y)%Z -> exists S0 f f1,nearSlot d r u S0 f f1.
Proof.
 intro Lo. pose proof near_sizes as (Big & Ap & Ft & Sp & _). pose proof (n_date _ _ _ _ _ _ H) as U. pose proof (n_kap _ _ _ _ _ _ H) as Kp. pose proof near_over as Ov. pose proof (Nat.lt_succ_diag_r u) as Up. assert (U12:12<=u) by lia.
 destruct (Z_lt_ge_dec (100*y) (867*X)) as [B|B].
 - destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Ev].
   + assert (B1:lin3xz3_band.bandRow d r u i fb) by exact (conj RA (conj Pl (conj Kp (conj Rdy (conj U12 (conj Ov (conj Lo (conj B (conj (conj Ev (conj (proj1 (n_scale _ _ _ _ _ _ H)) (conj (proj1 (n_band _ _ _ _ _ _ H)) (conj (n_wind _ _ _ _ _ _ H) (proj2 (n_band _ _ _ _ _ _ H)))))) (proj1 Tail)))))))))).
     exists (lin3xz3_band.bandSlot fb d r u),(lin3xz3_band.bandFront P y u),(lin3xz3_band.bandFront P y u).
     split;[intros A R z c Fl Wk St Rt;exact (lin3xz3_band.band_visit d r u i _ B1 A (S u) R z c Fl Wk Up St Rt)|]. split;[exact (lin3xz1_band.band_tags d r u i _ B1)|].
     split;[intro M;exfalso;pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);lia|]. intros mg R0 R1.
     exact (conj (conj (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz3_band.band_slot d r u i _ B1 mg R0 R1)) (lin3xz1_band.band_read1 d r u i _ B1 mg R0 R1)) (lin3ze3_band.band_short d r u i _ B1 mg R0 R1)).
   + assert (B1:lin3xz1_miss.missDate d r u i) by (refine (conj RA (conj Pl (conj Kp (conj Rdy (conj Up (conj U12 (conj Ov (conj Lo (conj _ (conj (fun E=>False_ind _ (Ev E)) Tail))))))))));cbv zeta;lia).
     exists (lin3xv4_visit.leanSlot d y (returnFields d r u)),(lin3xv4_link.leanFront u),(lin3xz1_miss.missF1 u).
     split;[exact (lin3xz1_miss.miss_visit d r u i B1)|]. split;[exact (lin3xz1_miss.miss_tags d r u i B1)|]. split;[exact lean_three|]. intros mg R0 R1.
     exact (conj (conj (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_miss.miss_read d r u i B1 mg R0 R1)) (lin3xz1_miss.miss_read1 d r u i B1 mg R0 R1)) (lin3ze2_missed.miss_reads d r u i B1 mg R0 R1)).
 - assert (B1:lin3xz1_far.farDate d r u i fr) by (refine (conj RA (conj Pl (conj Kp (conj Rdy (conj Up (conj U12 (conj Ov (conj _ (conj (n_far _ _ _ _ _ _ H Tl) (conj (n_floor _ _ _ _ _ _ H) Tail))))))))));cbv zeta;lia).
   exists (lin3xv4_visit.leanSlot d y (returnFields d r u)),(lin3xv4_link.leanFront u),(lin3xz1_miss.missF1 u).
   split;[exact (lin3xz1_far.far_visit d r u i _ B1)|]. split;[exact (lin3xz1_far.far_tags d r u i _ B1)|]. split;[exact lean_three|]. intros mg R0 R1.
   exact (conj (conj (lin3xz1_walk.slotE_of _ _ _ _ (lin3xz1_far.far_read d r u i _ B1 mg R0 R1)) (lin3xz1_far.far_read1 d r u i _ B1 mg R0 R1)) (lin3ze2_missed.far_reads d r u i _ B1 mg R0 R1)).
Qed.
(* ---- prices at most AP *)
Hypothesis Cap : (y<=AP P)%Z.
Let Pn := low_plain Cap.
Theorem near_odd : u mod 2=1 -> nearSlot d r u (lin3xz1_plain.oddSlot d r u) (lin3xe2_row.lowFront u) (lin3xz1_plain.oddF1 u).
Proof.
 intro Od. split;[intros A R z c;exact (lin3xz1_plain.odd_visit d r u i Pn Od A R z c (n_stop _ _ _ _ _ _ H))|]. split;[exact (lin3xz1_plain.tags_half d r u i Pn)|].
 split;[intro M;unfold lin3xe2_row.lowFront;rewrite M;reflexivity|]. intros mg R0 R1.
 exact (conj (conj (lin3xz1_plain.odd_E d r u i Pn Od mg R0 R1) (lin3xz1_plain.odd_F1 d r u i Pn Od mg R0 R1)) (lin3ze2_plain.odd_reads d r u i Pn mg Od R0 R1)).
Qed.
Lemma near_room : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> (lin3e34_tr.MRof P y<=Z.of_N (lin3e767_fund.slotFee d r u)-4)%Z.
Proof.
 intros M Ch. pose proof (n_date _ _ _ _ _ _ H) as U. destruct (Rdy (Nat.lt_succ_diag_r u)) as (_ & L & _).
 assert (L2:(2<=dlam d)%Z) by (rewrite L;apply lin3e40_w4.lamT_ge). pose proof (proj1 Tail) as Ea. set (h:=lin3e565_tail.thirdLength u).
 assert (Eu:u=S (lin3e565_seed.thirdDate h)).
 { unfold h,lin3e565_tail.thirdLength,lin3e565_seed.thirdDate. pose proof (Nat.div_mod u 4 ltac:(lia)). pose proof (Nat.div_mod (u-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (u-9) 4 ltac:(lia)). lia. }
 unfold lin3e565_seed.thirdDate in Eu.
 assert (Rc:lin3e288_reserve.rich P (lin3e566_stream.rowGap d r h)).
 { destruct (lin3i49_form.token_row d r h RA (proj1 (proj2 Pl)) L2 ltac:(intros a Ha;unfold lin3e565_seed.thirdDate in Ha;apply Ea;lia)) as (z & ((Lo & _) & _) & ->).
   pose proof (lin3e722_gap.paid_space P ltac:(pose proof (proj1 (proj1 RA));lia)) as Sp. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. unfold lin3e288_reserve.rich. rewrite Z2N.id by lia. lia. }
 destruct (Ea (lin3e565_seed.thirdDate h) ltac:(unfold lin3e565_seed.thirdDate;lia)) as (Q0 & _).
 unfold lin3e767_fund.slotFee. cbv zeta. fold h. apply (lin3e772_rich.full_paid P _ _ _ RA Rc Q0). unfold lin3e772_index.chargeAt in Ch. change (lin3e570_row.rowPrice d r u) with y. lia.
Qed.
Theorem near_two : u mod 4=2 -> (15*chargeAt P y<=352*X)%Z -> nearSlot d r u (lin3e729_slots.slotRuns P (lin3xz1_spent.fields d r u)) F1 FV.
Proof.
 intros M Ch. split;[intros A R z c;exact (lin3xz1_spent.spent_visit1 d r u i Pn M A R z c near_over (n_train _ _ _ _ _ _ H Ch) (near_room M Ch))|]. split;[exact (lin3xz1_plain.tags_half d r u i Pn)|]. split;[reflexivity|]. intros mg R0 R1.
 exact (conj (conj (lin3xz1_spent.spent_E d r u i Pn M mg R0 R1) (lin3xz1_spent.spent_F1 d r u i Pn M mg R0 R1)) (lin3ze2_plain.spent_reads d r u i Pn mg M R0 R1)).
Qed.
Theorem near_strip (n:=if Z.leb (15*chargeAt P y) (472*X) then 0 else 1) : u mod 2=0 -> (352*X<15*chargeAt P y)%Z -> (u mod 4=2 \/ (150*chargeAt P (lin3xu2_core.lowered P n y)<=3999*X)%Z) ->
 nearSlot d r u (lin3xw4_visit.deepSlot (fun P=>lin3xu2_row.cascadeBack P n) d y (returnFields d r u)) (lin3xw4_link.deepFront u) (lin3xw4_link.deepFront u).
Proof.
 intros Ev Lo Rm. pose proof (n_date _ _ _ _ _ _ H) as U. pose proof near_sizes as (Big & Ap & _ & Sp & _). destruct (n_scale _ _ _ _ _ _ H) as (H2 & H3).
 assert (On:lin3xu2_core.onStrip P n y).
 { assert (E1:(lin3e774_residue.scale P=4*lin3e774_residue.scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold n,lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold lin3e772_index.chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (lin3e774_residue.scale P) in *.
   destruct (Z.leb_spec (15*(12*Z.of_nat P+16+4*y)) (472*lin3e774_residue.scale P));cbn [lin3xu2_seed.raise];rewrite ?lin3e774_residue.scaleS;replace (S (P-1)) with P by lia;lia. }
 assert (Pn1:n<=P/2 /\ P/2<=P /\ n<=1) by (assert (1<=P/2) by (apply Nat.div_le_lower_bound;lia);assert (P/2<=P) by (apply Nat.Div0.div_le_upper_bound;lia);unfold n;destruct (Z.leb _ _);lia).
 assert (B1:lin3xz1_strip.lowEdge d r u i n).
 { unfold lin3e772_index.chargeAt in Lo. refine (conj RA (conj Pl (conj (n_kap _ _ _ _ _ _ H) (conj Rdy (conj (Nat.lt_succ_diag_r u) (conj _ (conj near_over (conj _ (conj _ (conj (conj Ev (conj Cap (conj (conj On Rm) (conj H2 (conj _ (conj (proj1 Pn1) (n_wind _ _ _ _ _ _ H))))))) Tail))))))))));cbv zeta;lia. }
 split;[exact (lin3xz1_strip.low_visit d r u i n B1)|]. split;[exact (lin3xz1_strip.low_tags d r u i n B1)|].
 split;[intro M;exfalso;pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);lia|]. intros mg R0 R1. exact (conj (lin3xz1_strip.low_read d r u i n B1 mg R0 R1) (lin3ze3_strip.low_short d r u i n B1 mg R0 R1)).
Qed.
Theorem near_cell : u mod 4=0 -> (3999*X<150*chargeAt P y)%Z -> (15*chargeAt P y<=472*X)%Z -> nearSlot d r u (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (returnFields d r u)) FV FV.
Proof.
 intros M4 Lo Hi. pose proof (n_date _ _ _ _ _ _ H) as U. destruct (n_scale _ _ _ _ _ _ H) as (H2 & H3). unfold lin3e772_index.chargeAt in Lo,Hi.
 assert (E:lin3xz6_cell.edgeCell d r u i) by (refine (conj RA (conj Pl (conj (n_kap _ _ _ _ _ _ H) (conj Rdy (conj _ (conj M4 (conj near_over (conj Lo (conj Hi (conj H2 (conj _ (conj (n_wind _ _ _ _ _ _ H) Tail))))))))))));cbv zeta;lia).
 pose proof (n_apart _ _ _ _ _ _ H E) as Ap. pose proof (lin3xz6_cell.cell_one _ _ _ _ E) as C1.
 split;[exact (lin3xz6_cell.cell_visit1 d r u i E)|]. split;[exact (lin3xz1_plain.tags_half d r u i Pn)|]. split;[intro M;exfalso;lia|]. intros mg R0 R1.
 exact (conj (conj (lin3xz6_cell.cell_E d r u i E Ap mg R0 R1) (lin3xz6_cell.cell_front1 d r u i E Ap mg R0 R1)) (conj (lin3ze2_cellrow.cell_read _ _ _ _ C1 Lo Hi Ap mg R0 R1) (lin3xz6_cell.cell_front _ _ _ _ C1 Lo Hi Ap 0 mg (Nat.le_0_l _) R0 R1))).
Qed.
Theorem carry_read : u mod 4=0 -> (15*chargeAt P y<=352*X)%Z ->
 nearReads P (trailRuns [lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)))]) FE F1.
Proof. intros M4 Ch mg R0 R1. exact (conj (conj (lin3xz6_carry.carry_E d r u i Pn M4 Ch mg R0 R1) (lin3xz6_carry.carry_F1 d r u i Pn M4 Ch mg R0 R1)) (lin3ze2_plain.carry_reads d r u i Pn mg M4 Ch R0 R1)). Qed.
End Near.
Theorem near_row d r u i fb fr : nearPrem d r u i fb fr -> (rowPrice d r u<tollL (dP d))%Z ->
 (exists S0 f f1,nearSlot d r u S0 f f1) \/ (rowPrice d r u<=AP (dP d))%Z /\ u mod 4=0 /\ (15*chargeAt (dP d) (rowPrice d r u)<=352*4^Z.of_nat (dP d))%Z.
Proof.
 intros H Tl. destruct (Z_lt_ge_dec (AP (dP d)) (rowPrice d r u)) as [Mi|Mi];[left;exact (near_missed _ _ _ _ _ _ H Tl Mi)|]. assert (Cap:(rowPrice d r u<=AP (dP d))%Z) by lia. clear Mi.
 pose proof (Nat.div_mod_eq u 4) as D4. pose proof (Nat.div_mod_eq u 2) as D2. pose proof (Nat.mod_upper_bound u 4 ltac:(lia)) as M4. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2.
 destruct (Nat.eq_dec (u mod 2) 1) as [Od|Od];[left;do 3 eexists;exact (near_odd _ _ _ _ _ _ H Tl Cap Od)|]. assert (Ev:u mod 2=0) by lia.
 pose proof (near_strip _ _ _ _ _ _ H Cap Ev) as St. cbv zeta in St. set (A:=chargeAt (dP d) (rowPrice d r u)) in *. set (X:=(4^Z.of_nat (dP d))%Z) in *.
 destruct (Z_le_gt_dec (15*A) (352*X)) as [B|B].
 - destruct (Nat.eq_dec (u mod 4) 2) as [M|M];[left;do 3 eexists;exact (near_two _ _ _ _ _ _ H Tl Cap M B)|]. right. split;[exact Cap|]. split;[lia|exact B].
 - left. specialize (St ltac:(lia)). destruct (Nat.eq_dec (u mod 4) 2) as [M|M];[do 3 eexists;exact (St (or_introl M))|].
   destruct (Z.leb_spec (15*A) (472*X)) as [E|E].
   + destruct (Z_lt_ge_dec (3999*X) (150*A)) as [C|C];[do 3 eexists;exact (near_cell _ _ _ _ _ _ H Tl Cap ltac:(lia) C E)|].
     do 3 eexists. apply St. right. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. fold A. lia.
   + do 3 eexists. apply St. right. pose proof (near_sizes _ _ _ _ _ _ H) as (Big & Ap & _ & Sp & _). fold X in Ap,Sp. unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. unfold A,lin3e772_index.chargeAt,lin3e774_residue.scale in *.
     rewrite (Nat2Z.inj_succ (dP d)),Z.pow_succ_r by lia. fold X. replace (2*(4*X)+0)%Z with ((2*X)*4)%Z by ring. rewrite Z.div_mul by lia. lia.
Qed.
End lin3xz1_near.
