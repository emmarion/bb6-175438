(* 15 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform e229_to_e302_slope e232_to_e493_land e239_to_e506_start
 e259_to_i38_budget e267_to_e581_range e305_to_e311_small e307_to_xi2_seed e309_factors_to_numbers e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack
 e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots
 e450_to_xi2_site e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e549_to_i12_two e565_to_exv_law
 e569_to_e597_land e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm e644_to_e648_wide e645_to_e665_all e645_to_x17_dig
 e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e687_to_x04_spent e697_to_e698_second e697_to_h22_four
 e708_to_x04_series e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e764_to_xy4_read e772_to_xu8_three
 e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e775_to_xu2_fall e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step e89_to_e701_range
 e92_to_e509_factor ex7_to_ya4_car2 exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f14_to_v16_word f17_to_h93_rows f55_to_w32_cstop f56_to_xe5_cut
 i03_to_zf0_contact i04_to_w08_occ i12_to_w12_guards i47_to_v14_pinchs v04_band_to_bsite v06_to_v06_dates v15_to_x01_empty v18_to_w43_level
 v18_to_xf4_cut v23_to_x04_dec w12_to_w14_rootg w14_to_xf5_mark w22_to_xh1_guard w27_to_xt0_tall w41_to_xt7_root x11_to_xx1_num x12_to_yb7_date
 xd0_to_zg_restnum xe2_to_xs4_rows xi2_to_xt2_prod xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya6_class xw1_to_xx7_cover xw1_to_ya4_car1
 xw9_base_to_base xw9_eight_to_top xx7_to_xy4_slot4 xx7_to_xy4_state xy4_to_xz4_num xy4_to_ze1_read xy6_to_ze2_read ya6_one_to_three.
From L3 Require lin3xy6_walk lin3ya4_again0.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation link := lin3xy6_walk.link.
Local Notation frontAt := lin3f27_link.frontAt.

Module lin3xy4_cut.
(* A row's state, with no lower bound asked of its date (row_stateC): GoodX, or one of the cases that lin3xx7_cover names. *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_state lin3xx7_cover.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation rowDate := lin3xy4_law.rowDate.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Theorem row_stateC k j : 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodX k j st) \/ row_miss4 k j \/ (1<=j /\ row_edge k j) \/ row_high4 k j.
Proof.
 intros K8 J Cb H. assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia. pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 Cb H) as Z0.
 pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as F49. assert (U13:13<=rU k j) by lia.
 assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity.
 assert (Rd:S (rU k j)<rM k j -> rowDate k j (rM k j)).
 { intros Jm. split;[exact Jm|]. split;[apply le_n|]. exact (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia) Z0). }
 assert (Mk:forall Sl f,LawF k j Sl f -> rU k j mod 2=0 -> exists st,GoodX k j st) by (intros Sl f L E;exists (Law Sl f);refine (conj U13 (conj L _));intro E3;exfalso;pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);lia).
 destruct (fact_ofE k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 Cb H) as [A|[A|[A|[A|[A|F]]]]].
 - exfalso. unfold row_low in A. lia.
 - pose proof A as ((Lt & B1 & B2) & Nl). destruct (Nat.eq_dec (S (rU k j)) (rM k j)) as [Ed|Ed];[right;left;exact (conj A (or_introl (conj (near_row k j K8 Ed) Ed)))|]. assert (Jm:S (rU k j)<rM k j) by lia.
   specialize (Rd Jm).
   destruct (Z_lt_ge_dec (1066*top k j) (100*price k j)) as [T1|T1];[right;left;exact (conj A (or_intror (or_introl T1)))|].
   destruct (Nat.eq_dec (rU k j mod 2) 1) as [Od|Od].
   { left. destruct (lin3xy4_law.law_lean k j (PeanoNat.Nat.lt_le_incl _ _ K) J Rd Od B1 ltac:(rewrite <-Tp;lia)) as (Sl & f & L & Ef). exists (Law Sl f). refine (conj U13 (conj L _)). intro E3. rewrite Ef. unfold lin3xv4_link.leanFront. rewrite E3. reflexivity. }
   assert (Ev0:rU k j mod 2=0) by (pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_lt_ge_dec (price k j) (8*top k j+11*Z.of_nat (dP (rD k j))+95)) as [T2|T2];[right;left;exact (conj A (or_intror (or_intror (or_introl (conj Ev0 T2)))))|].
   assert (Ev:rU k j mod 2=0 /\ (100*price k j<867*top k j)%Z).
   { destruct (missL_form k j A) as (_ & [G|[G|[G|G]]]);[exfalso;lia|exfalso;lia|exact G|exfalso;lia]. }
   destruct Ev as (Ev & T3). rewrite Tp in T2.
   assert (Dc:lin3xw4_row.underLimit (dP (rD k j)) (price k j) \/ ~lin3xw4_row.underLimit (dP (rD k j)) (price k j)) by (unfold lin3xw4_row.underLimit;lia).
   destruct Dc as [U|U].
   + left. destruct (lin3xy4_law.law_deep k j (PeanoNat.Nat.lt_le_incl _ _ K) J Rd Ev ltac:(lia) U) as (Sl & f & L). exact (Mk Sl f L Ev).
   + destruct (lin3xw4b_row.rest_split k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 U T3) as [T|T].
     * left. destruct (lin3xy4_law.law_train k j (PeanoNat.Nat.lt_le_incl _ _ K) J Rd Ev T) as (Sl & f & L). exact (Mk Sl f L Ev).
     * right. left. split;[exact A|]. do 3 right. exact (conj Ev (conj T3 T)).
 - do 2 right. left. split;[|exact A]. destruct A as (Ed & _). exact (near_row k j K8 Ed).
 - pose proof A as (Jm & M2 & Cap & Hi).
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   left. destruct (lin3xy4_law.law_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J (Rd Jm) Ev Cap Hi (or_introl M2)) as (Sl & f & L). exact (Mk Sl f L Ev).
 - pose proof A as (Jm & M0 & Cap & Hi).
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (Z_le_gt_dec (15*chargeAt (dP (rD k j)) (price k j)) (352*top k j)) as [B|B];[do 3 right;exact (conj A (or_introl B))|].
   match goal with |- ?G => destruct (Z_lt_ge_dec (3999*top k j) (150*chargeAt (dP (rD k j)) (lin3xu2_core.lowered (dP (rD k j)) (if Z.leb (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j) then 0 else 1) (price k j)))) as [T|T] end;[do 3 right;exact (conj A (or_intror T))|].
   left. destruct (lin3xy4_law.law_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J (Rd Jm) Ev Cap ltac:(rewrite Tp in B;lia) (or_intror (Z.ge_le _ _ T))) as (Sl & f & L). exact (Mk Sl f L Ev).
 - left. exists (Old (kindE k j)). exact (conj U13 (conj eq_refl F)).
Qed.
End lin3xy4_cut.

Module lin3xy4_rows.
(* The states that plug into lin3xy4_state.AnyF.
     any_law  : a row law of lin3xx7_law (no carry);
     any_wide : a row at a date 0 mod 4 with 15 A <= 352 X (lin3xy4_gate.wideRow): it carries; body = the one-gap slot (lin3xu0_walk.bareSlot) over the raised rows above; the gap is read by lin3xy4_read.gap_read from the bound of lin3xv7_slot.edge_token. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xv6_link lin3xy4_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation F1 := lin3f27_link.F1.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Opaque lin3e570_row.rowPrice lin3e570_slots.feeAt tollL lin3e671_law.rootDate lin3e729_caller.returnFields lin3e659_bound.wideMarker
 lin3e573_order.valueAt lin3e766_roll.afterPasses.
Lemma rear_any n0 T : let k:=level (S n0) in 6<=k -> rU k 0<rM k 0 -> (rowPrice (rD k 0) (rR k 0) (rU k 0)<tollL (dP (rD k 0)))%Z ->
 lin3e716_fields.secondRear k (rootDate k) (afterPasses (rD k 0) (rR k 0) (S (rU k 0)) (rU k 0/2) (rM k 0) T).
Proof. intros k K Lt Tl. exact (lin3e786_rear.low_rear k (rootDate k) _ K (lin3e671_law.root_date k K) Tl). Qed.
Theorem any_law n0 j Sl f : let k:=level (S n0) in 6<=k -> j+4<=k -> lin3xx7_law.LawF k j Sl f -> (rU k j mod 4=3 -> f=F1) ->
 AnyF k j false (fun b T=>lin3xx7_law.lawRow k j (lim k j b) Sl T) (fun _=>f).
Proof.
 intros k K J (Jm & U13 & Tl & Vis & Wk) E3. assert (Um:rU k j<rM k j) by exact (Nat.lt_trans _ _ _ (Nat.lt_succ_diag_r _) Jm). split;[exact Um|]. split;[exact U13|]. split.
 { intros A R U z c0 Fl Wv Ch St Rt. cbn [Child] in Ch. subst U. exact (Vis A R z c0 Fl Wv St Rt). }
 split;[intro T;exact (lin3xy4_raise.raise_tail k j K J Um (Sl T) Tl)|]. split;[exact Wk|]. split;[discriminate|].
 split;[|intros M _ _;exact (E3 M)]. intros E T. subst j. exact (rear_any n0 _ K Um Tl).
Qed.
Section Wide.
Variables n0 j:nat.
Local Notation k := (level (S n0)).
Hypothesis K : 6<=k.
Hypothesis J : j+5<=k.
Hypothesis W : lin3xy4_gate.wideRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation x := (rowPrice (rD k j) (rR k j) (rU k j)).
Local Notation gap := (lin3e768_pass.backGap P x (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)))).
Lemma wide_raises : S j+4<=k -> raisedOK k (S j).
Proof.
 intro Jk. pose proof W as (O & M4 & _). pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) ltac:(lia)) as F49. destruct O as (_ & _ & X12 & _). unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K Jk) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - pose proof W as (_ & _ & Ch). unfold lin3e772_index.chargeAt in Ch. rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
Definition wideBody (b:bool) (T:list run) : list run := lin3f27_fold.rowsRuns [rowV k j b Carry] T.
Lemma wide_body b T : wideBody b T=afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T).
Proof.
 pose proof (lin3xd7_spent.half_evenS u (proj1 (proj1 W))) as Hf. unfold wideBody. cbn [lin3f27_fold.rowsRuns rowV]. unfold lin3xu0_walk.bareSlot,lin3f34_rows.extraFields,lin3f27_link.rowRuns. rewrite Hf. reflexivity.
Qed.
Lemma wide_read f0 mg : f0=FE -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f0 (trailRuns [gap]).
Proof.
 intros -> R0 R1. pose proof W as (_ & M4 & Ch). pose proof (lin3xy4_gate.positive1 (S n0) j K J) as Po. pose proof (lin3xu0_row.row_reg k j K ltac:(lia)) as Rg. pose proof (proj1 (proj1 Rg)) as Big. pose proof (lin3xy4_law.floor_of k j K J) as U49.
 destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & D4 & _). pose proof (lin3xu0_row.row_plain k j K ltac:(lia)) as Pl.
 assert (Ym:(x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r u (u/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)).
 pose proof (lin3xy4_gate.phase0 (S n0) j W) as Ph. set (t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) in *.
 assert (Pay:forall i,1<=i<u -> lin3e722_price.earlyPrice P (rowPrice d r i)) by (intros i I;exact (lin3i12_fee.basic_early _ _ _ _ _ i (lin3xu0_row.row_basic k j K ltac:(lia)) I)).
 pose proof (lin3xv7_slot.edge_token P _ _ x Rg D4 (Pay (S t) ltac:(clear - Ph t;lia)) (Pay (S (S t)) ltac:(clear - Ph t;lia)) Po Ym Ch) as Tk. cbv zeta in Tk. destruct Tk as (Gb & Gm).
 exists 1. split;[lia|]. split;[(clear;lia)|]. intros y s Y Lim H.
 change (p4 P<=lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2<=64*p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2) mod 4=3)%Z in Gm.
 pose proof (lin3f27_link.p4_nonneg P) as Q0.
 assert (Gz:Z.of_N gap=(lin3e257_div.token P x (lin3e570_slots.feeAt d r t)-2)%Z) by (unfold lin3e768_pass.backGap;fold t;(clear - Gb Gm Q0 t;lia)).
 assert (Gr:lin3e105_skel.rN gap=3) by (unfold lin3e105_skel.rN;rewrite <-Gz in Gm;change 4%Z with (Z.of_N 4) in Gm;rewrite <-N2Z.inj_mod in Gm;(clear - Gm;lia)).
 exact (lin3xy4_read.gap_read mg P gap y s R0 R1 ltac:(lia) Gr ltac:(rewrite Gz;exact Gb) Y Lim H).
Qed.
Lemma even_lim b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3xu0_walk.evenRow d r u (lim k j b).
Proof.
 intro Sv. pose proof W as ((Ev & Jm & U12 & Cap & Tl & Toll & H0 & Last) & _). split;[exact Ev|]. split;[unfold lim;destruct b;lia|]. split;[exact U12|]. split;[exact Cap|]. split;[exact Tl|]. split;[exact Toll|]. split;[exact H0|].
 exact (lim_pos k j b K ltac:(lia) ltac:(lia) Last Sv).
Qed.
Lemma wide_guards b : (b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3h97_row.rowOK d r (S u) /\ lin3v13_scan.guardsV d r (S u) (u/2) (lim k j b-S u).
Proof.
 intro Sv. pose proof (even_lim b Sv) as Er. pose proof (lin3xy4_gate.early1 (S n0) j W) as Jm.
 destruct (lin3xu0_walk.even_form k j (lim k j b) K ltac:(lia) ltac:(lia) Er (lin3xy4_law.clear_of k j K J (S u) ltac:(lia))) as (Ok & Gd & _).
 rewrite (lin3xd7_spent.half_evenS u (proj1 Er)) in Gd. exact (conj Ok (lin3v13_scan.guards_V _ _ _ _ _ Gd)).
Qed.
Theorem any_wide : AnyF k j true wideBody (fun _=>FE).
Proof.
 pose proof (lin3xy4_gate.early1 (S n0) j W) as Jm. pose proof (lin3xy4_law.floor_of k j K J) as U49. pose proof W as ((Ev & _ & _ & _ & Tl & _ & _ & Last) & M4 & _).
 pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j K ltac:(lia)))) as Big. pose proof (lin3xu0_row.row_plain k j K ltac:(lia)) as Pl.
 destruct (lin3xv6_link.rok j) as (R0 & R1).
 split;[lia|]. split;[lia|]. split;[intros A R U z c0 Fl Wv Ch St Rt;exact (lin3xy4_gate.visit_wide (S n0) j K J W A R U z c0 Fl Wv Ch St Rt)|].
 split;[intro T;rewrite !wide_body;exact (lin3xy4_raise.raise_tail k j K ltac:(lia) ltac:(lia) (trailRuns [gap] T) Tl)|]. split.
 { intros b fr lo hi Rs Lo Hi q s Q St.
   assert (Sm:(b=true -> (valueAt d r m 0<=AP P)%Z) -> lin3xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (FE,3) lo hi (lin3f27_link.rowGrow d r u (lim k j b)) 1 (fun T=>afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T))).
   { intro Sv. destruct (wide_guards b Sv) as (Ok & Gd). pose proof (even_lim b Sv) as (_ & Jl & _ & _ & _ & _ & _ & La).
     exact (lin3xy4_walk.saved_gen d r u (lim k j b) Big Pl Ok Jl La Gd (trailRuns [gap]) FE _ fr lo hi (wide_read FE _ eq_refl R0 R1) R0 R1 Lo Hi). }
   assert (Al:lin3xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (FE,3) lo hi (lin3f27_link.rowGrow d r u (lim k j b)) 1 (fun T=>afterPasses d r (S u) (u/2) (lim k j b) (trailRuns [gap] T))).
   { destruct b;[|exact (Sm ltac:(discriminate))]. destruct (Rs eq_refl) as ([Sv|Sp] & Nf);[exact (Sm (fun _=>Sv))|].
     destruct (wide_guards false ltac:(discriminate)) as (_ & Gd). destruct (lin3xu0_row.row_ready k j K ltac:(lia) ltac:(lia)) as (_ & _ & Rp & _ & Li & _).
     exact (lin3xx7_law.gone_gen d r u m Big Pl Rp Li ltac:(clear - U49;lia) Jm (lin3xy4_law.clear_of k j K J (S u) ltac:(clear;lia)) Gd Sp (lin3xy0_row.two_before k j K ltac:(clear - J;lia) ltac:(clear - Jm U49;lia) Sp)
       (lin3xy4_law.digit_last k j K J Ev Jm ltac:(clear - U49;lia)) (lin3xy0_row.toll_pos k j K ltac:(clear - J;lia)) (trailRuns [gap]) FE _ fr lo hi (wide_read FE _ eq_refl R0 R1) R0 R1 Nf Lo Hi). }
   destruct (Al q s Q St) as (o & l & e & q' & S1 & S2 & S4 & S5 & S3). exists o,l,e,q'. split;[exact S1|]. split;[exact S2|]. split;[exact S4|]. split;[exact S5|]. intro T. rewrite wide_body. exact (S3 T). }
 split;[intros _;split;[exact (wide_raises ltac:(lia))|intros _;discriminate]|].
 split;[|intros M3 f _;lia]. intros E T. rewrite wide_body. generalize (trailRuns [gap] T). intro T'. clear -K E Jm Tl. subst j. exact (rear_any n0 T' K ltac:(lia) Tl).
Qed.
End Wide.
End lin3xy4_rows.

Module lin3xy4_cover.
(* A row's state or its gap over the states of lin3xy4_state (row_stateY), for every row j <= k-5 of a level k >= 8. *)
(* One row and its state *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xy4_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation FV := lin3f27_link.FV.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Definition GoodY k j (st:xstate) : Prop := 13<=rU k j /\ match st with Old s => s=kindE k j /\ GoodE k j /\ s<>Reg Carry
 | Any c Bd nx => AnyF k j c Bd nx /\ (price k j<rowToll k j)%Z /\ (c=true -> lin3xy4_gate.wideRow k j) end.

(* a row's state, or its gap *)
Definition carryb (s:estate) : bool := match s with Reg Carry => true | _ => false end.
Theorem row_stateY n0 j : let k:=level (S n0) in 8<=k -> j+5<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) ->
 (exists st,GoodY k j st) \/ row_miss4 k j \/ (1<=j /\ row_edge k j).
Proof.
 intros k K8 J Cb H. assert (K:7<=k) by lia. assert (J4:j+4<=k) by lia.
 pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 Cb H) as Z0. pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as F49. assert (U13:13<=rU k j) by lia.
 pose proof (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) J4) as Ta.
 assert (Wd:lin3xy4_gate.wideRow k j -> exists st,GoodY k j st).
 { intro W. exists (Any true (lin3xy4_rows.wideBody n0 j) (fun _=>FE)). split;[exact U13|]. split;[exact (lin3xy4_rows.any_wide n0 j (PeanoNat.Nat.lt_le_incl _ _ K) J W)|]. split;[exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 W))))))|intros _;exact W]. }
 destruct (lin3xy4_cut.row_stateC k j K8 J Cb H) as [(st & U & G)|[A|[A|A]]];[|right;left;exact A|do 2 right;exact A|].
 - destruct st as [s|Sl f].
   + destruct G as (E & G). destruct (carryb s) eqn:Ec.
     * assert (Es:kindE k j=Reg Carry) by (rewrite <-E;destruct s as [s|];[destruct s;try discriminate Ec;reflexivity|discriminate Ec]).
       pose proof (proj1 (proj2 (proj2 G))) as Fc. rewrite Es in Fc. destruct Fc as (O & M4 & _ & Ch). left. exact (Wd (conj O (conj M4 Ch))).
     * left. exists (Old s). split;[exact U13|]. split;[exact E|]. split;[exact G|]. intros ->. discriminate Ec.
   + destruct G as (L & Fr). left. exists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) Sl T) (fun _=>f)). split;[exact U13|]. split;[exact (lin3xy4_rows.any_law n0 j Sl f (PeanoNat.Nat.lt_le_incl _ _ K) J4 L Fr)|]. split;[destruct L as (_ & _ & Tl & _);exact Tl|discriminate].
 - destruct (Z_le_gt_dec (15*chargeAt (dP (rD k j)) (price k j)) (352*top k j)) as [B|B].
   2:{ left. destruct A as ((Jm & M0 & Cap & _) & A2). destruct A2 as [A2|A2];[exfalso;lia|].
       assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
       pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J4) as (Rg & _). pose proof (proj1 Rg) as Big. pose proof (lin3h78_wide.ap_form _ Rg) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp.
       assert (Tp:(top k j=4^Z.of_nat (dP (rD k j)))%Z) by reflexivity. assert (E1:(4^Z.of_nat (dP (rD k j))=4*4^Z.of_nat (dP (rD k j)-1))%Z) by (rewrite <-Z.pow_succ_r by lia;f_equal;lia).
       assert (Yp:(0<=price k j)%Z) by (pose proof (past_ceiling k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia));lia).
       destruct (Z.leb_spec (15*chargeAt (dP (rD k j)) (price k j)) (472*top k j)) as [B2|B2].
       - unfold lin3xu2_core.lowered in A2. cbn [lin3xu2_seed.raise] in A2. change (0/4)%Z with 0%Z in A2. rewrite Z.sub_0_r,Tp in A2. rewrite Tp in B2. unfold lin3e772_index.chargeAt in A2,B2.
         pose proof (lin3xy4_cell.law_cell k j (PeanoNat.Nat.lt_le_incl _ _ K) J (lin3xi2_spent.date40 _ M0 ltac:(lia)) Yp A2 B2 Jm Ev M0 (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia) Z0)) as Lc.
         eexists (Any false (fun b T=>lawRow k j (lin3xu0_state.lim k j b) _ T) (fun _=>FV)). split;[exact U13|]. split;[exact (lin3xy4_rows.any_law n0 j _ FV (PeanoNat.Nat.lt_le_incl _ _ K) J4 Lc ltac:(intro M3;exfalso;change (rU k j mod 4=3) in M3;rewrite M0 in M3;discriminate M3))|].
         split;[destruct Lc as (_ & _ & Tl & _);exact Tl|discriminate].
       - exfalso. unfold lin3xu2_core.lowered in A2. cbn [lin3xu2_seed.raise] in A2. rewrite Tp in A2. unfold lin3e772_index.chargeAt,lin3e774_residue.scale in *. rewrite (Nat2Z.inj_succ (dP (rD k j))),Z.pow_succ_r in A2 by (clear - Big k;lia). lia. }
   left. destruct A as ((Jm & M0 & Cap & _) & _). apply Wd.
   assert (Ev:rU k j mod 2=0) by (pose proof (Nat.div_mod_eq (rU k j) 4);pose proof (Nat.div_mod_eq (rU k j) 2);pose proof (Nat.mod_upper_bound (rU k j) 2 ltac:(lia));lia).
   destruct (next_paid k j _ _ (rU k j) (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J4) ltac:(lia) (past_ceiling k j (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia))) as (Pd & Ma).
   split;[|exact (conj M0 B)]. split;[exact Ev|]. split;[exact Jm|]. split;[lia|]. split;[exact Cap|]. split;[exact (Z.le_lt_trans _ _ _ Cap Ta)|]. split;[exact Pd|]. split;[exact Ma|].
   exact (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J4 ltac:(lia) Z0).
Qed.
Section Cover.
(* the top three rows never carry: the last dates are 2, 3, 1 mod 4 *)

Section States.

End States.

End Cover.
End lin3xy4_cover.

Module lin3xy6_rows.
(* A list of rows walked by the child, each row in its own state.
   GoodK : lin3xx7_cover.GoodX (an old state, a leaning row, or a law) with the child's reading of the law's slot (lin3xy6_law.slot0) at every margin.
   low_state : the spent row at a high price has such a state. row_link : one row in any state is a link (lin3xy6_walk.link) from any front; after a
   Carry row the row is Paid with its deadline raised, from front FE. klast : the front behind a list of rows. *)
Import List lin3e41_tow lin3e42_fast lin3e9_unit lin3e20_zone lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover
 lin3xv4_state lin3ya6_lcover lin3xx7_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation GoodX := lin3xx7_cover.GoodX.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation cost := lin3xu0_level.cost.
Local Notation slot0 := lin3xy6_law.slot0.
Local Opaque lin3e227_upper.tollL lin3e9_unit.AP lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e570_row.rowPrice lin3e671_law.rootDate
 lin3e729_caller.returnFields.
Definition childRead k j (Sl:list lin3b2_rle.run->list lin3b2_rle.run) f : Prop := forall mg,rOK mg -> rOK (mg+1) -> exists gr,gr<=4*dP (rD k j)+13 /\ slot0 gr (4*dP (rD k j)+13) (dP (rD k j)) mg f Sl.
Definition GoodK k j (st:xstate) : Prop := GoodX k j st /\ match st with Law Sl f => lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j) /\ childRead k j Sl f | _ => True end.
Lemma good_old k j : GoodE k j -> GoodK k j (Old (kindE k j)).
Proof. intro G. split;[|exact Logic.I]. split;[exact (proj1 G)|exact (conj eq_refl G)]. Qed.
Theorem even_row k j : 7<=k -> j+4<=k -> 13<=rU k j -> S (rU k j)<rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> rU k j mod 2=0 -> (price k j<=AP (dP (rD k j)))%Z ->
 lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j).
Proof.
 intros K J U13 Jm Last Ev Cap.
 destruct (next_paid k j _ _ (rU k j) (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu0_row.row_is k j (PeanoNat.Nat.lt_le_incl _ _ K) J) ltac:(lia) (past_ceiling k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia))) as (Pd & Ma).
 assert (T:(price k j<rowToll k j)%Z) by (exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) J))).
 exact (conj Ev (conj Jm (conj (Nat.le_trans 12 13 _ ltac:(lia) U13) (conj Cap (conj T (conj Pd (conj Ma Last))))))).
Qed.
Theorem low_state k j : 7<=k -> j+4<=k -> 24<=rootDate k -> (forall i,j=S i -> 13<=rU k i) -> 13<=rU k j -> S (rU k j)<rM k j -> rU k j mod 2=0 -> (price k j<=AP (dP (rD k j)))%Z ->
 (352*4^Z.of_nat (dP (rD k j))<15*lin3e772_index.chargeAt (dP (rD k j)) (price k j))%Z -> lin3xx7_law.lowRoom k j -> exists st,GoodK k j st /\ xCarry st=false.
Proof.
 intros K J Cb H U13 Jm Ev Cap Hi Rm. pose proof (zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J Cb H) as Z0. pose proof (saved_pos k j (rM k j-1) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Z0) as Last.
 destruct (lin3xy6_law.low_law k j K J U13 Jm Last Ev Cap Hi Rm) as (Sl & Lf & Rd). exists (Law Sl (lin3xw4_link.deepFront (rU k j))). split;[|reflexivity].
 split;[|exact (conj (even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. pose proof (Nat.div_mod_eq (rU k j) 4). pose proof (Nat.div_mod_eq (rU k j) 2). lia.
Qed.
Definition knext k j (f:lin3f27_link.front) (st:xstate) : lin3f27_link.front := match st with
 | Old Lean => lin3xv4_link.leanFront (rU k j) | Old (Reg Carry) => FE | Old (Reg _) => kidF k j f | Law _ g => g end.
Fixpoint klast k (sts:nat->xstate) (j len:nat) (f:lin3f27_link.front) : lin3f27_link.front := match len with 0 => f | S len' => klast k sts (S j) len' (knext k j f (sts j)) end.
Definition room k j b := rowGrow (rD k j) (rR k j) (rU k j) (rM k j)+cost k j b.
Definition Raised k j b f st : Prop := b=true -> st=Old (Reg Paid) /\ f=FE /\ raisedOK k j.
Theorem row_link k j b st mg f lo hi : 7<=k -> j+4<=k -> GoodK k j st -> Raised k j b f st -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (knext k j f st) lo hi (room k j b) (xrowB k j b st).
Proof.
 intros K J (G & Rd) Rs M1 L64 Lo Hi. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3f10_guard.rOK;lia).
 assert (Lo':Z.to_nat (mg-536870912)+(Pnx (dP (rD k j))+37)<=lo) by lia. unfold room in *.
 destruct b.
 - destruct (Rs eq_refl) as (-> & -> & Rz). destruct G as (_ & E & (U13 & Gg & _ & _)). assert (Ne:~leans k j) by (intro L;rewrite (kindE_lean k j L) in E;discriminate E). rewrite (kindE_reg k j Ne) in E. injection E as E.
   pose proof (lin3ya4_car1.raised_link k j K J (Gg Ne) (eq_sym E) Rz mg lo hi M1 L64 Lo ltac:(unfold lin3xu0_level.cost in Hi;lia)) as L1.
   pose proof (lin3xu0_level.rowV_grow k j true Paid (PeanoNat.Nat.lt_le_incl _ _ K)) as Gr. pose proof (Gg Ne) as (_ & Fk & _). rewrite <-E in Fk. specialize (Gr Fk). cbn [lin3xu0_level.oldV] in Gr.
   pose proof (lin3v22_rows.mg_range [rowV k j true Paid] mg) as Mr. apply lin3xy6_walk.link_rows in L1. unfold rowV in *. cbv zeta in *.
   eexists. split;[|exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ ltac:(unfold lin3xu0_level.oldV in Gr;rewrite (lin3xu0_level.grow_one (rD k j) (rR k j) (rU k j) (rM k j)) in Gr;exact Gr) L1)].
   cbn [lin3f27_fold.rowsMg]. match goal with |- context[lin3f27_link.botMg ?v] => pose proof (lin3f27_fold.botMg_bound v) end. lia.
 - clear Rs. cbn [lin3xu0_level.cost] in *. unfold lin3xu0_level.cost in *. rewrite Nat.add_0_r in *. destruct st as [s|Sl f0].
   2:{ destruct G as (_ & Lf & _). destruct Rd as (Er & Rd). destruct (Rd mg R0 R1) as (gr & Gr & Sr). exists (mg+1)%Z. split;[lia|]. exact (lin3xy6_walk.law_link k j K J Sl f0 gr mg f lo hi Er Gr Sr R0 ltac:(unfold Pnx in Lo';lia) (Nat.le_trans _ _ _ Lo' (Nat.le_add_r _ _)) Hi). }
   destruct G as (_ & E & (U13 & Gg & Fe & _)). destruct (leans_dec k j) as [L|L].
   + rewrite (kindE_lean k j L) in E,Fe. subst s. exists (mg+1)%Z. split;[lia|]. exact (lin3xy6_walk.lean_link k j K J mg f lo hi Fe R0 R1 Lo' Hi).
   + rewrite (kindE_reg k j L) in E. subst s. pose proof (Gg L) as Gd. pose proof Gd as (_ & Fk & _).
     pose proof (lin3xu0_level.rowV_grow k j false (kindOf k j) (PeanoNat.Nat.lt_le_incl _ _ K) Fk) as Gr. unfold lin3xu0_level.oldV,lin3xu0_level.cost in Gr. rewrite lin3xu0_level.grow_one,Nat.add_0_r in Gr.
     destruct (kind_dec (kindOf k j) Carry) as [C|C].
     * exists (mg+1)%Z. split;[lia|]. rewrite C in *. cbn [knext xrowB erowB]. exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ Gr (lin3xy6_walk.carry_link k j K J mg f lo hi Fk R0 Lo' ltac:(lia))).
     * pose proof (lin3xw1_row.kid_link k j mg f lo hi K J Gd C M1 L64 Lo ltac:(unfold lin3xw1_row.kidV;lia)) as L1. apply lin3xy6_walk.link_rows in L1.
       pose proof (lin3v22_rows.mg_range [lin3xw1_row.kidV k j] mg) as Mr.
       exists (lin3f27_fold.rowsMg mg [lin3xw1_row.kidV k j]). split.
       { destruct (lin3xw1_row.kidV k j) as [[[[a1 a2] a3] a4] v]. cbn [lin3f27_fold.rowsMg]. pose proof (lin3f27_fold.botMg_bound v). lia. }
       assert (Kn:knext k j f (Old (Reg (kindOf k j)))=kidF k j f) by (cbn [knext];destruct (kindOf k j);try reflexivity;exfalso;exact (C eq_refl)). rewrite Kn.
       assert (Sz:lin3f27_fold.liftP (length [lin3xw1_row.kidV k j]) (dP (rD k j))=Pnx (dP (rD k j))) by reflexivity. rewrite Sz in L1.
       exact (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ _ _ _ Gr L1).
Qed.
Lemma klast_app k sts : forall a j b f,klast k sts j (a+b) f=klast k sts (j+a) b (klast k sts j a f).
Proof. induction a as [|a IH];intros j b f;[rewrite Nat.add_0_r;reflexivity|]. cbn [Nat.add klast]. rewrite IH. replace (S j+a) with (j+S a) by lia. reflexivity. Qed.
End lin3xy6_rows.

Module lin3xy6_raise.
(* The child reads an unpaid even row with its deadline raised by one, whatever slot it can read (lin3xy6_law.slot0), any row index. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation row_guards := lin3f26_generic.row_guards.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Theorem even_raised mg q s S0 f gr Rm : lin3xu0_walk.evenRow d r x m -> gr<=4*P+13 -> Rm<=4*P+13 -> lin3xy6_law.slot0 gr Rm P mg f S0 -> raisedOK k j -> rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+gr /\
  forall T,den (lin3xx7_law.lawRow k j (S m) S0 T) 0inf=o (den T 0inf).
Proof.
 intros Ev Gr Rmr Rd Rs R0 R1 Q Lo Lim St.
 assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx. pose proof (lin3ya2_lean.row_clear k j (S x) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 pose proof Ev as (E0 & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi. pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (F0:lin3e725_tag.pricesFit d r (S x) (x/2)) by (rewrite <-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)).
 assert (Gg:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> row_guards d r (S x) (x/2) (h1-S x)).
 { intros h1 L1 L2. rewrite <-Half in F0|-*. apply (lin3x04_lowrow.guards_first d r (S x) (h1-S x) Pl Rp F0).
   split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
   refine (lin3f58_keep.markers_from_last d r (S x) (h1-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _). intros _. replace (S x+(h1-S x)-1) with (h1-1) by lia. exact L2. }
 destruct (lin3ya4_again0.turns_raised k j K J mg q s X12 Jm Cl (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo m ltac:(clear - Jm;lia)) (Gg m Jm Last)) as (o1 & l1 & e1 & w & Run1 & M1 & W1 & W2 & D1);[|exact R0|exact Q|(clear - Jm Lim Wd;lia)|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gg (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv). }
 pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2. assert (H6:6<=x/2) by (apply Nat.div_le_lower_bound;lia).
 destruct (Rd w e1 ltac:(clear - H6 Jm Lo W1;lia) ltac:(clear - Jm Lim Rmr W2 X0 X2;lia) M1) as (o3 & l3 & e3 & Run3 & M3 & D3).
 do 2 eexists. exists e3,(w+gr). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[(clear - H6 Jm W1;lia)|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
End Row.
End lin3xy6_raise.

Module lin3ya4_wide0.
(* A row unpaid at a date 0 mod 4 for every price with 15 A <= 352 tops (lin3xy4_gate.wideRow), for the child.
   slot_wide : its slot, one gap, is read by the child's register (lin3xy6_law.slot0), any row. read_wide : the row; read_raised : the row with its
   deadline raised by one. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3e573_order lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation limit := lin3e714_train.limit.
Local Notation wideRow := lin3xy4_gate.wideRow.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Opaque lin3e93_sweep.p4 lin3e570_row.rowPrice lin3e729_caller.returnFields valueAt tollL lin3e659_bound.wideMarker lin3e671_law.rootDate
 lin3e554_source.initialUpper.
Local Notation slotB k j := (lin3e729_slots.slotRuns (dP (rD k j)) (lin3xu0_walk.bareSlot k j)).
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis W : wideRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Lemma gap_wide : exists h G,lin3xu0_walk.bareSlot k j=(h,G,None,None) /\ lin3e105_skel.rN G=3 /\ (lin3e93_sweep.p4 P<=Z.of_N G<=64*lin3e93_sweep.p4 (Pnx P))%Z.
Proof.
 destruct W as (Er & M4 & Ch). destruct Er as (Ev & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as R. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xi2_spent.date40 x M4 ltac:(lia)) as Y. set (t:=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)) in *.
 assert (Ym:(rowPrice d r x mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 pose proof (fun a A=>lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) A) as Early.
 destruct (lin3xv7_slot.edge_token P _ _ (rowPrice d r x) R D4 (Early (S t) ltac:(unfold t,lin3e565_seed.thirdDate in *;lia)) (Early (S (S t)) ltac:(unfold t,lin3e565_seed.thirdDate in *;lia)) Y0 Ym Ch) as (Gb & G3).
 pose proof (lin3f27_link.p4_nonneg P) as N0.
 do 2 eexists. split;[reflexivity|]. unfold lin3e768_pass.backGap. fold t. change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
 split;[|rewrite Z2N.id;[exact Gb|exact (Z.le_trans _ _ _ N0 (proj1 Gb))]].
 apply (lin3xu3_num.rN_of _ 3 ltac:(lia)). rewrite Z2N.id by exact (Z.le_trans _ _ _ N0 (proj1 Gb)). exact G3.
Qed.
Theorem slot_wide mg : rOK mg -> lin3xy6_law.slot0 1 1 P mg FE (slotB k j).
Proof.
 intros R0 y s Y Lim H. destruct gap_wide as (h0 & G & Sl & G3 & Gb). pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Big. set (Q:=Pnx P) in *.
 pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 pose proof (lin3f23_read.lift_any mg (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 assert (M0:(0<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 destruct (lin3e714_step.bank_marker (mg+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(clear - M0;lia) ltac:(clear - Mono Q S0;lia) ltac:(clear - Mono Q X1;lia) ltac:(unfold Q,Pnx in Y;(clear - Big Y;lia)) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];(clear - Gb Q S0;lia)) ltac:(clear - Gb Q;lia)) as (a & E & V).
 rewrite G3 in V. do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3f27_link.frontAt. cbn [lin3f27_link.fK lin3f27_link.fH]. replace (y+1) with (S y) by lia. exact V.
 - intro R. rewrite Sl. reflexivity.
Qed.
Lemma half_wide : S x/2=x/2.
Proof. destruct W as ((Ev & _) & _). exact (lin3xd7_spent.half_evenS x Ev). Qed.
Lemma law_carry b T : rowsRuns [rowV k j b Carry] T=lin3xx7_law.lawRow k j (lim k j b) (slotB k j) T.
Proof. unfold lin3xx7_law.lawRow,rowV. cbv zeta. cbn [lin3f27_fold.rowsRuns]. unfold lin3f27_link.rowRuns. rewrite half_wide. reflexivity. Qed.
Theorem read_wide mg fr y s : rOK mg -> 64<=y -> Z.to_nat (mg-536870912)+(Pnx P+37)<=y+(m-S x)*(P+3) -> y+(m-S x)*(P+3)+2*m+6<=limit P -> frontAt mg P fr y s ->
 exists obj len e y',lin3f79_base.StepOKL s obj len e /\ frontAt (mg+1) (Pnx P) FE y' e /\ y<=y'<=y+(m-S x)*(P+3)+x/2+2 /\
  forall T,den (rowsRuns [rowV k j false Carry] T) 0inf=obj (den T 0inf).
Proof.
 intros R0 Y64 Lo Hi H. pose proof (proj1 W) as Ev. assert (Jm:S x<m) by exact (proj1 (proj2 Ev)). pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)) as X2.
 destruct (lin3xy6_walk.even_walk k j K J Ev (slotB k j) FE 1 1 mg fr y y (slot_wide mg R0) R0 Y64 Lo ltac:(clear - Hi Jm X2;lia) y s (conj (le_n _) (le_n _)) H) as (o & l & e & y' & Run & M & B & D).
 exists o,l,e,y'. split;[exact Run|]. split;[exact M|]. split;[lia|]. intro T. rewrite law_carry. exact (D T).
Qed.
Theorem read_raised mg q s : raisedOK k j -> rOK mg -> rOK (mg+1) -> 64<=q -> Z.to_nat (mg-536870912)+(Pnx P+37)<=q+(m-x)*(P+3) -> q+(m-x)*(P+3)+2*m+4*P+13<=limit P -> frontAt mg P FE q s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) FE y e /\ q+(m-x)*(P+3)<=y+1 /\ y<=q+(m-x)*(P+3)+x/2+1 /\
  forall T,den (rowsRuns [rowV k j true Carry] T) 0inf=o (den T 0inf).
Proof.
 intros Rs R0 R1 Q Lo Hi H.
 destruct (lin3xy6_raise.even_raised k j K J mg q s (slotB k j) FE 1 1 (proj1 W) ltac:(lia) ltac:(lia) (slot_wide mg R0) Rs R0 R1 Q Lo Hi H) as (o & l & e & y & Run & M & B1 & B2 & D).
 exists o,l,e,y. split;[exact Run|]. split;[exact M|]. split;[exact B1|]. split;[exact B2|]. intro T. rewrite law_carry. exact (D T).
Qed.
End Row.
End lin3ya4_wide0.

Module lin3xz1_state.
(* The states of the rows when the exit front may depend on the raise.
     nx : bool -> front -> front: a row whose date is one before its deadline leaves F1 on another front than the same row with its deadline raised by one.
     The other clauses of AnyF, the lists and the costs are those of lin3xy4_state; old : its states;  old_any : its facts. *)
Import List lin3e221_loop lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e653_site lin3e617_path lin3e766_view lin3e766_roll.
Local Notation run := lin3b2_rle.run.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation estate := lin3xv4_state.estate.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation front := lin3f27_link.front.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation returnedRow := lin3e729_caller.returnedRow.
Local Notation walks := lin3e672_lean.walks.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow initialUpper.
Inductive xstate := Old (st:estate) | Any (c:bool) (Bd:bool->list run->list run) (nx:bool->front->front).
(* what a visit of row j hands to the runs above: nothing, or one visit of row j+1 at its own deadline *)
Definition Child k j (c:bool) (R U:list run) : Prop := if c then walks (dP (rD k (S j))) (rowIn (rD k (S j)) (rR k (S j)) (rM k (S j))) [] R [] U else U=R.
Definition AnyF k j (c:bool) (Bd:bool->list run->list run) (nx:bool->front->front) : Prop := let d:=rD k j in let r:=rR k j in let u:=rU k j in let m:=rM k j in let P:=dP d in
 u<m /\ 13<=u /\
 (forall A R U z c0,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> Child k j c R U -> A R u z c0 -> returnedRow d r u z [] ->
   exists dst,c0 -[tm]->* dst /\ A (Bd false U) m [] dst) /\
 (forall T,walks P (rowIn d r m) [] (Bd false T) [] (Bd true T)) /\
 (forall b fr lo hi,(b=true -> lin3xu0_state.raisedOK k j /\ fr<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(lin3e20_zone.Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)+4<=lin3e714_train.limit P ->
   lin3xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (nx b fr,3) lo hi (lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)) 1 (Bd b)) /\
 (c=true -> lin3xu0_state.raisedOK k (S j) /\ forall b f,nx b f<>FV) /\
 (j=0 -> forall T,lin3e716_fields.secondRear k (rootDate k) (Bd false T)) /\
 (u mod 4=3 -> forall b f,f<>F1 -> nx b f=F1).
Definition xCarry (st:xstate) : bool := match st with Old _ => false | Any c _ _ => c end.
Definition xFact k j (st:xstate) : Prop := match st with Old s => lin3xv4_state.eFact k j s /\ s<>Reg Carry | Any c Bd nx => AnyF k j c Bd nx end.
Definition xrowB k j (b:bool) (st:xstate) (T:list run) : list run := match st with Old s => lin3xv4_state.erowB k j b s T | Any _ Bd _ => Bd b T end.
Definition xrowG k j (b:bool) (st:xstate) : nat := match st with Old s => lin3xv4_state.erowG k j b s | Any _ _ _ => lin3f27_link.rowGrow (rD k j) (rR k j) (rU k j) (lin3xu0_state.lim k j b) end.
Definition xnext (b:bool) (f:front) (U:Z) (st:xstate) : front := match st with Old s => lin3xv4_state.enextS f U s | Any _ _ nx => nx b f end.
Fixpoint xrowsB k (j:nat) (b:bool) (us:list (Z*xstate)) (T:list run) : list run := match us with nil => T | (_,st)::us' => xrowB k j b st (xrowsB k (S j) (xCarry st) us' T) end.
Fixpoint xrowsG k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => xrowG k j b st+xrowsG k (S j) (xCarry st) us' end.
Fixpoint xFacts k (j:nat) (us:list (Z*xstate)) : Prop := match us with nil => True | (U,st)::us' => xFact k j st /\ Z.of_nat (rU k j)=U /\ 9<=rU k j /\ xFacts k (S j) us' end.
Fixpoint xcosts k (j:nat) (b:bool) (us:list (Z*xstate)) : nat := match us with nil => 0 | (_,st)::us' => lin3xu0_level.cost k j b+xcosts k (S j) (xCarry st) us' end.
Theorem xgrow n0 : let k:=level (S n0) in forall us,6<=k -> forall j b,xFacts k j us -> xrowsG k j b us<=lin3f27_fold.rowsGrow (List.map (lin3xu0_level.oldV k) (List.seq j (length us)))+xcosts k j b us.
Proof.
 intros k us K. induction us as [|[U st] us IH];intros j b F;[apply Nat.le_0_l|]. cbn [xFacts] in F. destruct F as (F0 & Fu & F9 & F).
 cbn [xrowsG length List.seq List.map xcosts]. pose proof (IH (S j) (xCarry st) F) as B.
 change (lin3xu0_level.oldV k j::List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))) with ([lin3xu0_level.oldV k j]++List.map (lin3xu0_level.oldV k) (List.seq (S j) (length us))).
 rewrite lin3xe2_rows.grow_app.
 assert (A:xrowG k j b st<=lin3f27_fold.rowsGrow [lin3xu0_level.oldV k j]+lin3xu0_level.cost k j b).
 { destruct st as [s|c0 B0 nx0].
   - pose proof (lin3xv4_prod.egrow n0 [(U,s)] K j b) as E. cbn [lin3xv4_state.eFacts lin3xv4_state.erowsG lin3xv4_prod.ecosts length List.seq List.map] in E. rewrite !Nat.add_0_r in E. exact (E (conj (proj1 F0) (conj Fu (conj F9 Logic.I)))).
   - cbn [xrowG]. unfold lin3xu0_level.oldV,lin3xu0_state.lim,lin3xu0_level.cost. cbv zeta. rewrite lin3xu0_level.grow_one.
     destruct (lin3xu0_row.date_stop k j K) as (Le & _). destruct b;[exact (lin3xu0_level.raise_grow _ _ _ _ Le)|rewrite Nat.add_0_r;apply le_n]. }
 lia.
Qed.
(* one more visit of any untied state at its deadline *)
Theorem raise_x k j st T : 6<=k -> j+4<=k -> rU k j<rM k j -> xFact k j st -> walks (dP (rD k j)) (rowIn (rD k j) (rR k j) (rM k j)) [] (xrowB k j false st T) [] (xrowB k j true st T).
Proof. intros K J Un F. destruct st as [s|c Bd nx];[exact (lin3xy4_raise.raise_state k j K J Un (lin3xx7_state.Old s) T (proj1 F))|exact (proj1 (proj2 (proj2 (proj2 F))) T)]. Qed.
Theorem three_site n c0 Bd nx R U c :
 let k:=level n in let x:=horizonX k in let y:=horizonY k in
 6<=k -> AnyF k 1 c0 Bd nx -> Child k 1 c0 R U ->
 callerState n (prefix2 k) (profile k 0) (amount k 0) R (thirdLength y) [] c ->
 exists dst,c -[tm]->* dst /\ beforeTwo n (Bd false U) dst.
Proof.
 intros k x y K Lf Up Start.
 pose proof Lf as (Jm & _ & Vis & _).
 pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 fold x y in X,Y.
 pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X))) as B.
 pose proof (first_links k x y (nextHeight k+3) K X Y (le_n _) 0 ltac:(lia)) as A.
 pose proof (root_limit n x K X) as V.
 pose proof (proj2 (third_room6 k (k-6) x y ltac:(lia) X Y)) as W.
 change (visits_left (k-6)<=thirdLength y) in W. pose proof (left_enough (k-6)).
 assert (Z0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);
    change (visits_left (k-6)<=(y-9)/4) in W;lia).
 set (d:=desc (thirdData k 0)). set (r:=base (thirdData k 0)).
 assert (F:forall i,thirdDate (thirdLength y)<=i<y -> rowFund d r i).
 { intros i L. change (rowFund (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) i).
   rewrite (start_regular k x ltac:(lia) X).
   pose proof (proj1 (proj2 Y)). exact (proj2 (fund_regular k x y i ltac:(lia) X Y ltac:(lia)) (proj2 L)). }
 destruct (return_caller n (prefix1 k) d r y (profile k 0) (amount k 0) R [] c Z0 (third_limit n x y K X Y) F Start)
    as (v & z & Path & St0 & Row).
 assert (D:due ([]++[(secondD k,initialUpper k)]) (thirdLength x)) by exact (conj (link_paid _ _ _ A) I).
 assert (Walk:walkingVisits (dP d) (rowIn d r) (thirdLength x) (callerState n (prefix1 k) d r)).
 { refine (walking_clock n ([]++[(secondD k,initialUpper k)]) _ _ _ x K X _ D).
   change (thirdDate (thirdLength x)<=x). exact (proj1 (third_tail x ltac:(lia))). }
 assert (OK:readyRow d r 2 y (thirdLength x)).
 { change (readyRow (d4K k 0 0 0) (nextBase (secondD k) (initialUpper k)) 2 y (thirdLength x)).
   rewrite (start_regular k x ltac:(lia) X). exact (ready_third k x y K X Y). }
 assert (Er:r=lin3xu0_row.rR k 1) by exact (start_regular k x ltac:(lia) X).
 change (lin3xu0_row.rD k 1) with d in Vis. rewrite <-Er in Vis. change (lin3xu0_row.rU k 1) with y in Vis. change (lin3xu0_row.rM k 1) with (thirdLength x) in Vis.
 destruct (Vis (callerState n (prefix1 k) d r) R U z v (clock_flexible _ _ _ _) Walk Up St0 Row) as (mid & Run & Out).
 destruct (return_caller n [] _ _ x d r _ [] mid ltac:(lia) V
    (fun i I=>regular_paid3 k x i ltac:(lia) X (proj2 I)) Out) as (dst & w & Move & End & Fields).
 exists dst. split;[exact (evstep_trans _ _ _ _ Path (evstep_trans _ _ _ _ Run Move))|].
 exists w. exact (conj End Fields).
Qed.
Theorem two_site n0 c0 Bd nx R U c : let n:=S n0 in let k:=level n in let C:=lin3e671_law.rootDate k in 6<=k -> AnyF k 0 c0 Bd nx -> Child k 0 c0 R U -> lin3e729_inner.beforeTwo n R c ->
 exists dst,c -[tm]->+ dst /\ lin3xi2_seed.atRootB n (Bd false U) dst.
Proof.
 intros n k C K Lf Up (z0 & Start & Row). pose proof (lin3e671_law.root_date k K) as F.
 pose proof (proj1 (lin3e668_law.final_bounds k C K F)) as J. pose proof (lin3e653_start.computed_second k K) as X.
 destruct (lin3e786_ready.second_ready k (lin3e653_start.horizonX k) (lin3e668_law.finalCall C) K X J) as [Stop Ready].
 pose proof Lf as (Jm & U13 & Vis & _ & _ & _ & Re & _). specialize (Re eq_refl U). fold k C in Re.
 set (m:=lin3e668_law.finalCall C) in *. set (x:=lin3e653_start.horizonX k) in *.
 change (lin3xu0_row.rU k 0) with x in Vis,Jm,U13. change (lin3xu0_row.rM k 0) with (S m) in *. change (lin3xu0_row.rD k 0) with (lin3e437_six.secondD k) in *. change (lin3xu0_row.rR k 0) with (lin3e554_source.initialUpper k) in *.
 assert (Begin:lin3e786_clock.endClock n C c R x z0 c).
 { unfold lin3e786_clock.endClock. cbv zeta. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct (Vis (lin3e786_clock.endClock n C c) R U z0 c (lin3e786_clock.end_flexible _ _ _) (lin3e786_clock.end_walking n C c K F) Up Begin Row) as (dst & _ & Out).
 unfold lin3e786_clock.endClock in Out. cbv zeta in Out. fold m in Out. rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. destruct Out as (Run & At).
 exists dst. split;[exact Run|]. split;[exact At|]. split;[|exact Logic.I].
 exact Re.
Qed.

Theorem old_any k j c Bd nx : lin3xy4_state.AnyF k j c Bd nx -> AnyF k j c Bd (fun _=>nx).
Proof.
 intros (A & B & C & D & E & F & G & H). split;[exact A|]. split;[exact B|]. split;[exact C|]. split;[exact D|]. split;[exact E|].
 split;[intro Y;destruct (F Y) as (F1' & F2);exact (conj F1' (fun _=>F2))|]. split;[exact G|]. exact (fun M _=>H M).
Qed.
End lin3xz1_state.

Module lin3xz1_grow.
(* the deck growth when any rows carry. *)
Import List lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3ya6_lcover.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation cost := lin3xu0_level.cost.
Local Opaque lin3e671_law.rootDate lin3e653_start.horizonX lin3e653_start.horizonY lin3e584_row.profile.
Fixpoint tot k a : nat := match a with 0 => 0 | S b => tot k b+cost k b true end.
Lemma tot_mono k a b : a<=b -> tot k a<=tot k b.
Proof. induction 1 as [|b _ IH];[apply le_n|]. cbn [tot]. lia. Qed.
Local Notation xcosts := lin3xz1_state.xcosts.
Definition rowsX k (sts:nat->lin3xz1_state.xstate) (j len:nat) : list (Z*lin3xz1_state.xstate) := List.map (fun i=>(Z.of_nat (rU k i),sts i)) (List.seq j len).
Lemma rowsX_S k sts j len : rowsX k sts j (S len)=(Z.of_nat (rU k j),sts j)::rowsX k sts (S j) len. Proof. reflexivity. Qed.
Lemma rowsX_len k sts j len : length (rowsX k sts j len)=len. Proof. unfold rowsX. rewrite List.map_length,List.seq_length. reflexivity. Qed.
Theorem costs_tot k sts z : (forall i,lin3xz1_state.xCarry (sts i)=true -> i<3+z -> S i<=z) -> forall len j b,j+len<=3+z -> (b=true -> 0<len -> j<=z) ->
 xcosts k j b (rowsX k sts j len)+tot k (Nat.min j (S z))<=tot k (S z).
Proof.
 intros Up. induction len as [|len IH];intros j b L B.
 - change (tot k (Nat.min j (S z))<=tot k (S z)). apply tot_mono. lia.
 - rewrite rowsX_S. cbn [lin3xz1_state.xcosts].
   assert (Cy:lin3xz1_state.xCarry (sts j)=true -> 0<len -> S j<=z) by (intros H _;apply Up;[exact H|lia]).
   pose proof (IH (S j) (lin3xz1_state.xCarry (sts j)) ltac:(lia) Cy) as G. destruct b.
   + specialize (B eq_refl ltac:(lia)). rewrite Nat.min_l by lia. rewrite Nat.min_l in G by lia. change (tot k (S j)) with (tot k j+cost k j true) in G. lia.
   + change (cost k j false) with 0. pose proof (tot_mono k (Nat.min j (S z)) (Nat.min (S j) (S z)) ltac:(lia)). lia.
Qed.
Lemma third_le u : 2*lin3e565_tail.thirdLength u<=u.
Proof. unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (u-9) 4). lia. Qed.
Theorem tot_small k a : 6<=k -> 24<=rootDate k -> a+4<=k -> tot k (S a)+rM k a<=2*dP (rD k a)+rootDate k.
Proof.
 intros K C2. induction a as [|a IH];intro A.
 - cbn [tot]. unfold lin3xu0_level.cost. pose proof (lin3xu0_row.row_wide k 0 K A) as W.
   assert (M:rM k 0<=rootDate k/4+1) by (change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k)));unfold lin3e668_law.finalCall;pose proof (Nat.Div0.div_le_mono (rootDate k-12) (rootDate k) 4 ltac:(lia));lia).
   pose proof (Nat.Div0.mul_div_le (rootDate k) 4). lia.
 - specialize (IH ltac:(lia)). change (tot k (S (S a))) with (tot k (S a)+cost k (S a) true). unfold lin3xu0_level.cost.
   rewrite (lin3xu0_row.row_next_size k a K ltac:(lia)). change (rM k (S a)) with (lin3e565_tail.thirdLength (rU k a)).
   destruct (lin3xu0_row.date_stop k a K) as (Le & _). pose proof (third_le (rU k a)). pose proof (lin3xu0_row.row_wide k a K ltac:(lia)). unfold Pnx. lia.
Qed.
Theorem grow_all n0 z sts b : level (S n0)=z+7 -> 0<=z -> 24<=rootDate (level (S n0)) -> (forall i,lin3xz1_state.xCarry (sts i)=true -> i<3+z -> S i<=z) ->
 16*xcosts (level (S n0)) 0 b (rowsX (level (S n0)) sts 0 (3+z))<=dP (lin3e584_row.profile (level (S n0)) (S z)).
Proof.
 intros Kz Z1 C2 Up. set (k:=level (S n0)) in *. assert (K:6<=k) by lia.
 pose proof (costs_tot k sts z Up (3+z) 0 b ltac:(lia) ltac:(intros;lia)) as A. pose proof (tot_small k z K C2 ltac:(lia)) as B.
 destruct (lin3xs4_rows.scale_big n0 z Kz Z1) as (_ & TC). fold k in TC.
 assert (S4:dP (lin3e584_row.profile k (S z))=Pnx (Pnx (Pnx (dP (rD k z))))).
 { rewrite (lin3xu0_row.row_size k z K ltac:(lia)). reflexivity. }
 rewrite S4 in TC|-*. change (tot k (Nat.min 0 (S z))) with 0 in A. unfold Pnx in *. lia.
Qed.
End lin3xz1_grow.

Module lin3xz1_pass.
(* The entry passes rows three and up, any list of states in which
     the row above a carrying row takes one more visit at its deadline (Raises). *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e642_pay lin3e642_call
 lin3e565_seed lin3e644_transfer lin3e647_price lin3e641_seed lin3e565_tail lin3e650_root lin3e573_guard lin3e601_four lin3e641_early lin3e650_pair
 lin3e648_initial lin3e648_rules lin3e653_find lin3e653_start lin3e666_tail lin3e674_clock lin3e729_caller lin3e729_ready lin3e763_chain
 lin3e763_facts lin3e764_frame lin3e764_clock lin3e653_site lin3e617_path lin3e729_row lin3e766_view lin3e766_roll lin3e765_back lin3e766_base
 lin3e767_four lin3xz1_state.
Local Notation ud := lin3xe2_rows.ud.
Local Notation md := lin3xe2_rows.md.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow lin3e39_inst.lamT lin3e35_kap.P0K lin3e554_source.initialUpper.
Definition Raises k j (st:xstate) : Prop := forall T,lin3e672_lean.walks (dP (lin3xu0_row.rD k j)) (rowIn (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) (lin3xu0_row.rM k j)) [] (xrowB k j false st T) [] (xrowB k j true st T).
Definition nextOK k (j:nat) (st:xstate) (us:list (Z*xstate)) : Prop :=
 xCarry st=true -> match us with (_,s)::_ => Raises k j s | nil => False end.
Lemma next_walk k j c us X : (c=true -> match us with (_,s)::_ => Raises k (S j) s | nil => False end) -> Child k j c (xrowsB k (S j) false us X) (xrowsB k (S j) c us X).
Proof. intro H. unfold Child. destruct c;[|reflexivity]. specialize (H eq_refl). destruct us as [|[U s] us];[contradiction|]. exact (H _). Qed.
Section Core.
Variables (n i:nat).
Let k := level n.
Hypothesis K : 6<=k.
Hypothesis Ik : i+7<=k.
Let d := profile k i.
Let r := amount k i.
Theorem pass_coreL D X c y U st us u m :
 md k i=m -> ud k i=u ->
 walkingVisits (dP d) (rowIn d r) m (callerState n D d r) ->
 priceStop d r m u -> readyRow d r (3+i) u m -> 9<=u ->
 (forall l,l<=thirdLength u -> lin3e583_block.routePaid d r l) ->
 (forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l) ->
 nextOK k (3+i) st us -> xFact k (S (S i)) st ->
 callerState n D d r (xrowsB k (3+i) false us X) u y c -> returnedRow d r u y [] ->
 exists dst,c -[tm]->* dst /\ callerState n D d r (xrowsB k (S (S i)) false ((U,st)::us) X) m [] dst.
Proof.
 intros Em Eu Walk Stop Ready U9 Route Fund Nx F Start Out. cbn [xrowsB]. destruct st as [s|c0 Bd nx].
 - destruct F as (F & Nc). assert (Nc':lin3xv4_state.eCarry s=false) by (destruct s as [s|];[destruct s;try reflexivity;exfalso;exact (Nc eq_refl)|reflexivity]).
   exact (lin3xv4_pass.coreE n i K Ik D _ c y s u m Em Eu Walk Stop Ready U9 Route Fund Nc' F Start Out).
 - pose proof (next_walk k (S (S i)) c0 us X Nx) as Up. cbn [xFact] in F. destruct F as (Jm & U13 & Vis & _).
   change (lin3xu0_row.rD k (S (S i))) with d in Vis. change (lin3xu0_row.rR k (S (S i))) with r in Vis. rewrite (lin3xu0_row.up_date k i),(lin3xu0_row.up_dead k i),Em,Eu in Vis.
   exact (Vis (callerState n D d r) _ _ y c (clock_flexible _ _ _ _) Walk Up Start Out).
Qed.
End Core.
Theorem pass_fourL n X0 c U0 st us :
 let k:=level n in 7<=k -> nextOK k 3 st us -> xFact k 2 st ->
 callerState n (windowRows k 0) (profile k 1) (amount k 1) (xrowsB k 3 false us X0) (indexAge k 0) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (xrowsB k 2 false ((U0,st)::us) X0) dst.
Proof.
 intros k K Nc F Start. set (R:=xrowsB k 3 false us X0) in Start. set (a:=k-7). assert (E:k=a+7) by (unfold a;lia).
 set (x:=horizonX k). set (y:=horizonY k). set (u:=fourthAge k).
 pose proof (computed_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as X. pose proof (computed_third k (PeanoNat.Nat.lt_le_incl _ _ K)) as Y. fold x y in X,Y.
 pose proof (proj2 (third_room k a x y E X Y)) as T.
 change (visits_left (S a)<=thirdLength y) in T.
 pose proof (proj1 (initial_rules k a 5 E)) as V.
 pose proof (fourth_limit n a x y E X Y) as H.
 pose proof (left_enough (S a)) as L.
 pose proof (provision_bounds k 0 _ _ (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (fourth_facts k a E)) (proj1 V)) as G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec (profile k 0) (amount k 0) (thirdLength y)) as P.
 change (priceStop (profile k 0) (amount k 0) (thirdLength y) u) in P.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) T G V H P) as (B & Small).
 pose proof (third_tail x ltac:(pose proof (proj1 (proj2 (second_before_root k x ltac:(lia) X)));lia)) as R0.
 assert (Y0:9<=y) by (pose proof (Nat.Div0.mul_div_le (y-9) 4);change (visits_left (S a)<=(y-9)/4) in T;lia).
 pose proof (third_tail y Y0) as Ty.
 pose proof (first_links k x y (nextHeight k+3) (PeanoNat.Nat.lt_le_incl _ _ K) X Y (le_n _)) as A.
 assert (Walk:walkingVisits (dP (profile k 0)) (rowIn (profile k 0) (amount k 0)) (thirdLength y)
   (callerState n (prefix2 k) (profile k 0) (amount k 0))).
 { refine (walking_clock n (prefix2 k) _ _ _ x (PeanoNat.Nat.lt_le_incl _ _ K) X _ _).
   - change (thirdDate (thirdDate (thirdLength y))<=x).
     pose proof (proj1 (proj2 Y)). unfold thirdDate in *. lia.
   - split.
     + intros i I. change (i<=thirdDate (thirdLength y)) in I.
       exact (link_paid _ _ _ (A 0 ltac:(lia)) i (Nat.le_trans _ _ _ I (Nat.le_trans _ _ _ (proj1 Ty) (proj1 (proj2 Y))))).
     + exact (conj (link_paid _ _ _ (A 1 ltac:(lia))) I). }
 assert (Fund:forall i,thirdDate (thirdLength u)<=i<u -> rowFund (profile k 0) (amount k 0) i).
 { intros i I. exact (proj1 (proj2 (proj2 V)) _ (proj2 (proj2 P) i (proj2 I))). }
 assert (U9:9<=u) by lia.
 destruct (return_caller n (prefix2 k) (profile k 0) (amount k 0) u (profile k 1) (amount k 1) R [] c U9
    Small Fund Start) as (v & z & Run & End & Out).
 pose proof (lin3e764_base.base_carry n 0 a E) as Fr. destruct Fr as (_ & _ & Due & _).
 change (windowRows k 0) with (prefix2 k++[(profile k 0,amount k 0)]) in Due.
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 destruct (pass_coreL n 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) (prefix2 k) X0 v z U0 st us u (thirdLength y) eq_refl eq_refl Walk P
    (ready_higher k 0 _ (S a) _ _ (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) (fourth_facts k a E) ltac:(auto)) U9 Route Fund Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
Theorem pass_upL n i X0 c U0 st us :
 let k:=level n in 6<=k -> S i+7<=k -> nextOK k (4+i) st us -> xFact k (S (S (S i))) st ->
 callerState n (windowRows k (S i)) (profile k (S (S i))) (amount k (S (S i))) (xrowsB k (4+i) false us X0) (indexAge k (S i)) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (xrowsB k (S (S (S i))) false ((U0,st)::us) X0) (indexAge k i) [] dst.
Proof.
 intros k K I Nc F Start. set (R:=xrowsB k (4+i) false us X0) in Start. set (a:=k-8-i). assert (E:k=S i+a+7) by (unfold a;lia).
 pose proof (carry_frame n i i (S a) ltac:(fold k;lia) (le_n i)) as Frame. fold k in Frame.
 pose proof (carry_frame n (S i) (S i) a ltac:(fold k;lia) (le_n _)) as Frame2. fold k in Frame2.
 unfold indexAge in *. cbn [ordinary] in Start,Frame2.
 destruct (ordinary k i) as [m site] eqn:Ord. cbn [fst] in Start |- *.
 destruct Frame as (L & H & U & V). destruct Frame2 as (_ & _ & Due & _).
 set (d:=profile k (S i)) in *. set (r:=amount k (S i)) in *.
 set (u:=limitAt d r m) in *.
 set (D:=windowRows k i). fold k D d r in H,U,V.
 pose proof (generated_facts k (S i) (S a) ltac:(lia) ltac:(lia)) as Fs.
 pose proof (profile_rules k (S i) _ _ _ 5 K ltac:(lia) Fs ltac:(lia)) as Rules.
 pose proof (provision_bounds k _ _ _ K (proj1 Fs) (proj1 Rules)) as G.
 fold d r in Rules,G.
 replace (bound_age (S a)) with (visits_left (S a)-1) in G by
   (change (S (bound_age (S a))-1=bound_age (S a));lia).
 pose proof (limit_spec d r m) as P. fold u in P.
 pose proof (left_enough (S a)) as T.
 destruct (cut_or_keep n _ _ _ _ _ _ 5 (visits_left (S a)) u ltac:(lia) L G Rules (proj1 V) P) as (B & Small).
 assert (Pay:forall l,thirdDate (thirdLength u)<=l<u -> rowFund d r l).
 { intros l Y. exact (proj1 (proj2 (proj2 Rules)) _ (proj2 (proj2 P) l (proj2 Y))). }
 pose proof (walking_clock n D (dP d) (rowIn d r) m (horizonX k) K (computed_second k K) H U) as Walk.
 assert (U9:9<=u) by lia.
 destruct (return_caller n D d r u _ _ R [] c U9 Small Pay Start) as (v & w & Run & End & Out).
 change (windowRows k (S i)) with (D++[(d,r)]) in Due.
 pose proof (lin3xu8_pass.due_last _ _ _ _ Due) as Route.
 assert (Em:md k (S i)=m) by (cbn [md];unfold indexAge;rewrite Ord;reflexivity).
 assert (Eu:ud k (S i)=u) by (unfold ud;rewrite Em;reflexivity).
 destruct (pass_coreL n (S i) K ltac:(lia) D X0 v w U0 st us u m Em Eu Walk P
    (ready_higher k (S i) _ (S a) _ _ K ltac:(lia) Fs ltac:(lia)) U9 Route Pay Nc F End Out) as (dst & Move & At).
 exists dst. exact (conj (evstep_trans _ _ _ _ Run Move) At).
Qed.
(* ---- the descent *)
Fixpoint linked k (j:nat) (us:list (Z*xstate)) : Prop := match us with
 | nil => True | (_,st)::us' => nextOK k (S j) st us' /\ linked k (S j) us' end.
Lemma linked_next k j U st us : linked k j ((U,st)::us) -> nextOK k (S j) st us.
Proof. intros (L & _). exact L. Qed.
Lemma linked_skip k us : forall i j,linked k j us -> linked k (j+i) (skipn i us).
Proof.
 induction us as [|[U st] us IH];intros i j L;[destruct i;exact Logic.I|]. destruct i as [|i];[rewrite Nat.add_0_r;exact L|].
 cbn [linked skipn] in L|-*. rewrite Nat.add_succ_r. exact (IH i (S j) (proj2 L)).
Qed.
Lemma facts_skip k us : forall i j,xFacts k j us -> xFacts k (j+i) (skipn i us).
Proof.
 induction us as [|[U st] us IH];intros i j F;[destruct i;exact Logic.I|]. destruct i as [|i];[rewrite Nat.add_0_r;exact F|].
 cbn [xFacts skipn] in F|-*. rewrite Nat.add_succ_r. exact (IH i (S j) (proj2 (proj2 (proj2 F)))).
Qed.
Lemma skip_cons {A} (l:list A) : forall i,i<length l -> exists a,skipn i l=a::skipn (S i) l.
Proof.
 induction l as [|b l IH];intros i L;[cbn in L;lia|]. destruct i as [|i];[exists b;reflexivity|]. exact (IH i ltac:(cbn in L;lia)).
Qed.
(* rows 3 .. i+2 passed: from row i+3's caller to row four's *)
Theorem descent_upL n z us X :
 let k:=level n in k=z+7 -> length us=S z -> linked k 2 us -> xFacts k 2 us ->
 forall i c,i<=z -> callerState n (windowRows k i) (profile k (S i)) (amount k (S i)) (xrowsB k (3+i) false (skipn (S i) us) X) (indexAge k i) [] c ->
 exists dst,c -[tm]->* dst /\ callerState n (windowRows k 0) (profile k 1) (amount k 1) (xrowsB k 3 false (skipn 1 us) X) (indexAge k 0) [] dst.
Proof.
 intros k Kz Ln L Fs i. induction i as [|i IH];intros c I Start.
 - exists c. split;[apply evstep_refl|exact Start].
 - destruct (skip_cons us (S i) ltac:(lia)) as ((U,st) & E).
   pose proof (linked_skip k us (S i) 2 L) as L1. pose proof (facts_skip k us (S i) 2 Fs) as F1. rewrite E in L1,F1. pose proof F1 as F2. cbn [xFacts] in F2. destruct F2 as (F0 & _ & _ & F2).
   destruct (pass_upL n i X c U st (skipn (S (S i)) us) ltac:(fold k;lia) ltac:(fold k;lia) (linked_next k (3+i) U st _ L1) F0 Start) as (mid & Run & At).
   rewrite <-E in At. destruct (IH mid ltac:(lia) At) as (dst & Move & Done).
   exists dst. split;[exact (evstep_trans _ _ _ _ Run Move)|exact Done].
Qed.
Theorem descentL n z us X c :
 let k:=level n in k=z+7 -> length us=S z -> linked k 2 us -> xFacts k 2 us ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) X (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ thirdStart n (xrowsB k 2 false us X) dst.
Proof.
 intros k Kz Ln L Fs Start.
 destruct (descent_upL n z us X Kz Ln L Fs z c (le_n z)) as (d1 & Run1 & At1).
 { rewrite skipn_all2 by lia. exact Start. }
 destruct us as [|[U st] us];[discriminate Ln|]. cbn [xFacts] in Fs. destruct Fs as (F0 & _ & _ & Fs). cbn [skipn] in At1.
 destruct (pass_fourL n X d1 U st us ltac:(fold k;lia) (linked_next k 2 U st us L) F0 At1) as (d2 & Run2 & At2).
 exists d2. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact At2].
Qed.
(* Rows three and up, any linked list of states *)
Theorem pass_all n z us X c :
 let k:=level n in k=z+7 -> length us=S (S z) -> linked k 1 us -> xFacts k 1 us ->
 callerState n (windowRows k z) (profile k (S z)) (amount k (S z)) X (indexAge k z) [] c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (xrowsB k 1 false us X) dst.
Proof.
 intros k Kz Ln L Fs Start. destruct us as [|[U3 s3] us];[discriminate Ln|]. cbn [length] in Ln.
 pose proof L as L0. cbn [linked] in L. destruct L as (Lh & L). cbn [xFacts] in Fs. destruct Fs as (F3 & _ & _ & Fs).
 destruct (descentL n z us X c Kz ltac:(lia) L Fs Start) as (d1 & Run1 & At1).
 assert (R2:exists d2,d1 -[tm]->* d2 /\ lin3e729_inner.beforeTwo n (xrowsB k 1 false ((U3,s3)::us) X) d2).
 { cbn [xrowsB]. destruct s3 as [s|c0 Bd nx].
   - destruct F3 as (F3 & Nc). destruct s as [s|].
     + exact (lin3xu8_three.third_any n _ d1 s ltac:(fold k;lia) ltac:(intro H;rewrite H in Nc;exact (Nc eq_refl)) F3 At1).
     + exact (lin3xv4_three.third_lean n _ d1 ltac:(fold k;lia) F3 At1).
   - exact (three_site n c0 Bd nx _ _ d1 ltac:(fold k;lia) F3 (next_walk k 1 c0 us X (linked_next k 1 U3 _ us L0)) At1). }
 destruct R2 as (d2 & Run2 & At2). exists d2. exact (conj (evstep_trans _ _ _ _ Run1 Run2) At2).
Qed.
End lin3xz1_pass.

Module lin3xz2_num.
(* The row above a row that ends over its ceiling at a date 0 mod 4 is over its toll at its deadline.
   three_marks : four markers multiply a value at marker 0 by at least 81 (lin3exv_rows.row_mass_at, muL l = 4l-3 >= 3l).
   up_base     : rU k j < rM k j, rU k j = 0 mod 4 -> 4^P' <= 3 x the value at marker 0 of row j+1 at rM k (j+1) (lin3exv_dates.extra_row, lin3exv_edge.four_between).
   up_pays     : so row j+1 is over its toll there (81/3 > 11).   three_free : row three (j = 1) is then not tied at all, k >= 8.
   tie_pays    : so a tied row j+1 pays.  Any row (pinch, fold, child: the rows of lin3xu0_row). *)
Local Open Scope Z_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rM := lin3xu0_row.rM.
Local Notation rU := lin3xu0_row.rU.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation dP := lin3e41_tow.dP.
Local Opaque lin3e227_upper.tollL.
Lemma gain_marks l M : 3<=l -> (4<=M)%nat -> 81*gainAt l M 0<=gainAt l M 4.
Proof.
 intros L HM. unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (4+Z.of_nat (M-4)) by lia. rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 change (Z.of_nat 4) with 4. replace (81*l^4) with ((3*l)^4) by ring. apply Z.pow_le_mono_l. lia.
Qed.
Theorem three_marks k j M : (6<=k)%nat -> (j+4<=k)%nat -> (4<=M)%nat -> 81*valueAt (rD k j) (rR k j) M 0<=valueAt (rD k j) (rR k j) M 4.
Proof.
 intros K J HM. pose proof (lin3xu0_row.row_is k j K J) as R.
 pose proof (lin3exv_rows.row_mass_at k j _ _ M 0 R ltac:(lia)) as E1. pose proof (lin3exv_rows.row_mass_at k j _ _ M 4 R HM) as E2.
 pose proof (lin3w11_mass.massR_pos k j ltac:(lia)) as W. pose proof (lin3w11_mass.lam_big (S j)) as L. pose proof (proj1 (lin3exv_rows.kap_small k (S j) K)) as Kp.
 assert (L3:3<=lamT (S j)) by lia. pose proof (gain_marks (lamT (S j)) M L3 HM) as G. clear L R.
 revert E1 E2 G W L3 Kp. generalize (lamT (S j)) (lin3w11_mass.massR k j) (lin3e39_inst.kapT k (S j)) (valueAt (rD k j) (rR k j) M 0) (valueAt (rD k j) (rR k j) M 4).
 intros l w kp v v'. generalize (gainAt l M 0) (gainAt l M 4). intros g g' E1 E2 G W L Kp.
 assert (A:81*(g*w)<=g'*w) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia). rewrite <-E1,<-E2 in A.
 apply (Z.mul_le_mono_pos_l _ _ (l-1));lia.
Qed.
Theorem up_base k j : (6<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat ->
 4^Z.of_nat (dP (rD k (S j)))<=3*valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 0.
Proof.
 intros K J M4 Lt. pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) ltac:(lia)) as F49.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K (lin3xu0_row.row_is k j K ltac:(lia)) (lin3xu0_row.row_is k (S j) K J) M4 ltac:(lia)) as Lk.
 change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk. destruct (lin3exv_edge.four_between k (S j) _ _ K Lk) as [F _].
 pose proof (lin3xv6_kind.past_ceiling k j K ltac:(lia) Lt) as G. unfold lin3xv6_kind.top,lin3xv6_kind.price in G. rewrite (lin3xu0_row.row_size k j K ltac:(lia)) in G.
 rewrite (lin3xu0_row.row_size k (S j) K J). change (lin3e38_lvl.PL k (S (S (S j)))) with (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j)))).
 assert (E4:4^Z.of_nat (lin3e20_zone.Pnx (lin3e38_lvl.PL k (S (S j))))=65536*(4^Z.of_nat (lin3e38_lvl.PL k (S (S j))))^4) by exact (lin3h78_sharp.pow_next (lin3e38_lvl.PL k (S (S j)))).
 rewrite E4. destruct (lin3xw7_link.scales k j K J) as (_ & _ & _ & _ & _ & X1).
 pose proof (proj1 (lin3exv_law.mm_big _ (lin3w11_mass.lam_big (S j)))) as Mb.
 set (m:=lin3exv_law.mm (lamT (S j))) in *.
 set (v0:=valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 0) in *. set (x:=rowPrice (rD k j) (rR k j) (rU k j)) in *.
 set (X:=4^Z.of_nat (lin3e38_lvl.PL k (S (S j)))) in *. change (2^41) with 2199023255552 in Mb. clearbody m v0 x X. clear Lk E4.
 assert (C:(m-2)*(262144*X^3)*X<=(m-2)*(262144*X^3)*(8*x)) by (apply Z.mul_le_mono_nonneg_l;[nia|lia]).
 assert (X4:X<=X^3) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 replace (X^4) with (X^3*X) by ring. set (Y:=X^3*X) in *. assert (D:X<=Y) by (unfold Y;nia).
 replace ((m-2)*(262144*X^3)*X) with ((m-2)*(262144*Y)) in C by (unfold Y;ring).
 replace ((m-2)*(262144*X^3)*(8*x)) with (8*((m-2)*(262144*X^3)*x)) in C by ring.
 assert (B:(m-2)*(32768*Y)<=m*(v0+65*X)) by lia. clear C F.
 destruct (Z_lt_le_dec v0 (22000*Y)) as [N|N];[exfalso|lia].
 assert (B2:m*(v0+65*X)<=m*(22065*Y)) by (apply Z.mul_le_mono_nonneg_l;lia). nia.
Qed.
Theorem up_pays k j : (6<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat ->
 tollL (dP (rD k (S j)))<=rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j)).
Proof.
 intros K J M4 Lt. pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) ltac:(lia)) as F49.
 assert (M8:(8<=rM k (S j))%nat) by (cbn [lin3xu0_row.rM];unfold lin3e565_tail.thirdLength;apply (Nat.div_le_lower_bound (rU k j-9) 4 8);lia).
 pose proof (up_base k j K J M4 Lt) as B. pose proof (three_marks k (S j) (rM k (S j)) K J ltac:(lia)) as V.
 assert (V2:valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) 4<=rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j))).
 { change (rowPrice (rD k (S j)) (rR k (S j)) (rM k (S j))) with (valueAt (rD k (S j)) (rR k (S j)) (rM k (S j)) (rM k (S j)/2)).
   assert (4<=rM k (S j)/2)%nat by (apply Nat.div_le_lower_bound;lia).
   apply lin3e573_order.mark_order;[exact (proj1 (lin3xu0_row.row_is k (S j) K J))|exact (lin3xw7_link.cap_nn k (S j) K J)|first [lia|apply Nat.Div0.div_le_upper_bound;lia]..]. }
 pose proof (lin3x04_spent.toll_eleven _ (lin3xu0_row.row_reg k (S j) K J)) as T.
 assert (X0:0<4^Z.of_nat (dP (rD k (S j)))) by (apply Z.pow_pos_nonneg;lia). lia.
Qed.
(* row three is never tied above a row two that ends at a date 0 mod 4: its deadline is above 800, its unit of growth only 2^300 *)
Lemma lam_two : 3<=lamT 2<2^600. Proof. split;[vm_compute;discriminate|vm_compute;reflexivity]. Qed.
Lemma gain_back l M : 3<=l<2^600 -> (800<=M)%nat -> gainAt l M 0<=gainAt l (M-1) ((M-1)/2).
Proof.
 intros (L & Lu) HM. set (j:=((M-1)/2)%nat). assert (J:(399<=j)%nat) by (unfold j;apply Nat.div_le_lower_bound;lia).
 assert (J2:(j<=M-1)%nat) by (unfold j;apply Nat.Div0.div_le_upper_bound;lia).
 unfold gainAt,lin3e27_geo.muL. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l.
 replace (Z.of_nat (M-0)) with (1+Z.of_nat j+Z.of_nat (M-1-j)) by lia. rewrite !Z.pow_add_r by (clear - HM J j;lia). rewrite Z.pow_1_r.
 apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
 assert (A:l<=3^Z.of_nat j) by (apply (Z.le_trans _ (3^399));[apply (Z.le_trans _ (2^600));[lia|vm_compute;discriminate]|apply Z.pow_le_mono_r;lia]).
 apply (Z.le_trans _ (3^Z.of_nat j*l^Z.of_nat j));[apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear - L;lia)|exact A]|].
 rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. lia.
Qed.
Lemma three_free9 k : (9<=k)%nat -> (rU k 0 mod 4=0)%nat -> (rU k 0<rM k 0)%nat -> (rU k 1<rM k 1)%nat.
Proof.
 intros K M4 Lt. pose proof (lin3xw3_top.untied_big k 0 ltac:(lia) (lin3xw9_top.natlow k ltac:(lia)) (lin3xw9_top.nat_up k K) ltac:(lia) Lt) as Big.
 assert (HM:(800<=rM k 1)%nat) by (change (rM k 1) with ((rU k 0-9)/4)%nat;apply (Nat.div_le_lower_bound (rU k 0-9) 4 800);lia).
 pose proof (up_base k 0 ltac:(clear - K;lia) ltac:(clear - K;lia) M4 Lt) as B. pose proof (lin3xu0_row.row_is k 1 ltac:(lia) ltac:(lia)) as R.
 pose proof (lin3exv_rows.row_mass_at k 1 _ _ (rM k 1) 0 R ltac:(lia)) as E1.
 pose proof (lin3exv_rows.row_mass_at k 1 _ _ (rM k 1-1) ((rM k 1-1)/2) R ltac:(apply Nat.Div0.div_le_upper_bound;lia)) as E2.
 pose proof (gain_back (lamT 2) (rM k 1) lam_two HM) as G. pose proof (lin3w11_mass.massR_pos k 1 ltac:(lia)) as W. pose proof lam_two as L.
 pose proof (lin3xu0_row.row_money k 1 ltac:(clear - K;lia)) as My.
 assert (P:valueAt (rD k 1) (rR k 1) (rM k 1) 0<=rowPrice (rD k 1) (rR k 1) (rM k 1-1)).
 { change (rowPrice (rD k 1) (rR k 1) (rM k 1-1)) with (valueAt (rD k 1) (rR k 1) (rM k 1-1) ((rM k 1-1)/2)). clear B R My.
   revert E1 E2 G W L. generalize (lamT 2) (lin3w11_mass.massR k 1) (lin3e39_inst.kapT k 2) (gainAt (lamT 2) (rM k 1) 0) (gainAt (lamT 2) (rM k 1-1) ((rM k 1-1)/2)) (valueAt (rD k 1) (rR k 1) (rM k 1) 0) (valueAt (rD k 1) (rR k 1) (rM k 1-1) ((rM k 1-1)/2)).
   intros l w kp g g' v v' E1 E2 G W (L & _). assert (H:g*w<=g'*w) by (apply Z.mul_le_mono_nonneg_r;(clear - G W;lia)). rewrite <-E1,<-E2 in H. apply (Z.mul_le_mono_pos_l _ _ (l-1));lia. }
 assert (X0:0<4^Z.of_nat (dP (rD k 1))) by (apply Z.pow_pos_nonneg;(clear;lia)).
 rewrite (lin3xu0_row.date_is k 1 ltac:(clear - K;lia)). pose proof (lin3xw3_top.limit_most (rD k 1) (rR k 1) (rM k 1) (rM k 1-1) ltac:(clear - B My P;lia)). lia.
Qed.
Theorem three_free k : (8<=k)%nat -> (rU k 0 mod 4=0)%nat -> (rU k 0<rM k 0)%nat -> (rU k 1<rM k 1)%nat.
Proof. intros K M L. destruct (Nat.eq_dec k 8) as [->|Ne];[exfalso;rewrite (proj1 lin3xw9_top.dates8) in M;discriminate M|exact (three_free9 k ltac:(lia) M L)]. Qed.
Theorem tie_pays k j : (6<=k)%nat -> (S j+4<=k)%nat -> (rU k j mod 4=0)%nat -> (rU k j<rM k j)%nat -> rU k (S j)=rM k (S j) ->
 tollL (dP (rD k (S j)))<=rowPrice (rD k (S j)) (rR k (S j)) (rU k (S j)).
Proof. intros K J M4 Lt E. rewrite E. exact (up_pays k j K J M4 Lt). Qed.
End lin3xz2_num.

Module lin3ya4_list0.
(* A list of rows walked by the child; the row above a carry is in any state that takes the visit.
   The states are lin3xz1_state.xstate: Old s, or Any c Bd nx (carries c, runs Bd, exit front nx b f: b = the deadline is raised by one, f = the entry
   front).
   Walked k j b f st : the child's register walks the row, deadline raised (b) or not, from front f to cnext k j b f st (lin3xy6_walk.link; growth
   lin3xy6_rows.room; a raised row may use rM k j places of the limit more).
   ChildOK k j st : Walked with its own deadline from any front. ChildUp k j st : Walked with the deadline raised by one, from any front but FV.
   cnext : a raised old row leaves on the front it has when entered on FE (a tied one too: after its one turn the entry front is gone).
   CarryC k i sts : the row above row i takes one more visit at its deadline (lin3xz1_pass.Raises) and is walked with that deadline from whatever front
   row i leaves. Nothing is asked of its date or price.
   ShortState k j : what a row one short of its deadline has to give: a state of the row with these walks; if it carries, its date is 0 mod 4.
   rows_linkC : the walk of a list of such rows; Sl is a place in the limit for the raised deadlines. *)
Import List lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xz1_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsX := lin3xz1_grow.rowsX.
Local Notation oldV := lin3xu0_level.oldV.
Local Notation room := lin3xy6_rows.room.
Definition cnext k j (b:bool) (f:lin3f27_link.front) (st:xstate) : lin3f27_link.front := match st with
 | Old Lean => lin3xv4_link.leanFront (rU k j) | Old (Reg Carry) => FE | Old (Reg _) => lin3xw1_row.kidF k j (if b then FE else f) | Any _ _ nx => nx b f end.
Fixpoint clast k (sts:nat->xstate) (j:nat) (b:bool) (len:nat) (f:lin3f27_link.front) : lin3f27_link.front := match len with 0 => f | S len' => clast k sts (S j) (xCarry (sts j)) len' (cnext k j b f (sts j)) end.
Definition Walked k j (b:bool) (f:lin3f27_link.front) (st:xstate) : Prop := forall mg lo hi,(1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx (dP (rD k j))+37)<=lo -> hi+room k j b+4+(if b then rM k j else 0)<=limit (dP (rD k j)) ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' (dP (rD k j)) (Pnx (dP (rD k j))) f (cnext k j b f st) lo hi (room k j b) (xrowB k j b st).
Definition ChildOK k j (st:xstate) : Prop := forall f,Walked k j false f st.
Definition ChildUp k j (st:xstate) : Prop := forall f,f<>lin3f27_link.FV -> Walked k j true f st.
Definition CarryC k i (sts:nat->xstate) : Prop := lin3xz1_pass.Raises k (S i) (sts (S i)) /\ forall b f,Walked k (S i) true (cnext k i b f (sts i)) (sts (S i)).
Definition ShortState k j : Prop := exists st,xFact k j st /\ ChildOK k j st /\ (raisedOK k j -> ChildUp k j st) /\ (xCarry st=true -> rU k j mod 4=0).
Definition grewC k sts j b len := rowsGrow (List.map (oldV k) (List.seq j len))+xcosts k j b (rowsX k sts j len).
Lemma grewC_S k sts j b len : grewC k sts j b (S len)=room k j b+grewC k sts (S j) (xCarry (sts j)) len.
Proof. unfold grewC,room,lin3xy6_rows.room. rewrite lin3xz1_grow.rowsX_S. cbn [List.seq List.map xcosts]. unfold lin3xu0_level.oldV at 1. cbn [lin3f27_fold.rowsGrow]. lia. Qed.
Theorem rows_linkC k sts : 7<=k -> forall Sl len j b f mg lo hi,j+len+3<=k -> (forall i,j<=i<j+len -> ChildOK k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> CarryC k i sts /\ rM k (S i)<=Sl) -> (0<len -> Walked k j b f (sts j) /\ (b=true -> rM k j<=Sl)) -> (1<=mg)%Z -> 64<=lo ->
 Z.to_nat (mg+2*Z.of_nat len-536870912)+(liftP len (dP (rD k j))+37)<=lo -> hi+grewC k sts j b len+4+Sl<=limit (dP (rD k j)) ->
 exists mg',(mg<=mg'<=mg+2*Z.of_nat len)%Z /\ link mg mg' (dP (rD k j)) (liftP len (dP (rD k j))) f (clast k sts j b len f) lo hi (grewC k sts j b len) (xrowsB k j b (rowsX k sts j len)).
Proof.
 intros K Sl. induction len as [|len IH];intros j b f mg lo hi Ln G Ca Rs M1 L64 Lo Hi.
 - exists mg. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ 0);[lia|]. exact (lin3xy6_walk.link_none mg _ f lo hi).
 - rewrite grewC_S in Hi|-*. rewrite lin3xz1_grow.rowsX_S. cbn [xrowsB clast lin3f27_fold.liftP] in *. pose proof (lin3v22_rows.le_liftP len (Pnx (dP (rD k j)))) as LL.
   destruct (Rs ltac:(lia)) as (Rw & Rl).
   destruct (Rw mg lo hi M1 L64 ltac:(lia) ltac:(destruct b;[specialize (Rl eq_refl)|];lia)) as (m1 & B1 & L1).
   destruct len as [|len].
   + exists m1. split;[lia|]. apply (lin3xy6_walk.link_grow _ _ _ _ _ _ _ _ (room k j b));[lia|]. cbn [lin3xz1_grow.rowsX List.seq List.map xrowsB clast lin3f27_fold.liftP]. exact L1.
   + assert (Nx:0<S len -> Walked k (S j) (xCarry (sts j)) (cnext k j b f (sts j)) (sts (S j)) /\ (xCarry (sts j)=true -> rM k (S j)<=Sl)).
     { intros _. destruct (xCarry (sts j)) eqn:Ec;[|split;[exact (G (S j) ltac:(lia) _)|discriminate]]. destruct (Ca j (le_n _) ltac:(lia) Ec) as ((_ & W) & Ls). exact (conj (W b f) (fun _=>Ls)). }
     pose proof (lin3xu0_row.row_next_size k j (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Sz. pose proof (lin3f27_link.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM.
     destruct (IH (S j) (xCarry (sts j)) (cnext k j b f (sts j)) m1 lo (hi+room k j b) ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) Nx ltac:(lia) L64 ltac:(rewrite Sz;lia) ltac:(rewrite Sz;lia)) as (m2 & B2 & L2).
     rewrite Sz in L2. exists m2. split;[lia|]. exact (lin3xy6_walk.link_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L1 L2).
Qed.
(* The entry's side *)
Lemma linkedC k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ lin3xz1_pass.Raises k (S i) (sts (S i))) -> lin3xz1_pass.linked k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [lin3xz1_pass.linked]. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 intro C. destruct (H j ltac:(lia) C) as (A & B). destruct len as [|len];[lia|]. rewrite lin3xz1_grow.rowsX_S. exact B.
Qed.
Lemma factsC k sts len : forall j,(forall i,j<=i<j+len -> xFact k i (sts i) /\ 9<=rU k i) -> xFacts k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [xFacts]. destruct (H j ltac:(lia)) as (A & B). split;[exact A|]. split;[reflexivity|]. split;[exact B|]. apply IH. intros i I. exact (H i ltac:(lia)).
Qed.
End lin3ya4_list0.

Module lin3zf0_dates.
(* The last three dates at level 7: 840 (paid), 207 (tie), 49 (tie). *)
Definition X7 : Z := lin3y03_num.scaleT 7.
Lemma cut7 : lin3w48_fast.cutE (lin3w48_fast.direct 7 X7 0) 840 845 X7=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma final7 : lin3xu0_row.rM 7 0=845.
Proof.
 pose proof (proj1 lin3e697_seven.root_seven) as E.
 assert (G:forall k,lin3xu0_row.rM k 0=S (lin3e668_law.finalCall (lin3e671_law.rootDate k))) by (intro;reflexivity). rewrite G,E,lin3e728_ends.final_call_seven. reflexivity.
Qed.
Lemma toll_row k : lin3e786_switch.secondToll k=true -> (lin3xv6_kind.rowToll k 0<=lin3xv6_kind.price k 0)%Z.
Proof. unfold lin3e786_switch.secondToll. cbv zeta. intro H. exact (proj1 (Z.leb_le _ _) H). Qed.
Lemma date0 : lin3xu0_row.rU 7 0=840 /\ (lin3xv6_kind.rowToll 7 0<=lin3xv6_kind.price 7 0)%Z.
Proof.
 pose proof cut7 as T. rewrite lin3w48_fast.cut_e in T.
 destruct (lin3w12_level.cut_facts 7 0 (Z.to_nat 840) (Z.to_nat 845) 840 845 X7 ltac:(clear;lia) (lin3y03_num.scale_ok 7) ltac:(clear;lia) ltac:(clear;lia) T) as (h & E & S0 & H1 & _).
 assert (G:forall k,lin3xu0_row.rU k 0=lin3e653_start.horizonX k) by (intro;reflexivity). destruct (lin3w11_rows.second_cut 7 h ltac:(clear;lia) S0 H1) as (A & _ & Pd & _).
 split;[rewrite G,A,<-E;clear;lia|]. exact (toll_row 7 Pd).
Qed.
Lemma low7 j u : 1<=j<=2 -> lin3w11_rows.safeN 7 j u -> S u<=lin3xu0_row.rM 7 j -> S u<=lin3xu0_row.rU 7 j.
Proof.
 intros J P M. rewrite (lin3xu0_row.date_is 7 j ltac:(lia)). apply lin3xw3_top.limit_ge;[exact M|].
 intros h H. exact (lin3xu0_row.row_safe 7 j u ltac:(lia) ltac:(lia) P h ltac:(lia)).
Qed.
Lemma date1 : lin3xu0_row.rU 7 1=207 /\ lin3xu0_row.rM 7 1=207.
Proof.
 assert (M:lin3xu0_row.rM 7 1=207) by (rewrite lin3xw9_eight.rM_S,(proj1 date0);reflexivity). split;[|exact M].
 pose proof (lin3xw3_top.date_le 7 1 ltac:(lia)) as U. pose proof (lin3xw9_base.safe_top1 1) as S. change (1+6) with 7 in S.
 pose proof (low7 1 206 ltac:(lia) S ltac:(lia)). lia.
Qed.
Lemma date2 : lin3xu0_row.rU 7 2=49 /\ lin3xu0_row.rM 7 2=49.
Proof.
 assert (M:lin3xu0_row.rM 7 2=49) by (rewrite lin3xw9_eight.rM_S,(proj1 date1);reflexivity). split;[|exact M].
 pose proof (lin3xw3_top.date_le 7 2 ltac:(lia)) as U. pose proof (lin3xw9_base.safe_top0 2) as S. change (2+5) with 7 in S.
 pose proof (low7 2 48 ltac:(lia) S ltac:(lia)). lia.
Qed.
End lin3zf0_dates.

Module lin3ze1_cover.
(* The rows of a pinch or fold level, each in a state that fits it, for the arrival at any root.
   tnext : lin3xz1_state.xnext, but a tied row with its deadline raised leaves on frontOf (lin3ze1_read.tieNx), whatever front it is entered on. GoodT k
   j st : the state st fits row j; a carrying state has date 0 mod 4.
   up_any : the row above a carrying row, tied or not, takes the extra visit, and its raised runs read from every front the carrying row leaves (k >= 9).
   rows_cover, rows_cover_again : arrival and rows for every root, for any Gap with "every row j + 5 <= k has a state or Gap k j". *)
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lean
 lin3ya6_lcover lin3xx7_cover lin3xz1_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation FV := lin3f27_link.FV.
Local Notation liftP := lin3f27_fold.liftP.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3xv4_link.walkB.
Local Notation RowsL := lin3xv4_prod.RowsL.
Local Notation again := lin3ya6_three.again.
Local Notation rowsX := lin3xz1_grow.rowsX.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields lin3e653_start.horizonX
 lin3e653_start.horizonY.
Local Notation Untied k j := (rU k j<rM k j).
Lemma date_le k j : 6<=k -> rU k j<=rM k j. Proof. intro K. exact (proj1 (lin3xu0_row.date_stop k j K)). Qed.
Lemma tied_kind k j : Untied k j -> kindOf k j<>Tie. Proof. intros L H. pose proof (proj1 (tie_kind _ _) H). lia. Qed.
(* The exit of a row *)
Definition tnext (b:bool) (f:lin3f27_link.front) (U:Z) (st:xstate) : lin3f27_link.front := match st with Old (Reg Tie) => lin3ze1_read.tieNx (lin3w12_level.slotOf U) b f | _ => xnext b f U st end.
Lemma tnext_plain f U st : tnext false f U st=xnext false f U st. Proof. destruct st as [[s|]|c Bd nx];[destruct s|..];reflexivity. Qed.
Lemma tnext_untied b f U st : st<>Old (Reg Tie) -> tnext b f U st=xnext b f U st. Proof. intro N. destruct st as [[s|]|c Bd nx];[destruct s|..];try reflexivity. destruct (N eq_refl). Qed.
Fixpoint tlast (b:bool) (f:lin3f27_link.front) (us:list (Z*xstate)) : lin3f27_link.front := match us with nil => f | (U,st)::us' => tlast (xCarry st) (tnext b f U st) us' end.
(* One row and its state *)
Definition GoodT k j (st:xstate) : Prop := 13<=rU k j /\ match st with Old s => s=kindE k j /\ GoodE k j /\ s<>Reg Carry
 | Any c Bd nx => AnyF k j c Bd nx /\ (price k j<rowToll k j)%Z /\ (c=true -> rU k j mod 4=0) end.
Lemma factY k j st : GoodT k j st -> xFact k j st.
Proof. intros (_ & G). destruct st as [s|c Bd nx];[destruct G as (E & G & N);subst s;exact (conj (proj1 (proj2 (proj2 G))) N)|exact (proj1 G)]. Qed.
Definition RX (k j:nat) (b:bool) (st:xstate) (f:lin3f27_link.front) : Prop := forall lo hi,Z.to_nat (10+Z.of_nat j-536870912)+(Pnx (dP (rD k j))+39)<=lo -> hi+xrowG k j b st+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (tnext b f (Z.of_nat (rU k j)) st,3) lo hi (xrowG k j b st) 1 (xrowB k j b st).
Lemma rx_old k j b f : RW k j b f -> b=false \/ rU k j<>rM k j -> RX k j b (Old (kindE k j)) f.
Proof.
 intros R H lo hi Lo Hi. assert (E:tnext b f (Z.of_nat (rU k j)) (Old (kindE k j))=xnext b f (Z.of_nat (rU k j)) (Old (kindE k j))).
 { destruct H as [->|N];[apply tnext_plain|]. apply tnext_untied. intro H. injection H as H. unfold kindE in H. destruct (leanb k j);[discriminate H|]. injection H as H. exact (N (proj1 (tie_kind _ _) H)). }
 rewrite E. exact (R lo hi Lo Hi).
Qed.
Lemma rx_any k j b c Bd nx f : AnyF k j c Bd nx -> (b=true -> raisedOK k j /\ f<>FV) -> RX k j b (Any c Bd nx) f.
Proof. intros (_ & _ & _ & _ & W & _) Rs lo hi Lo Hi. exact (W b f lo hi Rs Lo Hi). Qed.
Lemma rx_plain k j st f : 6<=k -> j+4<=k -> GoodT k j st -> RX k j false st f.
Proof. intros K J G. destruct st as [s|c Bd nx];destruct G as (_ & A & G);[subst s;exact (rx_old _ _ _ _ (rw_plain k j f K J (proj1 G)) (or_introl eq_refl))|apply (rx_any k j false c Bd nx f A);discriminate]. Qed.
(* the rows of any untied state with its deadline raised by one *)
Theorem rx_raise k j st f : 6<=k -> j+4<=k -> GoodT k j st -> Untied k j -> raisedOK k j -> f<>FV -> RX k j true st f.
Proof.
 intros K J G0 Un Rs Nf. pose proof (factY k j _ G0) as F0. destruct st as [s|c Bd nx];[|exact (rx_any k j true c Bd nx f F0 (fun _=>conj Rs Nf))].
 destruct G0 as (_ & Es & Gd & _). subst s. apply rx_old;[|right;clear -Un;lia]. destruct F0 as (F0 & Nc). destruct (leans_dec k j) as [L|L];[exact (lin3xy0_row.rw_lean_any k j K J f Gd L Rs Nf)|].
 pose proof (kindE_reg k j L) as E. destruct (kind_dec (kindOf k j) Paid) as [P|P].
 - apply (lin3xy0_row.rw_tall k j K J f Gd);[rewrite E,P;reflexivity|exact Rs|exact Nf].
 - rewrite E in F0,Nc. cbn [eFact] in F0. pose proof (tied_kind k j Un) as T1.
   assert (Ls:lin3ya6_gone.lowS (kindOf k j)=true) by (unfold kindOf in P,T1|-*;destruct (rU k j=?rM k j);[exfalso;exact (T1 eq_refl)|];destruct (rowToll k j<=?price k j)%Z;[exfalso;exact (P eq_refl)|];destruct (Nat.odd (rU k j));[reflexivity|];destruct (rU k j mod 4=?2);reflexivity).
   exact (rw_link k j true f _ E (lin3ya6_gone.raise_low k j K J (kindOf k j) _ f Ls F0 eq_refl Rs Nf)).
Qed.
Theorem factsX k sts : forall len j,(forall i,j<=i<j+len -> GoodT k i (sts i)) -> xFacts k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j G;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [xFacts]. pose proof (G j ltac:(lia)) as Gj.
 split;[exact (factY k j _ Gj)|]. split;[reflexivity|]. split;[pose proof (proj1 Gj);lia|]. apply IH. intros i I. apply G. lia.
Qed.
Lemma tlast_app us vs : forall b f,exists b1 f1,tlast b f (us++vs)=tlast b1 f1 vs.
Proof. induction us as [|[U st] us IH];intros b f;[exists b,f;reflexivity|]. exact (IH _ _). Qed.
Lemma rowsX_app k sts j a b : rowsX k sts j (a+b)=rowsX k sts j a++rowsX k sts (j+a) b.
Proof. unfold lin3xz1_grow.rowsX. rewrite List.seq_app,List.map_app. reflexivity. Qed.
(* The row above a carrying row *)
Definition CarryOK k i (sts:nat->xstate) : Prop := lin3xz1_pass.Raises k (S i) (sts (S i)) /\ forall b f,RX k (S i) true (sts (S i)) (tnext b f (Z.of_nat (rU k i)) (sts i)).
Theorem up_any k j sts : 9<=k -> S j+4<=k -> GoodT k j (sts j) -> xCarry (sts j)=true -> GoodT k (S j) (sts (S j)) -> CarryOK k j sts.
Proof.
 intros K J G0 Ec G. assert (K7:6<=k) by lia. unfold CarryOK. destruct (sts j) as [s|c Bd nx];[discriminate Ec|]. cbn [xCarry] in Ec. subst c. destruct G0 as (_ & A & _ & B). pose proof (B eq_refl) as M4.
 pose proof (proj1 A) as Lt. destruct (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 A))))) eq_refl) as (Rs & Nv). cbn [tnext xnext].
 destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|E].
 2:{ assert (Un:Untied k (S j)) by (pose proof (date_le k (S j) K7);lia). split;[intro T;exact (raise_x k (S j) _ T K7 J Un (factY k (S j) _ G))|intros b f;exact (rx_raise k (S j) _ _ K7 J G Un Rs (Nv b f))]. }
 destruct j as [|j];[exfalso;pose proof (lin3xz2_num.three_free k ltac:(clear -K;lia) M4 Lt);lia|].
 pose proof (lin3xz2_num.tie_pays k (S j) K7 J M4 Lt E) as Pd. destruct G as (U13 & G). destruct (sts (S (S j))) as [s|c Bd' nx'];[|exfalso;pose proof (proj1 (proj1 G));lia].
 destruct G as (Es & _). subst s. split.
 - intro T. rewrite (tie_reg k (S (S j)) E). apply (lin3xz2_row.tie_visit k (S (S j)) K7 J ltac:(lia) E). rewrite <-E. exact Pd.
 - intros b f lo hi Lo Hi. rewrite (tie_reg k (S (S j)) E) in Hi|-*. exact (lin3ze1_read.tie_reads_any k (S (S j)) (nx b f) lo hi K7 J ltac:(lia) E U13 Pd Rs (Nv b f) Lo Hi).
Qed.
Theorem rowsW_walk k sts : 6<=k -> forall len j b f,j+len+3<=k -> (forall i,j<=i<j+len -> GoodT k i (sts i)) ->
 (forall i,j<=i -> S i<j+len -> xCarry (sts i)=true -> CarryOK k i sts) -> (0<len -> RX k j b (sts j) f) ->
 forall lo hi,Z.to_nat (10+Z.of_nat (j+len)-536870912)+(liftP len (dP (rD k j))+39)<=lo -> hi+xrowsG k j b (rowsX k sts j len)+4<=limit (dP (rD k j)) ->
 walkB (10+Z.of_nat j)%Z (dP (rD k j)) (f,3) (tlast b f (rowsX k sts j len),3) lo hi (xrowsG k j b (rowsX k sts j len)) len (xrowsB k j b (rowsX k sts j len)).
Proof.
 intro K. induction len as [|len IH];intros j b f Ln G Ca Rw lo hi Lo Hi;[exact (lin3xv4_state.walk_none _ _ _ _ _)|].
 rewrite lin3xz1_grow.rowsX_S in Hi|-*. cbn [xrowsG xrowsB tlast] in Hi|-*. set (st:=sts j) in *. set (f1:=tnext b f (Z.of_nat (rU k j)) st) in *.
 pose proof (Rw ltac:(lia)) as R0. unfold RX in R0. fold f1 in R0.
 destruct len as [|len].
 - unfold lin3xz1_grow.rowsX in *. cbn [List.seq List.map xrowsG xrowsB tlast lin3f27_fold.liftP] in *. rewrite Nat.add_0_r in *. apply R0;[lia|exact Hi].
 - assert (R1:RX k (S j) (xCarry st) (sts (S j)) f1).
   { destruct (xCarry st) eqn:Ec;[|exact (rx_plain k (S j) _ f1 K ltac:(lia) (G (S j) ltac:(lia)))].
     destruct (Ca j (le_n _) ltac:(lia) Ec) as (_ & P1). exact (P1 b f). }
   pose proof (IH (S j) (xCarry st) f1 ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i I1 I2=>Ca i ltac:(lia) ltac:(lia)) (fun _=>R1)) as W1.
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in W1.
   pose proof (lin3i49_form.limit_mono (dP (rD k j)) (Pnx (dP (rD k j))) ltac:(unfold Pnx;lia)) as LM. pose proof (lin3i49_form.lift_le (S len) (Pnx (dP (rD k j)))) as LL.
   change (liftP (S (S len)) (dP (rD k j))) with (liftP (S len) (Pnx (dP (rD k j)))) in Lo.
   change (S (S len)) with (1+S len). refine (lin3xv4_state.walk_app _ _ _ (f1,3) _ lo (lo+2*S len) hi _ _ 1 _ _ _ eq_refl _ _).
   + apply R0;[lia|lia].
   + replace (10+Z.of_nat j+Z.of_nat 1)%Z with (10+Z.of_nat (S j))%Z by lia. change (liftP 1 (dP (rD k j))) with (Pnx (dP (rD k j))). apply W1;[replace (S j+S len) with (j+S (S len)) by lia;exact Lo|lia].
Qed.
Lemma linkedW k sts len : forall j,(forall i,j<=i<j+len -> xCarry (sts i)=true -> S i<j+len /\ CarryOK k i sts) -> lin3xz1_pass.linked k j (rowsX k sts j len).
Proof.
 induction len as [|len IH];intros j H;[exact Logic.I|]. rewrite lin3xz1_grow.rowsX_S. cbn [lin3xz1_pass.linked]. split;[|apply IH;intros i I E;destruct (H i ltac:(lia) E) as (A & B);split;[lia|exact B]].
 intro C. destruct (H j ltac:(lia) C) as (A & (B & _)). destruct len as [|len];[lia|]. rewrite lin3xz1_grow.rowsX_S. exact B.
Qed.
(* topD7 : the last three dates, 7 included: the first only tie or paid *)
Definition topD (k:nat) : Prop := rU k (k-6) mod 4=3 /\ rU k (k-5) mod 4=1 /\ (rU k (k-7)=rM k (k-7) \/ lin3xv6_cover.paid k (k-7)) /\ rU k (k-5)=rM k (k-5).
Lemma topD7 k : 7<=k -> topD k /\ rU k 0<>rM k 0.
Proof.
 intro K. destruct (le_lt_dec 8 k) as [K8|K8].
 - split;[exact (proj2 (lin3xw9_top.top_dates k K8))|pose proof (lin3xy1_near.two_far k K8);lia].
 - assert (E:k=7) by lia. subst k. pose proof lin3zf0_dates.date0 as (A0 & P0). pose proof lin3zf0_dates.final7 as M0. pose proof lin3zf0_dates.date1 as (A1 & M1). pose proof lin3zf0_dates.date2 as (A2 & M2).
   assert (Ne:rU 7 0<>rM 7 0) by (rewrite A0,M0;clear;lia).
   unfold topD. replace (7-7) with 0 by (clear - A0 M0 Ne;lia). replace (7-6) with 1 by lia. replace (7-5) with 2 by lia. rewrite A1,A2,M2.
   split;[|exact Ne]. split;[reflexivity|]. split;[reflexivity|]. split;[right;exact (conj Ne P0)|reflexivity].
Qed.
Section Cover.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 0<=z.
Hypothesis Rg : k mod 4=2 \/ k mod 4=3.
Definition CleanT (sts:nat->xstate) : Prop := (forall i,i<3+z -> GoodT k i (sts i)) /\ (forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) /\ (forall j,j<3+z -> xCarry (sts j)=true -> CarryOK k j sts) /\
 rU k 0<>rM k 0 /\ topD k.
Lemma low_carry i st : topD k -> GoodT k i st -> xCarry st=true -> i<3+z -> S i<=z.
Proof.
 intros (D1 & D2 & D3 & _) (_ & G) Ec I. destruct st as [s|c Bd nx];[discriminate Ec|]. cbn [xCarry] in Ec. destruct G as (Q & Pl & M). specialize (M Ec). pose proof (proj1 Q) as Q1.
 replace (k-7) with z in * by lia. replace (k-6) with (S z) in * by lia. replace (k-5) with (S (S z)) in * by lia.
 destruct (Nat.eq_dec i z) as [->|];[exfalso;destruct D3 as [E3|(_ & E3)];lia|]. destruct (Nat.eq_dec i (S z)) as [->|];[lia|]. destruct (Nat.eq_dec i (S (S z))) as [->|];[(clear - D2 M;lia)|]. lia.
Qed.
(* The gap, an argument *)
Variable Gap : nat->nat->Prop.
Hypothesis Row : forall j,j+5<=k -> (forall i,j=S i -> 13<=rU k i) -> (exists st,GoodT k j st) \/ Gap k j.
Definition GapAt : Prop := exists j,j+5<=k /\ Gap k j.
Theorem all_statesW len : len+4<=k -> (exists sts,forall i,i<len -> GoodT k i (sts i)) \/ GapAt.
Proof.
 induction len as [|len IH];intro Ln;[left;exists (fun _:nat=>Old Lean);intros i I;lia|]. destruct (IH ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 assert (H:forall i,len=S i -> 13<=rU k i) by (intros i ->;exact (proj1 (G i ltac:(lia)))). assert (J:len+5<=k) by lia.
 destruct (Row len J H) as [(st & F)|A];[|right;exists len;exact (conj J A)].
 left. exists (fun i=>if i=?len then st else sts i). intros i I. destruct (Nat.eqb_spec i len) as [->|Ne];[exact F|apply G;lia].
Qed.
Theorem clean_orW : (exists sts,CleanT sts) \/ GapAt.
Proof.
 assert (K:7<=k) by (rewrite Kz;clear;lia). assert (K9:1<=z -> 9<=k) by (intro Zp;pose proof (m2 n0 z Kz Rg Zp);lia). destruct (topD7 k K) as (D & T).
 destruct (all_statesW (3+z) ltac:(lia)) as [(sts & G)|G];[|right;exact G].
 
 assert (N:forall i,xCarry (sts i)=true -> i<3+z -> S i<=z) by (intros i E I;exact (low_carry i (sts i) D (G i I) E I)).
 left. exists sts. split;[exact G|]. split;[exact N|]. split;[|exact (conj T D)].
 intros j J E. pose proof (N j E J) as Lo. exact (up_any k j sts (K9 ltac:(lia)) ltac:(lia) (G j J) E (G (S j) ltac:(lia))).
Qed.
Section States.
Variable sts : nat->xstate.
Hypothesis Cl : CleanT sts.
Local Notation rows := (rowsX k sts 0 (3+z)).
Theorem pass_upsX : lin3xv4_entry.PassL n0 z (xrowsB k 1 false (rowsX k sts 1 (2+z))).
Proof.
 pose proof Cl as (G & N & A & _). intros R c Start.
 assert (Lk:lin3xz1_pass.linked k 1 (rowsX k sts 1 (2+z))) by (apply linkedW;intros i I E;pose proof (N i E ltac:(lia));split;[lia|exact (A i ltac:(lia) E)]).
 exact (lin3xz1_pass.pass_all n z (rowsX k sts 1 (2+z)) R c Kz (lin3xz1_grow.rowsX_len k sts 1 (2+z)) Lk (factsX k sts (2+z) 1 (fun i I=>G i ltac:(lia))) Start).
Qed.
Lemma headX b X : xrowsB k 0 b rows X=xrowB k 0 b (sts 0) (xrowsB k 1 (xCarry (sts 0)) (rowsX k sts 1 (2+z)) X).
Proof. change (3+z) with (S (2+z)). rewrite lin3xz1_grow.rowsX_S. reflexivity. Qed.
Theorem entry_any c Bd nx us : AnyF k 0 c Bd nx -> (c=true -> match us with (_,s)::_ => lin3xz1_pass.Raises k 1 s | nil => False end) -> lin3xv4_entry.PassL n0 z (xrowsB k 1 false us) ->
 EntryBL n0 z (fun X=>Bd false (xrowsB k 1 c us X)).
Proof.
 intros Lf Ab Ps src Start Nx. pose proof (m7 n0 z Kz) as K. destruct (two_mapL n0 z Kz Z1 _ src Ps Nx) as (mid & X & R1 & Top & Bt).
 destruct (two_site n0 c Bd nx _ _ mid K Lf (lin3xz1_pass.next_walk k 0 c us X Ab) Bt) as (root & R2 & At).
 exists root,X. split;[exact (progress_trans _ _ _ _ R1 R2)|exact (conj Top At)].
Qed.
Lemma tie_no : kindOf k 0<>Tie. Proof. intro H. exact (proj1 (proj2 (proj2 (proj2 Cl))) (proj1 (tie_kind _ _) H)). Qed.
Theorem clean_entryX : EntryBL n0 z (xrowsB k 0 false rows).
Proof.
 pose proof pass_upsX as Ps. pose proof Cl as (G & N & A & T & _). pose proof (m7 n0 z Kz) as K. pose proof (G 0 ltac:(lia)) as G0.
 apply (ext_B n0 z _ _ (fun X=>eq_sym (headX false X))). pose proof (factY k 0 _ G0) as F0. pose proof (fun E=>A 0 ltac:(lia) E) as A0. destruct (sts 0) as [s|c Bd nx].
 - destruct G0 as (_ & Es & _). subst s. destruct F0 as (F0 & Nc). cbn [xrowB xCarry]. destruct (leans_dec k 0) as [L|L].
   + rewrite (kindE_lean k 0 L) in F0|-*. exact (entry_lean n0 z Kz Z1 _ F0 Ps).
   + rewrite (kindE_reg k 0 L) in F0,Nc|-*. cbn [eFact erowB] in F0|-*.
     apply (entry_plainL n0 z Kz Z1 _ _ (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no (fun H=>Nc (f_equal Reg H)) F0) Ps).
 - cbn [xrowB xCarry] in A0|-*. apply (entry_any c Bd nx (rowsX k sts 1 (2+z)) F0);[|exact Ps].
   intro E. change (2+z) with (S (S z)). rewrite lin3xz1_grow.rowsX_S. exact (proj1 (A0 E)).
Qed.
(* The last front. *)
Lemma last_ok b f : tlast b f rows<>FV.
Proof.
 pose proof Cl as (G & N & A & T & (D1 & D2 & D3 & D4)). pose proof (m7 n0 z Kz) as K. replace (3+z) with ((2+z)+1) by lia. rewrite rowsX_app. destruct (tlast_app (rowsX k sts 0 (2+z)) (rowsX k sts (0+(2+z)) 1) b f) as (b1 & g & ->). rewrite Nat.add_0_l.
 change 1 with (S 0). rewrite !lin3xz1_grow.rowsX_S. unfold lin3xz1_grow.rowsX. cbn [tlast List.seq List.map].
 replace (k-5) with (2+z) in * by lia.
 assert (Ox:sts (2+z)=Old (kindE k (2+z))).
 { pose proof (G (2+z) ltac:(lia)) as Q. destruct (sts (2+z)) as [s|c Bd g0];destruct Q as (_ & Q & _);[subst s;reflexivity|exfalso]. pose proof (proj1 Q). lia. }
 pose proof (proj1 (G (2+z) ltac:(lia))) as Uc.
 assert (S2:lin3w12_level.slotOf (Z.of_nat (rU k (2+z)))=0) by (unfold lin3w12_level.slotOf;pose proof (Nat.div_mod_eq (rU k (2+z)) 4);pose proof (Z.div_mod (Z.of_nat (rU k (2+z))-9) 4 ltac:(clear;lia));pose proof (Z.mod_pos_bound (Z.of_nat (rU k (2+z))-9) 4 ltac:(clear;lia));(clear - D2 H H1;lia)).
 rewrite Ox,(tie_reg k (2+z) D4). cbn [tnext]. unfold lin3ze1_read.tieNx. rewrite S2. destruct b1,g;discriminate.
Qed.

(* The rows, row two's walk given. *)
Theorem clean_rowsX b f : RX k 0 b (sts 0) f -> RowsL n0 z f (xrowsB k 0 b rows).
Proof.
 intros Rw. pose proof Cl as (G & N & A & _). pose proof (m7 n0 z Kz) as K.
 assert (Fs:xFacts k 0 rows) by (apply factsX;intros i I;apply G;lia).
 pose proof (rowsW_walk k sts K (3+z) 0 b f ltac:(lia) (fun i I=>G i ltac:(lia)) (fun i _ I E=>A i ltac:(lia) E) (fun _=>Rw)) as W.
 exists (xrowsG k 0 b rows),3,(tlast b f rows). split;[exact (last_ok b f)|]. split.
 - rewrite (lin3xu0_level.old_rows k z K). pose proof (xgrow n0 rows K 0 b Fs) as Gr. rewrite lin3xz1_grow.rowsX_len in Gr. pose proof (lin3xz1_grow.grow_all n0 z sts b Kz Z1 (c24 n0 z Kz) N) as Sm. lia.
 - intros lo hi Lo Hi. change (10+Z.of_nat 0)%Z with 10%Z in W. change (dP (rD k 0)) with (Pnx (lin3e223_place.upperP k)) in W.
   apply W;[rewrite (lin3i48_shape.scale_top k z);replace (10+Z.of_nat (0+(3+z)))%Z with (13+Z.of_nat z)%Z by lia;exact Lo|lia].
Qed.
(* row two once more *)
Theorem againX : C mod 4=3 -> forall X,again k (xrowsB k 0 false rows X) (xrowsB k 0 true rows X).
Proof.
 intros M Y. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. pose proof Cl as (G & N & A & T & _). pose proof (G 0 ltac:(lia)) as G0. pose proof (factY k 0 _ G0) as F0.
 rewrite !(headX _ Y). destruct (sts 0) as [s|c Bd nx].
 2:{ destruct F0 as (_ & _ & _ & R & _). eexists. eexists. split;[exact (R _)|reflexivity]. }
 destruct G0 as (_ & Es & _). subst s. destruct F0 as (F0 & Nc). cbn [xrowB xCarry]. destruct (leans_dec k 0) as [L|L].
 - rewrite (kindE_lean k 0 L) in F0|-*. exact (lean_again n0 z Kz Z1 _ F0).
 - rewrite (kindE_reg k 0 L) in F0,Nc|-*. cbn [eFact erowB] in F0|-*. assert (Nc':kindOf k 0<>Carry) by (intro H;exact (Nc (f_equal Reg H))).
   exact (plain_again n0 z Kz _ _ _ M ltac:(lia) (lin3xu0_arr.head_law n0 z Kz Z1 (kindOf k 0) tie_no Nc' F0) (lin3ya6_rows.raised_law n0 z Kz Z1 (kindOf k 0) M tie_no Nc' F0)).
Qed.
Theorem raiseX : raisedOK k 0 -> RX k 0 true (sts 0) FE.
Proof.
 intro Rs. pose proof (m7 n0 z Kz) as K. pose proof Cl as (G & _ & _ & T & _). apply (rx_raise k 0 _ FE K ltac:(lia) (G 0 ltac:(lia)));[pose proof (date_le k 0 K);lia|exact Rs|discriminate].
Qed.
End States.
Theorem rows_cover : (exists B,EntryBL n0 z B /\ forall f,RowsL n0 z f B) \/ GapAt.
Proof.
 destruct clean_orW as [(sts & Cl)|G];[left|right;exact G]. exists (xrowsB k 0 false (rowsX k sts 0 (3+z))). split;[exact (clean_entryX sts Cl)|]. intro f. apply (clean_rowsX sts Cl false f).
 apply rx_plain;[exact (m7 n0 z Kz)|pose proof (m7 n0 z Kz);lia|exact (proj1 Cl 0 ltac:(lia))].
Qed.
(* The occupied root at C = 3 mod 4: row two's deadline raised by one. *)
Theorem rows_cover_again : C mod 4=3 -> (contact k<=15*4^Z.of_nat (lin3e223_place.upperP k))%Z ->
 (exists B B1,EntryAgainL n0 z B B1 /\ RowsL n0 z FE B1) \/ GapAt.
Proof.
 intros M X. pose proof (m7 n0 z Kz) as K. pose proof (lin3x05_shape.root_big n z Kz) as BC. destruct clean_orW as [(sts & Cl)|G];[left|right;exact G].
 pose proof (lin3ya6_gone.raised_two k K M ltac:(lia) X) as Rs.
 exists (xrowsB k 0 false (rowsX k sts 0 (3+z))),(xrowsB k 0 true (rowsX k sts 0 (3+z))).
 split;[exact (with_again n0 z _ _ (clean_entryX sts Cl) (againX sts Cl M))|exact (clean_rowsX sts Cl true FE (raiseX sts Cl Rs))].
Qed.
End Cover.
End lin3ze1_cover.

Module lin3zh4_num.
(* The numbers of level 6: rootDate 6 = 844 and the root is empty; lastTurn 6 = 867 and the stop is MergeTwo, full. *)
Import List lin3e35_kap lin3e697_power lin3e696_last lin3e259_index lin3e92_crossz lin3e695_law lin3w48_pow lin3w11_tests lin3w48_fast lin3e659_bound
 lin3e699_pin lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e83_law lin3e223_place lin3e257_measured lin3e504_hist lin3e546_gate
 lin3e555_order lin3e573_order lin3e669_origin lin3e9_unit lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e548_cut lin3i04_start
 lin3i20_start lin3e550_scale lin3e547_product lin3e309_factors lin3e305_room lin3e504_band lin3e92_inv lin3e38_fin lin3y03_num.
Local Open Scope bool_scope. Local Open Scope Z_scope.
Local Notation measured := lin3e699_pin.measured.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Section Turn6.
Variables (k:nat) (Q:Z).
Hypothesis K : (6<=k)%nat.
Hypothesis Q1 : 1<=Q.
Local Notation y := (measured k (Z.to_nat Q)).
Lemma le_ok6 c a : 0<=c -> 0<=a -> leT k Q c a=true -> c*y<=a*2^pK k.
Proof.
 intros C A H. rewrite (meter_form k Q Q1). refine (leZ_bounds _ _ _ _ _ (powD2_ok k a A) H).
 apply mulU_ok;[apply Z.pow_nonneg;exact lam2_nn|exact (cy_nn k K c C)|apply zpU_ok;[exact lam2_nn|lia|apply UB_const;exact lam2_nn]|apply UB_const;exact (cy_nn k K c C)].
Qed.
End Turn6.
Lemma limit_high k : (6<=k)%nat -> 4*limitMass k<=lam2*root_power k.
Proof.
 intro K. pose proof (lin3w13_rootg.kap_tiny k K) as A. rewrite lin3w13_rootg.limit_form in A |- *.
 pose proof (lin3w13_rootg.kap_nn k K) as B.
 assert (M:4*M2K k<=root_power k).
 { rewrite lin3w13_rootg.m2_form,lin3w13_rootg.rp_form.
   pose proof (Z.mul_div_le (4^Z.of_nat (upperP k)-(12*Z.of_nat (upperP k)+16)) 4 ltac:(lia)). lia. }
 unfold lam2. lia.
Qed.
Lemma over_arith (I m y x lim l:Z) : 0<x -> 0<=I -> I*m<=lim -> y*x^16<=m*x -> 4*lim<=l*(2^32*x^16) -> l*2^30*x<I*y -> False.
Proof.
 intros B I0 L S U H.
 assert (P15:0<x^15) by (apply Z.pow_pos_nonneg;lia).
 assert (E16:x^16=x^15*x) by (change 16 with (Z.succ 15);rewrite Z.pow_succ_r by discriminate;apply Z.mul_comm).
 rewrite E16 in S,U. revert P15 S U. generalize (x^15). intros w W S U.
 change (2^30) with 1073741824 in H. change (2^32) with 4294967296 in U.
 pose proof (proj1 (Z.mul_lt_mono_pos_r (w*x) _ _ (Z.mul_pos_pos _ _ W B)) H) as H1.
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ I0 S) as S1.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x ltac:(lia) L) as L1.
 pose proof (Z.mul_le_mono_nonneg_r _ _ x ltac:(lia) U) as U1.
 replace (I*(y*(w*x))) with (I*y*(w*x)) in S1 by ring. replace (I*m*x) with (I*(m*x)) in L1 by ring.
 replace (l*(4294967296*(w*x))*x) with (4*(l*1073741824*x*(w*x))) in U1 by ring. replace (4*lim*x) with (4*(lim*x)) in U1 by ring. lia.
Qed.
Theorem over_limit k C : (6<=k)%nat -> 64<=pK k -> 0<=increase C ->
 lam2*2^30*base_power k<increase C*(cL20*4096*Yq k 20 5) -> ~rootLimit k C.
Proof.
 intros K P I0 H L. apply (proj1 (full_limit k C)) in L.
 destruct (sharp_start k K P) as [S E]. pose proof (limit_high k K) as U. rewrite E in U.
 assert (B:0<base_power k) by (rewrite lin3w13_rootg.bp_form;apply Z.pow_pos_nonneg;lia).
 exact (over_arith _ _ _ _ _ _ B I0 L S U H).
Qed.
Lemma pair_nn : 0<=paired. Proof. vm_compute. discriminate. Qed.
Lemma pn_nn a : 0<=paired^a. Proof. exact (Z.pow_nonneg _ _ pair_nn). Qed.
Lemma pairU_ok e c : 0<=e -> 0<=c -> UB (paired^e*c) (pairU e c).
Proof. intros E C. exact (mulU_ok _ _ _ _ (pn_nn _) C (zpU_ok _ _ _ pair_nn E (UB_const _ pair_nn)) (UB_const _ C)). Qed.
Lemma pairD_ok e c : 0<=e -> 0<=c -> LB (paired^e*c) (pairD e c).
Proof. intros E C. exact (mulD_ok _ _ _ _ (zpD_ok _ _ _ E (LB_const _ pair_nn)) (LB_const _ C)). Qed.
Lemma limit_at k (C:nat) (I J:Z) : (6<=k)%nat -> 64<=pK k -> lin3e547_product.increase C=I -> 0<=I -> I*massY k<=J -> J<=N2*2^pK k -> rootLimit k C.
Proof.
 intros K P E I0 A B. apply full_limit. rewrite E. apply sharp_limit;[clear - K;lia|exact P|exact I0|]. unfold base_power. rewrite <-Z.mul_assoc. exact (Z.le_trans _ _ _ A B).
Qed.
Lemma over_at k (C:nat) (I:Z) : (6<=k)%nat -> 64<=pK k -> lin3e547_product.increase C=I -> 0<=I -> (lam2*2^30+1)*2^pK k<=I*lowY k -> ~rootLimit k C.
Proof.
 intros K P E I0 A. apply (over_limit k C K P);rewrite E;[exact I0|]. unfold base_power.
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(clear - P;lia)) as W. refine (Z.lt_le_trans _ _ _ _ A). rewrite Z.mul_add_distr_r. clear - W. lia.
Qed.
Lemma top_nn C : 0<=topL C. Proof. unfold topL. destruct (Z.even C);vm_compute;discriminate. Qed.
Section Date.
Variable C:Z.
Hypothesis C4 : 4<=C.
Local Notation cn := (Z.to_nat C).
Lemma half_nn : 2<=C/2. Proof. apply Z.div_le_lower_bound;lia. Qed.
Lemma split_c : C=2*(C/2)+(if Z.even C then 0 else 1).
Proof. pose proof (Z.div_mod C 2 ltac:(discriminate)) as D. rewrite (Zmod_even C) in D. exact D. Qed.
Lemma top_gain : lin3e547_product.increase cn=paired^(C/2)*topL C.
Proof.
 pose proof split_c as D. pose proof half_nn as H. pose proof (paid_pair (Z.to_nat (C/2))) as (I1 & I2). rewrite Z2Nat.id in I1,I2 by lia.
 unfold topL. destruct (Z.even C).
 - replace cn with (2*Z.to_nat (C/2))%nat by lia. rewrite I1. ring.
 - replace cn with (S (2*Z.to_nat (C/2)))%nat by lia. exact I2.
Qed.
Lemma paired_big : 31999<=paired^(C/2).
Proof.
 refine (Z.le_trans _ (paired^1) _ _ _);[rewrite Z.pow_1_r;vm_compute;discriminate|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|]. pose proof half_nn. lia.
Qed.
End Date.
Section Root.
Variables (k:nat) (C:Z).
Hypothesis K : (6<=k)%nat.
Hypothesis P : 64<=pK k.
Hypothesis C4 : 4<=C.
Local Notation cn := (Z.to_nat C).
Lemma low_nn : 0<=lowY k. Proof. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|exact (Z.lt_le_incl _ _ (y_pos k K))]. Qed.
Lemma under_ok L f : 0<=L -> 0<=f<=31999 -> underP k C L f=true -> (1000*(paired^(C/2)*L)+f)*Yq k 20 5*N1<=f*(N2*base_power k).
Proof.
 intros L0 F H. pose proof (half_nn C C4) as A. pose proof (mass_nn k K) as M. pose proof (paired_big C C4) as B. assert (N0:0<=N2) by (vm_compute;discriminate).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (C/2) ((1000*L+1)*massY k) ltac:(lia) ltac:(apply Z.mul_nonneg_nonneg;lia)) (powD2_ok k (f*N2) ltac:(apply Z.mul_nonneg_nonneg;lia)) H) as G.
 unfold base_power. set (p:=paired^(C/2)) in *. clearbody p.
 replace (f*(N2*2^pK k)) with (f*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ G).
 replace ((1000*(p*L)+f)*Yq k 20 5*N1) with ((1000*(p*L)+f)*massY k) by (unfold massY;ring).
 replace (p*((1000*L+1)*massY k)) with ((1000*(p*L)+p)*massY k) by ring. apply Z.mul_le_mono_nonneg_r;[exact M|clear - B F;lia].
Qed.
Lemma above_ok L c m : 0<=L -> 0<=c -> 0<=m -> aboveP k C L c m=true -> c*base_power k<=m*(paired^(C/2)*L*lowY k).
Proof.
 intros L0 C0 M0 H. pose proof (half_nn C C4) as A. pose proof low_nn as Y.
 pose proof (leZ_bounds _ _ _ _ (powU2_ok k c C0) (pairD_ok (C/2) (m*L*lowY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ (Z.mul_nonneg_nonneg _ _ M0 L0) Y)) H) as G.
 unfold base_power. refine (Z.le_trans _ _ _ G _). apply Z.eq_le_incl. ring.
Qed.
Lemma date_ok : limitP k C=true -> aboveP k C (topL C) (lam2*2^30+1) 1=true -> rootDate k=cn.
Proof.
 intros H1 H2. pose proof (half_nn C C4) as A. pose proof (split_c C) as D. pose proof (mass_nn k K) as M.
 assert (N3:0<=lam2*2^30+1) by (vm_compute;discriminate). apply (above_ok (topL C) (lam2*2^30+1) 1 (top_nn C) N3 ltac:(discriminate)) in H2. rewrite Z.mul_1_l in H2.
 pose proof (over_at k cn _ K P (top_gain C C4) (Z.mul_nonneg_nonneg _ _ (pn_nn _) (top_nn C)) H2) as Ov.
 assert (Mu:0<=muL lam2) by (vm_compute;discriminate). assert (Nn:0<=N2) by (vm_compute;discriminate).
 assert (Li:rootLimit k (cn-1)%nat).
 { unfold limitP in H1. destruct (Z.even C).
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2-1) (muL lam2*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Mu M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj2 (paid_pair (Z.to_nat (C/2-1)))) as I. rewrite Z2Nat.id in I by lia. replace (S (2*Z.to_nat (C/2-1)))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (Z.mul_nonneg_nonneg _ _ (pn_nn _) Mu) _ H1). rewrite <-Z.mul_assoc. apply Z.le_refl.
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) (1*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Z.le_0_1 M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj1 (paid_pair (Z.to_nat (C/2)))) as I. rewrite Z2Nat.id in I by lia. replace (2*Z.to_nat (C/2))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (pn_nn _) _ H1). rewrite Z.mul_1_l. apply Z.le_refl. }
 assert (E:cn=S (cn-1)) by lia. rewrite E. apply (lin3w13_rootg.date_between k _ K Li). rewrite <-E. exact Ov.
Qed.
End Root.
Theorem root_gen k C : (6<=k)%nat -> 64<=pK k -> 4<=C -> Z.even C=true -> limitP k C=true -> aboveP k C (topL C) (lam2*2^30+1) 1=true -> underP k C 1 31999=true ->
 rootDate k=Z.to_nat C /\ lin3e670_initial.rootEmpty k (Z.to_nat C).
Proof.
 intros K P C4 Ev T1 T2 T3. split;[exact (date_ok k C K P C4 T1 T2)|].
 pose proof (split_c C) as D. rewrite Ev in D. pose proof (half_nn C C4) as H2.
 assert (E:Z.to_nat C=(2*Z.to_nat (C/2))%nat) by lia.
 split;[rewrite E,Nat.mul_comm;apply Nat.Div0.mod_mul|].
 apply (lin3w27_under.under_ap_sharp k (Z.to_nat C) (markerAt 2 (Z.to_nat C)) K P).
 - unfold markerAt. pose proof (Nat.Div0.mul_div_le (Z.to_nat C+1) 2). lia.
 - pose proof (under_ok k C K C4 1 31999 ltac:(discriminate) ltac:(split;discriminate) T3) as H. rewrite Z.mul_1_r in H.
   pose proof (proj1 (paid_pair (Z.to_nat (C/2)))) as I. rewrite <-E in I. rewrite Z2Nat.id in I by lia.
   change (gainAt lam2 (Z.to_nat C) (markerAt 2 (Z.to_nat C))) with (lin3e547_product.increase (Z.to_nat C)). rewrite I. exact H.
Qed.
Lemma measured_mono k a b : (6<=k)%nat -> (a<=b)%nat -> measured k a<=measured k b.
Proof.
 intros K A. unfold lin3e699_pin.measured. apply Z.mul_le_mono_nonneg_l;[exact (Z.lt_le_incl _ _ (y_pos k K))|]. apply Z.pow_le_mono_r;[vm_compute;reflexivity|lia].
Qed.
Theorem turn_gen k Q : (6<=k)%nat -> 2<=Q -> leT k (Q-1) (160*1021*256*1021*2) 1=true -> geT k Q (160*1021) 1=true -> leT k Q (75*1021*1048576+1) (11*1048576)=true ->
 lastTurn k=Z.to_nat Q /\ stopP k Full.
Proof.
 intros K Q2 T1 T2 T3.
 apply (le_ok6 k (Q-1) K ltac:(lia)) in T1;[|discriminate|discriminate]. apply (ge_ok k Q K ltac:(lia)) in T2;[|discriminate|discriminate].
 apply (le_ok6 k Q K ltac:(lia)) in T3;[|discriminate|discriminate].
 pose proof (lin3w02_s16gen.measured_pos k (Z.to_nat (Q-1))) as P0. pose proof (lin3w02_s16gen.measured_pos k (Z.to_nat Q)) as P1.
 destruct (lin3e699_bound.turn_spec k K) as (_ & Top & Low).
 assert (E:lastTurn k=Z.to_nat Q).
 { destruct (Nat.lt_trichotomy (lastTurn k) (Z.to_nat Q)) as [L|[L|L]];[|exact L|].
   - exfalso. unfold turnsOK in Top. apply Z.ltb_ge in Top. rewrite lin3w02_s16gen.charge_measured in Top. pose proof (measured_mono k (lastTurn k) (Z.to_nat (Q-1)) K ltac:(lia)) as M. lia.
   - exfalso. pose proof (Low _ L) as H. unfold turnsOK in H. apply Z.ltb_lt in H. rewrite lin3w02_s16gen.charge_measured in H. lia. }
 split;[exact E|]. unfold stopP. cbv zeta. rewrite E. unfold lin3v04_band.fullBand. cbv zeta.
 split;[split;lia|lia].
Qed.
Local Opaque leZ limitP aboveP underP leT geT.
Lemma scale6 : 64<=pK 6. Proof. rewrite scale_ok. apply Z.leb_le. vm_cast_no_check (eq_refl true). Qed.
Theorem root6 : rootDate 6=844%nat /\ lin3e670_initial.rootEmpty 6 844.
Proof.
 refine (root_gen 6 844 (le_n _) scale6 _ (eq_refl true) _ _ _);[discriminate| | |];vm_cast_no_check (eq_refl true).
Qed.
Theorem turn6 : lastTurn 6=867%nat /\ stopP 6 Full.
Proof.
 refine (turn_gen 6 867 (le_n _) _ _ _ _);[discriminate| | |];vm_cast_no_check (eq_refl true).
Qed.
End lin3zh4_num.

Module lin3zh5_dates.
(* Level 6: the dates of its two rows: 207 (deadline 209, paid) and 49 (tie); the contact row above them is visited ten times *)
Definition X6 : Z := lin3y03_num.scaleT 6.
Lemma cut6 : lin3w48_fast.cutE (lin3w48_fast.direct 6 X6 0) 207 209 X6=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma final6 : lin3xu0_row.rM 6 0=209.
Proof.
 assert (G:forall k,lin3xu0_row.rM k 0=S (lin3e668_law.finalCall (lin3e671_law.rootDate k))) by (intro;reflexivity). rewrite G,(proj1 lin3zh4_num.root6). reflexivity.
Qed.
Lemma date0 : lin3xu0_row.rU 6 0=207 /\ (lin3xv6_kind.rowToll 6 0<=lin3xv6_kind.price 6 0)%Z.
Proof.
 pose proof cut6 as T. rewrite lin3w48_fast.cut_e in T.
 destruct (lin3w12_level.cut_facts 6 0 (Z.to_nat 207) (Z.to_nat 209) 207 209 X6 ltac:(clear;lia) (lin3y03_num.scale_ok 6) ltac:(clear;lia) ltac:(clear;lia) T) as (h & E & S0 & H1 & _).
 assert (G:forall k,lin3xu0_row.rU k 0=lin3e653_start.horizonX k) by (intro;reflexivity). destruct (lin3w11_rows.second_cut 6 h ltac:(clear;lia) S0 H1) as (A & _ & Pd & _).
 split;[rewrite G,A,<-E;clear;lia|]. exact (lin3zf0_dates.toll_row 6 Pd).
Qed.
Lemma date1 : lin3xu0_row.rU 6 1=49 /\ lin3xu0_row.rM 6 1=49.
Proof.
 assert (M:lin3xu0_row.rM 6 1=49) by (rewrite lin3xw9_eight.rM_S,(proj1 date0);reflexivity). split;[|exact M].
 pose proof (lin3xw3_top.date_le 6 1 ltac:(lia)) as U. pose proof (lin3xw9_base.safe_top0 1) as S. change (1+5) with 6 in S.
 rewrite (lin3xu0_row.date_is 6 1 ltac:(lia)) in U |- *. assert (G:49<=lin3e653_find.limitAt (lin3xu0_row.rD 6 1) (lin3xu0_row.rR 6 1) (lin3xu0_row.rM 6 1)).
 { apply lin3xw3_top.limit_ge;[lia|]. intros h H. exact (lin3xu0_row.row_safe 6 1 48 ltac:(lia) ltac:(lia) S h ltac:(lia)). }
 lia.
Qed.
Lemma ten6 : lin3xu0_row.rM 6 2=10.
Proof. rewrite lin3xw9_eight.rM_S,(proj1 date1). reflexivity. Qed.
End lin3zh5_dates.
