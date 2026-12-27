(* 7 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e105_to_e107_skel e110_to_h08_path e111_to_e612_bound e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e202_to_i05_turn e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land e239_to_e506_start e259_to_i38_budget e26_to_e485_digits e305_to_e311_small
 e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e445_to_i49_final
 e448_to_f23_slots e491_to_e706_join e565_to_exv_law e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row e674_to_i47_put
 e678_to_e716_rear e697_to_h22_four e708_to_x04_series e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e734_to_x03_tape e736_to_x05_slot
 e741_to_v11_wordall e772_to_xu8_three e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall e84_to_e714_step exk_to_xt9_core exv_to_exv_rows
 exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows f56_to_xe5_cut i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three v18_to_xf4_cut v23_to_x04_dec
 w14_to_xf5_mark w24_to_xs9_two x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xt0_knum_to_knum xv4_to_ya4_high0
 xw1_to_ya4_car1 xx7_to_xy4_state xy4_to_xz4_num xy4_to_ze1_read xy4_to_zh5_dates xy6_to_ze2_read xy7_to_xz3_high xz0_to_ze2_plain xz1_saved_to_strip
 xz1_to_xz1_band xz1_to_xz1_near xz1_to_xz4_law xz1_to_zf0_level xz1_to_zg_row xz3_adic_to_inst.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation rowAt := lin3f17_row.rowAt.

Module lin3ya4_high1.
(* The collision cell of any row, for both registers.
   A tape cascadeBack P 0 y g over the older word (rung 0, price y at most AP): restRow = the rest of the fee behind the child word.
   cell_facts : its residue and size (what lin3xw8b_num.pick7 asks);  cell_read : when the rest holds the word with room, or a rung of the ladder takes it, the register (head digit x <= 1) reads the tape to KV, growth 4 P + 13;
   cell_reads : or the rest is in the thin set lin3xw8b_num.thin7. *)
Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound lin3e671_law
 lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper
 lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation RegSz := lin3e38_sz.RegSz.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation frontX := lin3xu3_core.frontX.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation margin := lin3e714_reserve.margin.
Local Notation train_cost := lin3e271_full.train_cost.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ tollL AP KR shortCost shortToken LpN lin3e271_full.train_cost.
Definition restRow (P:nat) (y:Z) (g:N) : N := let '(_,(q,n,T,_)):=cascade P 0 y in Z.to_N (Z.of_N g-4-shortCost q n T).
Section Cell.
Variables (P h:nat) (y:Z).
Hypothesis RA : lin3e42_fast.RegA P.
Hypothesis M4 : P mod 4=0.
Hypothesis Y3 : (y mod 4=3)%Z.
Hypothesis H2 : 2<=h.
Hypothesis HP : h+0<P.
Hypothesis W : windowed P h y.
Hypothesis Y0 : (0<=y)%Z.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Sl : exists e a b,lin3xt9_core.ddSlot P y e a b.
Hypothesis On : onStrip P 0 y.
Let Rg : RegSz P := proj1 RA.
Let Ch : ChSz P := proj1 (proj2 RA).
Lemma facts0 : ltac:(let t:=type of (lin3xx7_read.low_facts P h 0 y Rg Ch M4 Y3 H2 HP (Nat.le_0_l _) W Y0 Cap Sl On) in exact t).
Proof. exact (lin3xx7_read.low_facts P h 0 y Rg Ch M4 Y3 H2 HP (Nat.le_0_l _) W Y0 Cap Sl On). Qed.
Section Fee.
Variables b c : Z.
Hypothesis Eb : lin3e722_price.earlyPrice P b.
Hypothesis Ec : lin3e722_price.earlyPrice P c.
Local Notation g := (train_cost P b c).
Hypothesis Gu : (Z.of_N g<=64*p4 (Pnx P))%Z.
Theorem cell_facts : 512<=P /\ lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z /\
 ((0<Z.of_N (restRow P y g))%Z -> ((Z.of_N (restRow P y g)-lin3xw8_pick.needR P) mod 4=1)%Z) /\ (Z.of_N (restRow P y g)<=64*p4 (Pnx P))%Z.
Proof.
 pose proof (lin3e724_tok.gold P _ _ RA M4 Eb Ec) as (_ & F1). pose proof facts0 as Fa.
 pose proof (proj1 Rg) as B. pose proof (lin3xu3_num.need_form P Rg Ch) as Nd.
 pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2)))%Z with (scale (S (2*P+2))) in E.
 assert (Sc:(scale (S (2*P+2))=64*(scale P*scale P))%Z) by (unfold scale;replace (Z.of_nat (S (2*P+2))) with (3+Z.of_nat P+Z.of_nat P)%Z by (clear;lia);rewrite !Z.pow_add_r by (clear - B;lia);change (4^3)%Z with 64%Z;ring).
 assert (Ne:lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z) by (unfold lin3xw8_pick.needR;lia).
 split;[lia|]. split;[exact Ne|].
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { pose proof M4 as Q. apply Nat.Lcm0.mod_divide in Q. destruct Q as [zz Ez]. exists (Z.of_nat zz). lia. }
 unfold restRow. destruct (cascade P 0 y) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (P+(P-n)) by lia. set (cost:=shortCost (P+(P-n)) n T) in *. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 split.
 - intro Pos. rewrite Z2N.id in * by (clear - B Pos cost;lia). destruct Md as (zz & Md). clear - F1 C4 Ne Md. lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;(clear - B C4 Cb F1 Gu cost;lia)|(clear - B F1 Gu H cost;lia)].
Qed.
Variable gf : N.
Hypothesis Pb : lin3e723_intro.priceB P gf.
Hypothesis Rb : lin3e723_intro.residueB P gf=3.
Local Notation old R := (cascadeBack P 0 y g (runsB P (Some gf) R)).
Section Read.
Variables (x:nat) (mg:Z).
Hypothesis X01 : x<=1.
Hypothesis R0 : rOK mg.
Hypothesis R1 : rOK (mg+1).
Definition readsX : Prop := forall q s,Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+4*P+13<=limit P -> frontX x mg P q s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.KV x (q+4*P+13) 3 e /\ forall R,den (old R) 0inf=o (den R 0inf).
Theorem room_reads : lin3xw8b_num.room7 P (restRow P y g) 1 -> readsX.
Proof.
 intros Hr q s Y Lim Fr. pose proof facts0 as Fa. pose proof (proj1 Rg) as Big. unfold restRow in Hr. unfold cascadeBack.
 destruct (cascade P 0 y) as [ws [[[q0 n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 assert (S1:exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x) (q+2*P+6+x) 1 e /\
   forall R,den (trailRuns (dropped (ws++[v]) (shortToken q0 n T)) (shortTape g R q0 n T)) 0inf=o (den R 0inf)).
 { unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=1) by (rewrite length_map,length_app;cbn [length];lia).
   destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
   replace (q0+n+3) with (S (2*P+2)) by (clear - Big N Q;lia).
   exact (lin3xw8b_read.read_drop7 x mg P m0 ms (2*P+2) _ _ 1 q s X01 ltac:(lia) R0 R1 All Tk T0 eq_refl ltac:(rewrite Lm;lia) Hr Y Lim Fr). }
 destruct S1 as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;(clear - Big;lia))) as Lm.
 destruct (lin3xu3_core.lone_word (mg+1) P (1-x) (q+2*P+6+x) e1 gf ltac:(clear - Big;lia) ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) ltac:(clear - Big;lia) M4 Ch ltac:(unfold Pnx in Y;(clear - Big Y;lia)) ltac:(clear - Big Lim X01;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - replace (1-(1-x)) with x in End by (clear - Big X01;lia). replace (q+4*P+13) with (q+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem take_reads : lin3xw8b_num.rung_takes P (restRow P y g) -> readsX.
Proof.
 intros (w & Wh & CB & Ew) q s Y Lim Fr. rewrite <-(N2Z.inj_mul 6) in Wh. pose proof facts0 as Fa. pose proof (proj1 Rg) as Big. unfold restRow in CB,Ew. unfold cascadeBack.
 destruct (cascade P 0 y) as [ws [[[q0 n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 destruct (lin3xw8b_read.read_coll7 x mg P (Z.to_N (v-2)) (Z.to_N (shortToken q0 n T-2)) (Z.to_N (Z.of_N g-4-shortCost q0 n T)) gf w q s X01 ltac:(clear - Big;lia) M4 Ch
   R0 R1 Hm Tk T0 Wh CB Ew Pb Rb Y Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split;[exact Me|].
 intro X. unfold dropped,shortTape. cbn [List.app List.map]. replace (q0+n+3) with (2*P+3) by (clear - Big N Q;lia). exact (D X).
Qed.
Theorem cell_reads : lin3xw8b_num.thin7 P (restRow P y g) \/ readsX.
Proof.
 destruct cell_facts as (L & Ne & Res & Up). destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]];[left;exact T|right;exact (room_reads R)|right;exact (take_reads R)].
Qed.
End Read.
End Fee.
End Cell.
End lin3ya4_high1.

Module lin3ya4_high2.
(* The collision cell of any row as a state of the row.
   A row at a date 0 mod 4, price at most AP, 15 A over 352 tops and at most 472 tops: the visit leaves the rung-0 tape, and both registers read it (lin3ya4_high1.cell_reads), at every margin.
   rowRest : the rest of the row's fee;   cell_law : the law and the child's reading, or the rest is thin (lin3xw8b_num.thin7). *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation scale := lin3e774_residue.scale.
Local Notation slot0 := lin3xy6_law.slot0.
Local Opaque tollL lin3e9_unit.AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation price_at k j u := (rowPrice (rD k j) (rR k j) u).
Definition rowRest (k j:nat) : N := let P:=dP (rD k j) in lin3ya4_high1.restRow P (price k j) (lin3e271_full.train_cost P (price_at k j (rU k j-2)) (price_at k j (rU k j-1))).
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis U13 : 13<=u.
Hypothesis Jm : S u<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis M4 : u mod 4=0.
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Lo : (352*X<15*chargeAt P y)%Z.
Hypothesis Hi : (15*chargeAt P y<=472*X)%Z.
Lemma even0 : u mod 2=0.
Proof. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)). lia. Qed.
Lemma date_cell m' : S u<m' -> 0<wideMarker d r (m'-1) -> lin3ya4_high0.cellDate d r u m' (S j) 0.
Proof.
 intros Jm' Last'. pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big. pose proof even0 as Ev.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (On:lin3xu2_core.onStrip P 0 y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *. lia. }
 destruct (lin3xw4_row.row_scale k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia)) as Rd.
 unfold lin3ya4_high0.cellDate. cbv zeta. change (rowPrice d r u) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J)|]. split;[rewrite (lin3xu0_row.row_kap k j (PeanoNat.Nat.lt_le_incl _ _ K) J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 unfold chargeAt in Lo,Hi.
 split;[refine (lin3xu0_row.over_quarter k j _ (PeanoNat.Nat.lt_le_incl _ _ K) J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On M4)|]. split;[exact H2|]. split;[lia|]. split;[lia|].
   apply (lin3xw4_res.row_windowed k j y (PeanoNat.Nat.lt_le_incl _ _ K) J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
 - split;[exact Last'|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) A)|]. exact (lin3ya2_lean.row_clear k j (S u) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)).
Qed.
Local Notation slotOf back := (lin3xw4_visit.deepSlot back d (rowPrice d r u) (lin3e729_caller.returnFields d r u)).
Theorem cell_law : lin3xw8b_num.thin7 P (rowRest k j) \/ exists S0,lin3xx7_law.LawF k j S0 FV /\ forall mg,rOK mg -> rOK (mg+1) -> exists gr,gr<=4*P+13 /\ slot0 gr (4*P+13) P mg FV S0.
Proof.
 pose proof (date_cell m Jm Last) as H. pose proof even0 as Ev.
 pose proof (lin3ya4_high0.low_slot d r u m (S j) 0 H) as Hs. pose proof (lin3ya4_high0.row_mod d r u m (S j) 0 H) as X3.
 pose proof (lin3ya4_high0.old_intact d r u m (S j) 0 H) as Old. destruct (lin3ya4_high0.slot_cell d r u m (S j) 0 H) as (js & gf & Sc). cbv zeta in Sc. destruct Sc as (F & Fee & Eb & Ec & Gu & Pb & Rb).
 pose proof H as (RA & Pl & _ & Rdy & _ & _ & Q & Yp & _ & (_ & _ & (On & _) & H2 & N1 & _ & W) & _). destruct (Rdy ltac:(lia)) as (V & L & Rp & Du & Li & Mk).
 pose proof (proj1 (proj2 Pl)) as D4. set (b:=rowPrice d r (u-2)) in *. set (c:=rowPrice d r (u-1)) in *.
 set (S1:=slotOf (fun P=>lin3xu2_row.cascadeBack P 0)).
 pose proof (fun x mg X01 R0 R1=>lin3ya4_high1.cell_reads P (dh d) y RA D4 X3 H2 N1 W (Z.lt_le_incl _ _ Yp) Cap Hs On b c Eb Ec Gu gf Pb Rb x mg X01 R0 R1) as Rds.
 destruct (Rds 1 9%Z ltac:(clear;lia) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia))) as [T|_];[left;exact T|].
 destruct (lin3ya4_high1.cell_facts P (dh d) y RA D4 X3 H2 N1 W (Z.lt_le_incl _ _ Yp) Cap Hs On b c Eb Ec Gu) as (L5 & Ne & Res & Up).
 destruct (lin3xw8b_num.pick7 P _ L5 Ne Res Up) as [T|Tk];[left;exact T|right].
 assert (Go:forall x mg,x<=1 -> rOK mg -> rOK (mg+1) -> lin3ya4_high1.readsX P y b c gf x mg).
 { intros x mg X01 R0 R1. destruct Tk as [R|R].
   - exact (lin3ya4_high1.room_reads P (dh d) y RA D4 X3 H2 N1 W (Z.lt_le_incl _ _ Yp) Cap Hs On b c gf Pb Rb x mg X01 R0 R1 R).
   - exact (lin3ya4_high1.take_reads P (dh d) y RA D4 X3 H2 N1 W (Z.lt_le_incl _ _ Yp) Cap Hs On b c gf Pb Rb x mg X01 R0 R1 R). }
 clear Rds. exists S1.
 assert (Sr:forall mg,rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg FV S1).
 { intros mg R0 R1. exists (4*P+13). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr. unfold S1,lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
   destruct (Go 1 mg (le_n _) R0 R1 q s Q1 Q2 Fr) as (o & l & e & St & M & D). exists o,l,e. split;[exact St|]. split;[|exact D].
   replace (q+(4*P+13)) with (q+4*P+13) by (clear;lia). exact M. }
 split.
 { apply (lin3xy6_law.law_from13 k j K J U13 Jm Last Ev).
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) J)).
 - intros A R z e Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P 0) A d r (S j) u m R z e Fl Wk ltac:(clear - Jm;lia) Rdy Q ltac:(clear - L5 N1;lia) Cap Ev ltac:(clear - U13;lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(clear - U13;lia) ltac:(clear - L5 N1;lia) Cap H2 0 N1 W On).
 - intros m' Dm Dl mg fr lo hi R0 R1 Q1 Q2. pose proof (date_cell m' Dm Dl) as H'.
   destruct (lin3f56_lean.lean_triple d r (S u) Pl Rp ltac:(clear - U13;lia) (lin3ya2_lean.row_clear k j (S u) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(clear - U13;lia) ltac:(clear;lia))) as (Hp & Hm & He).
   assert (Ok:lin3h97_row.rowOK d r (S u)) by (split;[(clear - L5;lia)|exact (conj Li (conj Hp (conj Hm He)))]).
   exact (lin3xy4_walk.saved_gen d r u m' (proj1 (proj1 RA)) Pl Ok Dm Dl (lin3ya4_high0.layers d r u m' (S j) 0 H') S1 FV mg fr lo hi (Sr mg R0 R1) R0 R1 Q1 Q2).
 - exact (lin3ya4_high0.layers d r u m (S j) 0 H).
 - apply Sr;unfold lin3f10_guard.rOK;(clear;lia). }
 intros mg R0 R1. exists (4*P+13). split;[lia|]. intros q s Q1 Q2 M. unfold S1,lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 assert (Q3:q+4*P+13<=limit P) by (clear -Q2;rewrite Nat.add_assoc in Q2;exact Q2).
 destruct (Go 0 mg ltac:(clear;lia) R0 R1 q s Q1 Q3 (or_introl M)) as (o & l & e & St & Me & D). exists o,l,e. split;[exact St|]. split;[|exact D].
 replace (q+(4*P+13)) with (q+4*P+13) by (clear;lia). exact Me.
Qed.
End Row.
End lin3ya4_high2.

Module lin3ya4_high3.
(* No row at a date 0 mod 4 over 352/15 tops is without a law, any row, both registers.
   high_room  : over 472/15 tops lin3xx7_law.lowRoom holds (lin3xv7_three.rung_low, rung 1);
   cell_none  : the rest of the fee in the collision cell is never thin, by the 2-adic value of the row's prices (lin3xy4_cell.rest_thin);
   high_state : so the row is lin3xy6_rows.GoodK with a law. *)
Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind
 lin3xv6_link.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FV := lin3f27_link.FV.
Local Notation scale := lin3e774_residue.scale.
Local Opaque tollL valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Section Row.
Variables k j : nat.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Hypothesis Cb : 24<=lin3e671_law.rootDate k.
Hypothesis Up : forall i,j=S i -> 13<=lin3xu0_row.rU k i.
Hypothesis U13 : 13<=u.
Hypothesis Hg : lin3xv6_kind.row_high0 k j.
Hypothesis Lo : (352*X<15*chargeAt P y)%Z.
Lemma mod3 : (y mod 4=3)%Z.
Proof. exact (lin3e725_tag.plain_digit d r u (u/2) (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) ltac:(pose proof (Nat.div_lt u 2 ltac:(lia) ltac:(lia));lia)). Qed.
Lemma high_room : (472*X<15*chargeAt P y)%Z -> lin3xx7_law.lowRoom k j.
Proof.
 intro Hi. destruct Hg as (_ & M4 & Cap & _). right. rewrite (proj2 (Z.leb_gt _ _) Hi).
 pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 refine (lin3xv7_three.rung_low P 1 y Rs0 ltac:(lia) mod3 Cap _ (le_n _)).
 assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
 unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *. lia.
Qed.
Lemma cell_none : (3999*X<150*chargeAt P y)%Z -> (15*chargeAt P y<=472*X)%Z -> ~lin3xw8b_num.thin7 P (lin3ya4_high2.rowRest k j).
Proof.
 intros Lw Hi T. destruct Hg as (_ & M4 & _). assert (Y0:(0<=y)%Z) by (pose proof (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as RA;pose proof (lin3w11_rows.size_pow _ (proj1 (proj1 RA)));unfold chargeAt in Lw;lia).
 pose proof (lin3xi2_spent.date40 u M4 ltac:(lia)) as Ph.
 pose proof (lin3xy4_cell.rest_at k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Ph Y0 Lw Hi) as ((v & Ec) & Eg & _). apply (lin3xy4_cell.rest_thin k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Ph Y0 Lw Hi).
 rewrite Eg. unfold lin3ya4_high2.rowRest,lin3ya4_high1.restRow in T. cbv zeta in T. unfold lin3xv6_kind.price in T. rewrite Ec in T.
 replace (u-2) with (S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u))) in T by lia. replace (u-1) with (S (S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)))) in T by lia. exact T.
Qed.
Theorem high_state : exists Sl f,lin3xy6_rows.GoodK k j (lin3xx7_state.Law Sl f).
Proof.
 pose proof Hg as (Jm & M4 & Cap & _). assert (Ev:u mod 2=0) by (pose proof (Nat.div_mod_eq u 4);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
 pose proof (lin3xv6_kind.zero_low k j (PeanoNat.Nat.lt_le_incl _ _ K) J Cb Up) as Z0. pose proof (lin3xu0_state.saved_pos k j (m-1) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Z0) as Last.
 assert (Go:lin3xx7_law.lowRoom k j -> exists Sl f,lin3xy6_rows.GoodK k j (lin3xx7_state.Law Sl f)).
 { intro Rm. destruct (lin3xy6_law.low_law k j K J U13 Jm Last Ev Cap Lo Rm) as (Sl & Lf & Rd). exists Sl,(lin3xw4_link.deepFront u).
   split;[|exact (conj (lin3xy6_rows.even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. rewrite M4 in E3. discriminate E3. }
 destruct (Z_lt_le_dec (472*X) (15*chargeAt P y)) as [H|H];[exact (Go (high_room H))|].
 destruct (Z_lt_le_dec (3999*X) (150*chargeAt P y)) as [L|L].
 - destruct (lin3ya4_high2.cell_law k j K J U13 Jm Last M4 Cap Lo H) as [T|(Sl & Lf & Rd)];[destruct (cell_none L H T)|]. exists Sl,FV.
   split;[|exact (conj (lin3xy6_rows.even_row k j K J U13 Jm Last Ev Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. rewrite M4 in E3. discriminate E3.
 - apply Go. right. rewrite (proj2 (Z.leb_le _ _) H). unfold lin3xu2_core.lowered. cbn [lin3xu2_seed.raise]. change (0/4)%Z with 0%Z. rewrite Z.sub_0_r. exact L.
Qed.
End Row.
End lin3ya4_high3.

Module lin3ya4_up1.
(* The child reads a row whose deadline is raised by one, in any unpaid state, any row index.
   turns_from  : lin3ya4_again0.turns_raised with the first date u and its first count h free (there S x and x/2).   slot_reads : any slot of lin3w24_slot.slotOK after the turns.
   up_lean, up_spent, up_odd, up_wide, up_tied : the links (lin3xy6_walk.link), entry front FE or F1 (any but FV), exit front the one of the unraised row; growth lin3xy6_rows.room k j true.   up_law : a row with a law whose slot the child reads (lin3xy6_rows.childRead).
   The tied row takes date = its deadline with the numbers of lin3xz2_row (tie_ready) and lin3xz2_num (tie_pays), index >= 2. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation FE := lin3f27_link.FE.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation limit := lin3e714_train.limit.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation row_guards := lin3f26_generic.row_guards.
Local Notation link := lin3xy6_walk.link.
Local Notation room := lin3xy6_rows.room.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation kidF := lin3xw1_row.kidF.
Local Notation slotOK := lin3w24_slot.slotOK.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Definition frontB (fb:bool) : lin3f27_link.front := if fb then lin3f27_link.F1 else FE.
Lemma rowAt_front mg P fb q s : rowAt mg P fb q 3 s -> frontAt mg P (frontB fb) q s.
Proof. destruct fb;intro H;exact H. Qed.
Lemma front_rowAt mg P f q s : f<>lin3f27_link.FV -> frontAt mg P f q s -> exists fb,f=frontB fb /\ rowAt mg P fb q 3 s.
Proof. intros N H. destruct f;first [exfalso;exact (N eq_refl)|exists true;exact (conj eq_refl H)|exists false;exact (conj eq_refl H)]. Qed.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Section First.
Variables u h : nat.
Hypothesis Uh : 2*h<=u.
Variable fb : bool.
Local Notation fr := (frontB fb).
Theorem turns_from mg q s : 12<=u -> u<m -> lin3f56_lean.clearOK d r (u) -> lin3e716_turn.digitOK d r m -> row_guards d r (u) h (m-u) ->
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r (u) h (S m-u) \/ lin3exv_edge.spentMark d r m) ->
 rOK mg -> 64<=q -> q+(S m-u)*(P+3)+m+7<=limit P -> rowAt mg P fb q 3 s ->
 exists o l e w,lin3f79_base.StepOKL s o l e /\ rowAt mg P false w 3 e /\ q+(S m-u)*(P+3)+h<=w+1 /\ w<=q+(S m-u)*(P+3)+h+1 /\
  forall T,den (lin3e766_roll.afterPasses d r (u) h (S m) T) 0inf=o (den T 0inf).
Proof.
 intros X12 Jm Cl Dg Gd Two R0 Q Lim H.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp. pose proof (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Li.
 destruct (lin3f56_lean.lean_triple d r (u) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He). assert (L:128<=P) by lia. assert (R1:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 pose proof Uh as X2.
 assert (Wm:forall v,2*wideMarker d r v<=v) by (intro v;pose proof (lin3w11_size.wide_half d r v);pose proof (Nat.Div0.mul_div_le v 2);lia).

 assert (Et:exists a,m-u=S a /\ S m-u=S (S a)) by (exists (m-u-1);lia). destruct Et as (a & E1 & E3).
 unfold lin3e766_roll.afterPasses. rewrite E1 in Gd. rewrite E3 in *.
 destruct Two as [(Sv & G2)|Sp].
 - assert (Sc:savedCount d r (u) h (S (S a))=wideMarker d r m) by (cbn [lin3e716_iter.savedCount];f_equal;lia). rewrite Sc.
   destruct (lin3e725_tag.emitted_tags d r m Pl) as (Len & Tg). pose proof (Wm m) as W. set (c:=wideMarker d r m) in *.
   assert (C0:0<c) by (unfold c;apply (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv)).
   destruct (lin3f27_link.gaps_front mg P fr _ q s R1 L Tg Q ltac:(rewrite Len;lia) (rowAt_front _ _ _ _ _ H)) as (e1 & R & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr c) as Adj.
   assert (M1':rowAt mg P fb (q+c-lin3f27_link.gapAdj fr c) 3 e1) by (destruct c as [|c0];[lia|];destruct fb;exact M1). assert (Fz:lin3f27_link.gapAdj fr c=0) by (destruct fb;reflexivity). rewrite Fz in *.
   destruct (lin3f80_f26_generic.row_rewind_c d r (u) L Li Hp Hm He mg (u) h (S (S a)) R1 (le_n _) G2 fb (q+c-0) e1 ltac:(clear - C0 Jm Q c;lia) ltac:(rewrite Sc;destruct fb;(clear - C0 E1 Jm Lim Q Uh W X12 c;lia)) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite Sc in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ R) Run2)|]. split;[exact M2|]. split;[destruct fb;(clear - C0 Jm Q Sz c; lia)|]. split;[destruct fb;(clear - C0 Jm Q Sz c;lia)|].
   intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
 - pose proof (lin3xy0_row.two_before k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sp) as Tw. destruct Sp as (Ov & C64 & _).
   assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
   assert (S0:savedCount d r (u) h (S (S a))=0) by (cbn [lin3e716_iter.savedCount];replace (u+S a) with m by lia;exact W0). rewrite S0.
   assert (S1:savedCount d r (u) h (S a)=wideMarker d r (m-1)) by (cbn [lin3e716_iter.savedCount];f_equal;(clear - E1 Jm X12;lia)).
   pose proof (lin3e725_tag.emitted_tags d r (m-1) Pl) as Tg. replace (S (m-1)) with m in Tg by lia. pose proof (Wm (m-1)) as W. set (c:=wideMarker d r (m-1)) in *.
   rewrite (Nat.mul_succ_l (S a)) in *.
   destruct (lin3xf5_read.gone_zeroL d r (u) mg fb m c q 3 s R1 L Li Hm He ltac:((clear - Jm; lia)) W0 Tw Tg Dg Q ltac:((clear - E1 Jm Lim W Wd X12 c; lia)) Ov
    (fun T0=>lin3x92_scan.zero_fee d r (u) m (q+P+1) Pl Cl ltac:((clear - Jm; lia)) ltac:((clear - E1 Jm X12; lia)) ltac:((clear - E1 Jm Lim Wd X12; lia)) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j (PeanoNat.Nat.lt_le_incl _ _ K) J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;(first [clear - L; lia | clear; lia | lia]));(clear - C64 E1 H0 Jm X12; lia))) H) as (o1 & l1 & e1 & Run1 & M1 & D1).
   cbn iota in M1.
   destruct (lin3f80_f26_generic.row_rewind_c d r (u) L Li Hp Hm He mg (u) h (S a) R1 (le_n _) Gd false (q+P+3+c+(if fb then 1 else 0)) e1 ltac:((clear - Jm Q Tw Wd c; lia)) ltac:(rewrite S1;destruct fb;(clear - E1 Jm Lim Uh X12 c; lia)) M1) as (o2 & l2 & e2 & w & Run2 & M2 & Sz & D2).
   rewrite S1 in Sz. do 2 eexists. exists e2,w. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[destruct fb;(clear - E1 Jm Sz X12 c;lia)|]. split;[destruct fb;(clear - Sz c;lia)|].
   intro T. change (lin3e594_prefix.passGaps d r (S m) 0) with (@nil N). cbn [lin3e20_zone.trailRuns].
   change (lin3e716_iter.rearAfter d r (u) h (S (S a)) T) with (lin3e716_rear.putRear d r (u+S a) (savedCount d r (u) h (S a)) (lin3e716_iter.rearAfter d r (u) h (S a) T)).
   rewrite S1. replace (u+S a) with m by lia. rewrite D1,D2. reflexivity.
Qed.
End First.
(* a slot after the turns *)
Lemma slot_reads mg v w s : rOK mg -> rOK (mg+2) -> slotOK P v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+3*P+12<=limit P -> rowAt mg P false w 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+botMg v) (Pnx P) (botFront FE v) y e /\ w<=y<=w+3*P+9 /\ forall T,den (lin3e729_slots.slotRuns P v T) 0inf=o (den T 0inf).
Proof. intros R0 R2 Sl Lo Hi H. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. exact (lin3w24_slot.slot_from_E mg P v w s R0 R2 ltac:(lia) Sl Lo Hi H). Qed.
(* the shape of every raised row but the tied one: turns from the first date u, then a slot *)
Theorem up_slot u v f mg lo hi : f<>lin3f27_link.FV -> 12<=u -> u<m -> x<=u<=S x -> lin3f56_lean.clearOK d r u -> lin3e716_turn.digitOK d r m -> row_guards d r u (u/2) (m-u) ->
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r u (u/2) (S m-u) \/ lin3exv_edge.spentMark d r m) -> slotOK P v ->
 (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+room k j true+4<=limit P ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' P (Pnx P) f (botFront FE v) lo hi (room k j true) (rowRuns d r u (S m) v).
Proof.
 intros Nf U12 Um Ux Cl Dg Gd Two Sl M1 L64 Lo Hi. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 assert (Gr:(S m-u)*(P+3)+u/2+3*P+13<=room k j true+4 /\ (S m-u)*(P+3)+m+7<=room k j true+4 /\ (S m-u)*(P+3)+u/2+3*P+10<=room k j true).
 { unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow. pose proof (Nat.Div0.mul_div_le u 2). destruct (Nat.eq_dec u x) as [E|N].
   - rewrite E in *. replace (S m-x) with (S (m-x)) by lia. rewrite (Nat.mul_succ_l (m-x)). lia.
   - assert (E:u=S x) by lia. rewrite E in *. replace (S m-S x) with (m-x) by lia. pose proof (Nat.div_mod_eq x 2). pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). lia. }
 destruct Gr as (G1 & G2 & G3). exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|].
 intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). assert (Pr:P+3<=(S m-u)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (turns_from u (u/2) (Nat.Div0.mul_div_le u 2) fb mg q s U12 Um Cl Dg Gd Two R0 ltac:(lia) ltac:(lia) H) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1).
 pose proof (Nat.Div0.mul_div_le u 2) as Hu.
 destruct (slot_reads mg v w e1 R0 R2 Sl ltac:(clear - Lo Pr Q Um W1 Wd;lia) ltac:(clear - G3 Hi Q Um W2;lia) A1) as (o2 & l2 & e2 & y & Run2 & A2 & W3 & D2).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact A2|]. split;[lia|].
 intro T. unfold lin3f27_link.rowRuns. rewrite D1,D2. reflexivity.
Qed.
(* Unpaid even rows: the facts of the turns from S x *)
Lemma even_turns : lin3xu0_walk.evenRow d r x m -> raisedOK k j -> 12<=S x /\ S x<m /\ lin3f56_lean.clearOK d r (S x) /\ lin3e716_turn.digitOK d r m /\ row_guards d r (S x) (S x/2) (m-S x) /\
 ((valueAt d r m 0<=lin3e9_unit.AP P)%Z /\ row_guards d r (S x) (S x/2) (S m-S x) \/ lin3exv_edge.spentMark d r m).
Proof.
 intros Ev Rs. assert (Q0:x<m /\ 12<=x) by (destruct Ev as (_ & Jm & X12 & _);lia). destruct Q0 as (Lr & X0).
 pose proof (lin3xw1_row.even_half k j K J Lr Ev) as Wx. pose proof (lin3ya2_lean.row_clear k j (S x) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)) as Cl.
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp.
 pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 destruct (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lr) as (V & Li & _ & Du & _ & Mk).
 assert (Mk1:lin3e695_turn.markedFrom d r (S x)) by (intros a i Ha Hi;apply Mk;[lia|rewrite <-Half;exact Hi]).
 assert (Du1:lin3e665_align.durable d r (S x)) by (intros a i Ha Hi;apply Du;[lia|rewrite <-Half;exact Hi]).
 pose proof Ev as (E0 & Jm & X12 & Cap & Tl & Toll & H0 & Last).
 pose proof (proj2 (lin3e695_edge.first_iff d r (S x) V Rp) Toll) as Fi. pose proof (lin3e695_edge.forced_fit d r (S x) Rp Fi) as Fo.
 assert (F0:lin3e725_tag.pricesFit d r (S x) (x/2)) by (rewrite <-Wx;exact (lin3e725_tag.emitted_tags d r x Pl)). rewrite <-Half in F0.
 assert (Gg:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> row_guards d r (S x) (S x/2) (h1-S x)).
 { intros h1 L1 L2. apply (lin3x04_lowrow.guards_first d r (S x) (h1-S x) Pl Rp F0).
   split;[exists (S j);exact Li|]. split;[exact Du1|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk1|].
   refine (lin3f58_keep.markers_from_last d r (S x) (h1-S x) (S j) V Li (lin3i49_form.retreat_two (S j)) Fo H0 _). intros _. replace (S x+(h1-S x)-1) with (h1-1) by lia. exact L2. }
 split;[lia|]. split;[exact Jm|]. split;[exact Cl|]. split;[exact (lin3e716_turn.digits_from d r (S j) (S x) V Li Mk1 Fo m ltac:(lia))|]. split;[exact (Gg m Jm Last)|].
 destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gg (S m) ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv).
Qed.
Definition UpLink (nx:lin3f27_link.front) (B:list run->list run) : Prop := forall f mg lo hi,f<>lin3f27_link.FV -> (1<=mg)%Z -> 64<=lo -> Z.to_nat (mg+2-536870912)+(Pnx P+37)<=lo -> hi+room k j true+4<=limit P ->
 exists mg',(mg+1<=mg'<=mg+2)%Z /\ link mg mg' P (Pnx P) f nx lo hi (room k j true) B.
Theorem up_spent : Fact k j Spent -> raisedOK k j -> UpLink F1 (rowsRuns [rowV k j true Spent]).
Proof.
 intros F Rs f mg lo hi Nf M1 L64 Lo Hi. cbn [Fact] in F. cbv zeta in F. destruct F as (Ev & M4 & _). destruct (even_turns Ev Rs) as (U12 & Um & Cl & Dg & Gd & Two).
 pose proof (lin3xw1_row.spent_bottom k j K J ltac:(lia) Ev M4) as Sb.
 exact (up_slot (S x) _ f mg lo hi Nf U12 Um ltac:(lia) Cl Dg Gd Two (or_introl Sb) M1 L64 Lo Hi).
Qed.
Theorem up_odd : 12<=x -> Fact k j Odd -> raisedOK k j -> UpLink (if x mod 4=?1 then FV else F1) (rowsRuns [rowV k j true Odd]).
Proof.
 intros X12 F Rs f mg lo hi Nf M1 L64 Lo Hi. cbn [Fact] in F. cbv zeta in F. destruct F as (G & O).
 pose proof (lin3xe2_row.ready_durable d r x m (S j) G O) as Du. pose proof G as (R & A & M & Lm & Rp & Ln & Mk & Hr & X9 & Fu & Cl). pose proof O as (Od & Jm & Cap & Ch & Toll & H0 & Last).
 assert (Kp:forall h1,S x<h1 -> 0<wideMarker d r (h1-1) -> lin3f57_rear.shortKeep d r (S x) (h1-S x) /\ row_guards d r (S x) (S x/2) (h1-S x) /\ savedCount d r (S x) (S x/2) (h1-S x)=wideMarker d r (h1-1)) by (intros h1 L1 L2;eapply lin3w36_row.low_keep;eassumption).
 destruct (Kp m Jm Last) as ((_ & _ & _ & Fo & Mk1 & _) & Gd & _).
 assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 assert (Room:rowGrow d r (S x) m<=rowGrow d r x m) by (apply (lin3xu0_level.step_grow d r x m Jm)).
 assert (Hi1:hi+rowGrow d r (S x) m+3<=limit P) by (unfold room,lin3xy6_rows.room in Hi;lia).
 assert (Sg:lin3w07_rowp.rowGuard3 mg d r (S x) m (lin3w36_row.crossOf d r x) FE lo hi) by (eapply lin3w36_row.cross_guard;try eassumption;(clear - Hr Lo;lia)).
 assert (Et:exists t,m-S x=S t) by (exists (m-S x-1);(clear - Hr Jm;lia)). destruct Et as (t & Et).
 assert (Sl:slotOK P (lin3w36_row.crossOf d r x)).
 { destruct Sg as [Sg|Sg].
   - unfold lin3f55_rows.rowGuard2 in Sg. cbv zeta in Sg. rewrite Et in Sg. left. destruct Sg as (_ & _ & _ & _ & _ & _ & _ & _ & Bg & _). exact Bg.
   - unfold lin3w07_rowp.rowGuardP in Sg. cbv zeta in Sg. right. destruct Sg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pr & _). exact Pr. }
 assert (Fr:botFront FE (lin3w36_row.crossOf d r x)=(if x mod 4=?1 then FV else F1)).
 { assert (Q:lin3f27_link.rowFront d r (S x) m (lin3w36_row.crossOf d r x) FE=(if x mod 4=?1 then FV else F1)) by (eapply lin3w36_row.cross_front;eassumption). unfold lin3f27_link.rowFront in Q. rewrite Et in Q. exact Q. }
 rewrite <-Fr. apply (up_slot (S x) _ f mg lo hi Nf ltac:(clear - X12;lia) Jm ltac:(clear;lia) Cl (lin3e716_turn.digits_from d r (S j) (S x) (proj1 A) Lm Mk1 Fo m ltac:(clear - Jm;lia)) Gd);[|exact Sl|exact M1|exact L64|exact Lo|exact Hi].
 destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Kp (S m) ltac:(lia)). replace (S m-1) with m by (clear - Et Hr Jm X12;lia). exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv).
Qed.
Theorem up_lean : lin3xv4_state.LeanF k j -> raisedOK k j -> UpLink (lin3xv4_link.leanFront x) (lin3xv4_state.erowB k j true lin3xv4_state.Lean).
Proof.
 intros Lf Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. intros q s Q St0. destruct (front_rowAt _ _ _ _ _ Nf St0) as (fb & _ & St). assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3f10_guard.rOK;lia).
 assert (F2:S x<m /\ 0<wideMarker d r (m-1)) by (clear -Lf;unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto). destruct F2 as (Jm & Last).
 pose proof (lin3xv4_state.lean_date k j (PeanoNat.Nat.lt_le_incl _ _ K) J m Lf (le_n _) Last) as H.
 pose proof (lin3xv4_link.band _ _ _ _ _ H) as (By & _).
 pose proof H as (R & Pl & _ & Rd & _ & X12 & _ & _ & Hb & _ & _ & _ & Cl). pose proof (proj1 (proj1 R)) as Big.
 pose proof (Nat.Div0.mul_div_le x 2) as X2. unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *.
 assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (turns_from (S x) (x/2) ltac:(clear - X2;lia) fb mg q s ltac:(clear - X12;lia) Jm Cl (lin3xy0_row.digits_at k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(clear - Jm;lia) By) (lin3ya4_lean0.lean_guards d r x m (S j) H)) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1);
  [|exact R0|(clear - Jm L64 Q;lia)|replace (S m-S x) with (m-x) by (clear - Jm;lia);(clear - Big Hi Jm Q;lia)|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|].
   apply (lin3ya4_lean0.lean_guards d r x (S m) (S j)). apply (lin3xv4_state.lean_date k j (PeanoNat.Nat.lt_le_incl _ _ K) J (S m) Lf ltac:(lia)). replace (S m-1) with m by lia. exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv). }
 replace (S m-S x) with (m-x) in W1,W2 by lia.
 pose proof (lin3xv4_link.slot_ok d r x m _ H) as Sl. destruct (lin3xv4_link.drop_nums d r x m _ H) as (N3 & N4). cbv zeta in N3,N4.
 unfold lin3xv4_state.erowB,lim,lin3xv4_visit.leanRow,lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r x) as [[[jj G] sa] sb]. destruct Sl as (Gg & Rs' & Ff).
 destruct (lin3ya4_lean0.lean_slot P _ (rowPrice d r x) G Big (lin3xv4_link.low_band d r x m _ H) Hb N3 N4 Gg mg sa sb w e1 R0 R1 Rs' ltac:(clear - Big Jm Lo Pr Q W1;lia) ltac:(clear - Hi Jm Q W2 X12;lia) A1) as (o3 & l3 & e & y & Run3 & M3 & Wy & D3).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[rewrite <-Ff;exact M3|]. split;[lia|]. intro T. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem up_law S0 f : lin3xu0_walk.evenRow d r x m -> lin3xy6_rows.childRead k j S0 f -> raisedOK k j -> UpLink f (lin3xx7_law.lawRow k j (S m) S0).
Proof.
 intros Ev Cr Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3f10_guard.rOK;lia).
 destruct (even_turns Ev Rs) as (U12 & Um & Cl & Dg & Gd & Two). destruct (Cr mg R0 R1) as (gr & Gr & Rd). pose proof (lin3xd7_spent.half_evenS x (proj1 Ev)) as Half.
 unfold room,lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. pose proof (Nat.Div0.mul_div_le x 2) as X2.
 intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). destruct (turns_from (S x) (S x/2) (Nat.Div0.mul_div_le (S x) 2) fb mg q s U12 Um Cl Dg Gd Two R0 ltac:(lia) ltac:(replace (S m-S x) with (m-x) by lia;lia) H) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1).
 replace (S m-S x) with (m-x) in W1,W2 by lia. rewrite Half in W1,W2,D1. assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (Rd w e1 ltac:(lia) ltac:(lia) A1) as (o3 & l3 & e3 & Run3 & M3 & D3).
 do 3 eexists. exists (w+gr). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[lia|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
Theorem up_wide : lin3xy4_gate.wideRow k j -> raisedOK k j -> UpLink FE (rowsRuns [rowV k j true Carry]).
Proof.
 intros W Rs f mg lo hi Nf M1 L64 Lo Hi. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd.
 assert (Cr:lin3xy6_rows.childRead k j (lin3e729_slots.slotRuns P (lin3xu0_walk.bareSlot k j)) FE).
 { intros mg1 R0 _. exists 1. split;[lia|]. intros y s Y Lim H. exact (lin3ya4_wide0.slot_wide k j K J W mg1 R0 y s Y ltac:(lia) H). }
 destruct (up_law _ _ (proj1 W) Cr Rs f mg lo hi Nf M1 L64 Lo Hi) as (mg' & B & L). exists mg'. split;[exact B|]. intros q s Q H. destruct (L q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1).
 exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[exact W1|]. intro T. rewrite (lin3ya4_wide0.law_carry k j W true). exact (D1 T).
Qed.
(* a paid row: lin3ya4_car1.raised_link from any front but FV *)
Theorem up_paid : Good k j -> kindOf k j=Paid -> raisedOK k j -> UpLink (kidF k j FE) (rowsRuns [rowV k j true Paid]).
Proof.
 intros G Pd Rs f mg lo hi Nf M1 L64 Lo Hi. pose proof G as (U13 & F & Z0). rewrite Pd in F. destruct F as (Lt & Tl). set (v:=lin3e729_caller.returnFields d r x).
 pose proof (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as B. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr. unfold room,lin3xy6_rows.room,lin3xu0_level.cost in *.
 assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold lin3xw1_row.kidF. rewrite Pd. unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with (S (m-x-1)) by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|]. change (rowsRuns [rowV k j true Paid]) with (rowRuns d r x (S m) v). intros q s Q H.
 destruct (Z_le_gt_dec (valueAt d r m 0) (lin3e9_unit.AP P)) as [Sv|Gn].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3xt0_krow.tall_link4_lean k (S j) mg d r x (S m) f lo hi K ltac:(lia) B' (lin3xu0_row.row_lam k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J)
    (lin3xu0_row.row_marked k j (PeanoNat.Nat.lt_le_incl _ _ K) J Lt) ltac:(lia) (lin3ya2_lean.row_lean k j x (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) (le_n _)) ltac:(lia) Tl ltac:(replace (S m-1) with m by lia;exact Sv) R0 R2 L64 ltac:(lia) ltac:(lia)) as (_ & L1).
   assert (F1':lin3v23_rowt.rowFront4 d r x (S m) (lin3e729_caller.returnFields d r x) f=botFront FE v).
   { unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with (S (m-x)) by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
   rewrite F1' in L1. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns] in L1. fold v in L1.
   destruct (L1 q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[lia|exact D1].
 - destruct (front_rowAt _ _ _ _ _ Nf H) as (fb & _ & Hb).
   destruct (lin3ya4_car1.gone_read k j K J G Pd Rs mg fb lo hi q s Gn R0 R2 L64 ltac:(lia) ltac:(lia) Q Hb) as (o & l & e & q' & Run & Mg & W & D). fold v in Mg,D.
   exists o,l,e,q'. split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
Theorem up_tied : 2<=j -> x=m -> 13<=x -> (tollL P<=rowPrice d r x)%Z -> raisedOK k j -> UpLink (kidF k j FE) (rowsRuns [rowV k j true Tie]).
Proof.
 intros J2 Te U13 Tl Rs f mg lo hi Nf M1 L64 Lo Hi. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R2:rOK (mg+2)) by (unfold lin3f10_guard.rOK;lia).
 pose proof (lin3xu0_row.row_basic k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as B. pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl.
 assert (Tm:(tollL P<=rowPrice d r m)%Z) by (rewrite <-Te;exact Tl).
 destruct (lin3xz2_row.tie_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J J2 Te Tm ltac:(lia)) as (V & Li & Rp & Du & Lu & Mk).
 destruct (lin3ya2_lean.row_lean k j x (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) (le_n _)) as (Cl & HA & HB & HC).
 pose proof (lin3xt0_kvis.slot_basic d r x m B ltac:(lia)) as Sl. set (v:=lin3e729_caller.returnFields d r x) in *.
 assert (Fr:kidF k j FE=botFront FE v).
 { unfold lin3xw1_row.kidF. rewrite (proj2 (lin3xv6_cover.tie_kind k j) Te). unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (m-x) with 0 by lia. fold v.
   assert (A:forall c,lin3f27_link.afterGaps FE c=FE) by (intros [|c];reflexivity). rewrite A. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
 rewrite Fr. pose proof (lin3xu0_level.raise_grow d r x m ltac:(lia)) as Gr. unfold room,lin3xy6_rows.room,lin3xu0_level.cost in *.
 exists (mg+botMg v)%Z. split;[pose proof (lin3f27_fold.botMg_bound v);lia|]. change (rowsRuns [rowV k j true Tie]) with (rowRuns d r x (S m) v).
 destruct Rs as [Sv|Sp].
 - assert (B':lin3f59_rows.basicRow (d,r,x,S m,v)) by exact (conj eq_refl (proj2 B)).
   pose proof (lin3xt0_krow.tall_link4_lean k (S j) mg d r x (S m) f lo hi K ltac:(clear - J;lia) B' (lin3xu0_row.row_lam k j (PeanoNat.Nat.lt_le_incl _ _ K) J) (lin3xu0_row.row_size k j (PeanoNat.Nat.lt_le_incl _ _ K) J) Rp Mk ltac:(clear - U13;lia) (conj Cl (conj HA (conj HB HC))) ltac:(clear - Te;lia) Tl ltac:(replace (S m-1) with m by (clear - Te U13;lia);exact Sv) R0 R2 L64 ltac:(clear - Lo;lia) ltac:(clear - Gr Hi;lia)) as (_ & L1).
   assert (F1':lin3v23_rowt.rowFront4 d r x (S m) (lin3e729_caller.returnFields d r x) f=botFront FE v).
   { unfold lin3v23_rowt.rowFront4,lin3f27_link.midFront. replace (S m-x) with 1 by lia. fold v. destruct v as [[[a1 a2] [a3|]] [a4|]];reflexivity. }
   rewrite F1' in L1. cbn [lin3f27_fold.rowsMg length lin3f27_fold.liftP lin3f27_fold.rowsGrow lin3f27_fold.rowsRuns] in L1. fold v in L1.
   intros q s Q H. destruct (L1 q s Q H) as (o & l & e & q1 & R1 & A1 & W1 & D1). exists o,l,e,q1. split;[exact R1|]. split;[exact A1|]. split;[lia|exact D1].
 - pose proof (lin3xy0_row.toll_ap k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Ta. pose proof Sp as (Ov & C64 & _).
   assert (Pf:lin3e725_tag.pricesFit d r x (x/2)) by exact (lin3i17_zone.cut_gaps d r x _ _ B ltac:(lia)).
   destruct (lin3e663_drift.reached_bar d r x (x/2) (le_n _) (Z.lt_le_trans _ _ _ Ta Tl)) as (Fo & _).
   pose proof (lin3e716_turn.digits_from d r (S j) x V Li Mk Fo x (le_n _)) as Dg.
   assert (H2:1<x/2) by (apply (Nat.div_le_lower_bound x 2 2);lia).
   assert (W0:wideMarker d r m=0) by exact (lin3x92_cap.marker_gone d r m Ov).
   intros q s Q H0. destruct (front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H). pose proof (Nat.Div0.mul_div_le x 2) as X2. unfold lin3f27_link.rowGrow in *. rewrite <-Te in Ov,C64,W0,Hi,Gr|-*. replace (x-x) with 0 in * by lia. cbn [lin3e716_iter.savedCount Nat.mul] in *.
   destruct (lin3xf5_read.gone_zeroL d r x mg fb x (x/2) q 3 s M1 ltac:((clear - Wd; lia)) Lu HB HC (le_n _) W0 H2 Pf Dg ltac:((clear - L64 Q; lia)) ltac:((clear - H2 Hi Q U13 Wd; lia)) Ov
     (fun T0=>lin3x92_scan.zero_fee d r x x (q+P+1) Pl Cl ltac:((clear; lia)) ltac:((clear - U13; lia)) ltac:((clear - H2 Hi Q U13 Wd; lia)) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j (PeanoNat.Nat.lt_le_incl _ _ K) J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;(first [clear - Wd; lia | clear; lia | lia]));(clear - C64 H1; lia))) H) as (o1 & l1 & e1 & Run1 & A1 & D1).
   cbn iota in A1.
   destruct (slot_reads mg v (q+P+3+x/2+(if fb then 1 else 0)) e1 R0 R2 Sl ltac:(destruct fb;(clear - H2 Lo Q Wd;lia)) ltac:(destruct fb;(clear - H2 Hi Q U13;lia)) A1) as (o2 & l2 & e2 & y & Run2 & A2 & W3 & D2).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact A2|]. split;[destruct fb;(clear - H2 U13 W3 Wd;lia)|].
   intro T. unfold lin3f27_link.rowRuns,lin3e766_roll.afterPasses. replace (S x-x) with 1 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite !Nat.add_0_r,W0. change (lin3e594_prefix.passGaps d r (S x) 0) with (@nil N). cbn [lin3e20_zone.trailRuns]. rewrite D1,D2. reflexivity.
Qed.
End Row.
End lin3ya4_up1.

Module lin3ya4_law0.
(* The laws of lin3xz3_high with the raised reading from FE and F1.
   lin3xz3_zero.ChildF knows the raised row from FE only; a row above a one-short carry can be entered on F1.
   child_both : the reading of the slot, the guards and the digits give ChildF and lin3ya4_up1.UpLink.   law_both : every row priced between AP and the toll, date + 1 < deadline, has such a law. *)
Import lin3b2_rle lin3e17_val lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e105_skel lin3e714_train lin3e93_sweep lin3e714_reserve
 lin3f10_guard lin3e227_upper lin3e525_tick lin3xu0_state lin3xv6_kind.
Local Notation AP := lin3e9_unit.AP.
Local Notation zeroRead := lin3xz3_zero.zeroRead.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Opaque p4 lin3e111_marg.BQ valueAt wideMarker tollL lin3e570_row.rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Definition RaiseC k j Sl f : Prop := raisedOK k j -> lin3ya4_up1.UpLink k j f (lin3xx7_law.lawRow k j (S (rM k j)) Sl).
Section Both.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Theorem child_both Sl f : 12<=rU k j -> S (rU k j)<rM k j -> 0<wideMarker (rD k j) (rR k j) (rM k j-1) -> lin3xz3_zero.rowG k j -> lin3e716_turn.digitOK (rD k j) (rR k j) (rM k j) -> (forall mg,rOK mg -> rOK (mg+1) -> zeroRead (dP (rD k j)) f Sl mg) ->
 lin3xz3_zero.ChildF k j Sl f /\ RaiseC k j Sl f.
Proof.
 intros X12 Jm Last Gd Dg Rd. split;[exact (lin3xz3_zero.child_from k j K J Sl f X12 Jm Last Gd Dg Rd)|].
 intros Rs f0 mg lo hi Nf M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. intros q s Q St0. destruct (lin3ya4_up1.front_rowAt _ _ _ _ _ Nf St0) as (fb & _ & St).
 pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. pose proof (lin3ya2_lean.row_clear k j (S (rU k j)) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) ltac:(lia)) as Cl.
 assert (R0:rOK mg) by (unfold rOK;lia). assert (R1:rOK (mg+1)) by (unfold rOK;lia). pose proof (Nat.Div0.mul_div_le (rU k j) 2) as X2.
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. set (x:=rU k j) in *. set (m:=rM k j) in *. set (P:=dP (rD k j)) in *.
 assert (Pr:P+3<=(m-x)*(P+3)) by (rewrite <-(Nat.mul_1_l (P+3)) at 1;apply Nat.mul_le_mono_r;lia).
 destruct (lin3ya4_up1.turns_from k j K J (S x) (x/2) ltac:(clear - X2 x;lia) fb mg q s ltac:(clear - X12 x;lia) Jm Cl Dg (Gd m (le_n _) Last)) as (o1 & l1 & e1 & w & Run1 & A1 & W1 & W2 & D1);
  [|exact R0|(clear - Jm L64 Q m x;lia)|fold m P;replace (S m-S x) with (m-x) by (clear - Jm m x;lia);(clear - Hi Jm P Q Wd m x;lia)|exact St|].
 { destruct Rs as [Sv|Sp];[left|right;exact Sp]. split;[exact Sv|]. apply (Gd (S m) ltac:(fold m;lia)). replace (S m-1) with m by lia. exact (saved_pos k j m (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(fold m;lia) Sv). }
 fold m P in W1,W2. replace (S m-S x) with (m-x) in W1,W2 by lia.
 destruct (Rd mg R0 R1 w e1 ltac:(clear - Jm Lo P Pr Q W1 Wd m x;lia) ltac:(clear - Hi Jm P Q W2 X12 m x;lia) A1) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
 do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3)|]. split;[exact M3|]. split;[(clear - Jm P Pr W1 W2 Wd Wy X12 m x;lia)|].
 intro T. unfold lin3xx7_law.lawRow. etransitivity;[exact (D1 _)|]. rewrite D3. reflexivity.
Qed.
End Both.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (price k j).
Local Notation X := (4^Z.of_nat (dP (rD k j)))%Z.
Hypothesis Jm : S u<m.
Hypothesis Last : 0<wideMarker d r (m-1).
Hypothesis Lo : (AP P<y)%Z.
Hypothesis Hi : (y<tollL P)%Z.
Local Notation leanS := (lin3xv4_visit.leanSlot d y (lin3e729_caller.returnFields d r u)).
Local Notation ready := (lin3xz3_high.ready k j K J5 Jm Last).
Local Notation floor49 := (lin3xz3_high.floor49 k j K J5).
Local Notation digits := (lin3xz3_high.digits k j K J5 Jm Last Lo).
Theorem child_band2 : u mod 2=0 -> (100*y<867*X)%Z -> lin3xz3_zero.ChildF k j (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u) /\ RaiseC k j (lin3xz3_band.bandSlot (lin3xz3_adic.floorR k j) d r u) (lin3xz3_band.bandFront P y u).
Proof.
 intros Ev Hb. pose proof floor49 as U. pose proof (lin3xz3_inst.band_row k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Jm Ev Lo Hb) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz3_inst.band_marks k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Jm Ev Lo Hb h ltac:(lia) L1)).
 - intros mg R0 R1. destruct (lin3xz3_band.band_child d r u (S j) (lin3xz3_adic.floorR k j) H mg R0 R1) as (gr & Gr & A). exact (lin3xz3_zero.zero_slot0 _ _ _ _ _ Gr A).
Qed.
Theorem child_odd2 : u mod 2=1 -> (100*y<=1066*X)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u) /\ RaiseC k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Od Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xy7_ap.ap_date k j h K J ltac:(lia) Jm Od Lo Hb Lh L1) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3ya4_lean0.lean_guards d r u h (S j) (H h Lh L1)).
 - intros mg R0 R1 w s Q Lim St. pose proof (H m (le_n _) Last) as H0. pose proof (proj1 (proj1 (lin3xu0_row.row_reg k j (PeanoNat.Nat.lt_le_incl _ _ K) J))) as Big.
   pose proof (lin3xv4_link.slot_ok d r u m (S j) H0) as Sl. destruct (lin3xv4_link.drop_nums d r u m (S j) H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rs & Ff).
   destruct (lin3ya4_lean0.lean_slot P _ y G Big (lin3xv4_link.low_band d r u m (S j) H0) Hb N3 N4 Gg mg sa sb w s R0 R1 Rs Q ltac:(lia) St) as (o & l & e & y1 & Run & M & Wy & D).
   exists o,l,e,y1. split;[exact Run|]. split;[rewrite <-Ff;exact M|]. split;[lia|exact D].
Qed.
Theorem child_high2 : (867*X<=100*y)%Z -> lin3xz3_zero.ChildF k j leanS (lin3xv4_link.leanFront u) /\ RaiseC k j leanS (lin3xv4_link.leanFront u).
Proof.
 intros Hb. pose proof floor49 as U. pose proof (fun h Lh L1=>lin3xz4_law.high_date k j h (PeanoNat.Nat.lt_le_incl _ _ K) J5 Jm Lh L1 Hb Hi) as H.
 apply (child_both k j K J);[lia|exact Jm|exact Last| |exact digits|].
 - intros h Lh L1. exact (lin3xz3_zero.guards_row d r u h (S j) (ready h) ltac:(lia) ltac:(lia) Lo (lin3xz4_row.layers _ _ _ _ _ _ (H h Lh L1))).
 - intros mg R0 R1. pose proof (H m (le_n _) Last) as H0. pose proof H0 as (R & _ & _ & _ & _ & _ & _ & A & B & Fo & _). pose proof (proj1 R) as Rs.
   pose proof (lin3xz4_row.slot_ok _ _ _ _ _ _ H0) as Sl. destruct (lin3xz4_row.drop_nums _ _ _ _ _ _ H0) as (N3 & N4).
   unfold lin3xv4_visit.leanSlot. cbv zeta. destruct (lin3e729_caller.returnFields d r u) as [[[j0 G] sa] sb]. destruct Sl as (Gg & Rd & Ff). rewrite <-Ff.
   exact (lin3xz3_high.slot_zeroF P (lin3xz4_num.fr k j) _ y G Fo Rs (proj1 Rs) A B N3 N4 Gg mg sa sb R0 R1 Rd).
Qed.
Theorem law_both : exists Sl f,lin3xx7_law.LawF k j Sl f /\ (u mod 4=3 -> f=lin3f27_link.F1) /\ lin3xz3_zero.ChildF k j Sl f /\ RaiseC k j Sl f.
Proof.
 assert (Rw:lin3xy4_law.rowDate k j m) by exact (conj Jm (conj (le_n _) Last)).
 destruct (Z_le_gt_dec (867*X) (100*y)) as [Hb|Hb].
 - do 2 eexists. split;[exact (lin3xz4_law.law_high k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Rw Hb Hi)|]. split;[exact (lin3xz3_high.lean_three k j)|exact (child_high2 Hb)].
 - apply Z.gt_lt in Hb. pose proof (Nat.mod_upper_bound u 2 ltac:(lia)) as M2. destruct (Nat.eq_dec (u mod 2) 0) as [Ev|Od].
   + do 2 eexists. split;[exact (lin3xz3_inst.band_law k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 Jm Ev Lo Hb Last)|]. split;[|exact (child_band2 Ev Hb)].
     intro M3. exfalso. clear -M3 Ev. pose proof (Nat.div_mod_eq u 4). pose proof (Nat.div_mod_eq u 2). lia.
   + assert (Od1:u mod 2=1) by lia. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia). assert (Hc:(100*y<=1066*X)%Z) by (clear - Hb Od;lia).
     do 2 eexists. split;[exact (lin3xz3_high.lean_law k j K J5 Jm Last Lo Hi Od1 Hc)|]. split;[exact (lin3xz3_high.lean_three k j)|exact (child_odd2 Od1 Hc)].
Qed.
End Row.
End lin3ya4_law0.

Module lin3ya4_short0.
(* The row one short of its deadline (date + 1 = deadline) from two readings of its slot.
   zeroReadX : lin3xz3_zero.zeroRead with the arrival lin3xu3_core.frontX 0: head digit 0, or KV one cell later (after a turn that leaves no marker behind the pass's last unit).
   oneRead   : lin3xz3_zero.zeroRead with head digit 1 (rowAt true, the front F1) in place of 0.
   shortBody, shortNx : the runs of such a row over a slot S0, and its exit front: f; but f1 when the deadline is its own and the entry front is F1.
   ShortRead k j : what is asked of the row: a slot S0, the entry's facts of the row (lin3xz1_state.AnyF), its gaps, and the two readings of S0;
   short_plain, short_raised : the child's walks, no layer and one layer;   The turn over a saved marker is lin3xt0_kvis.rewind_f.   short_state : ShortRead -> lin3ya4_list0.ShortState. *)
Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3f10_guard.rOK.
Local Opaque lin3e93_sweep.p4 valueAt wideMarker tollL lin3e594_prefix.passGaps lin3e729_caller.returnFields rowPrice.
Definition zeroReadX (P:nat) f (S0:list run->list run) mg : Prop := forall w s,Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+(4*P+13)<=limit P -> lin3xu3_core.frontX 0 mg P w s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ w<=y<=w+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf).
Lemma zero_of P f S0 mg : zeroReadX P f S0 mg -> lin3xz3_zero.zeroRead P f S0 mg.
Proof. intros A w s Q Lim H. exact (A w s Q Lim (or_introl H)). Qed.
Definition oneRead (P:nat) f (S0:list run->list run) mg : Prop := forall w s,Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+(4*P+13)<=limit P -> rowAt mg P true w 3 s ->
 exists o l e y,lin3f79_base.StepOKL s o l e /\ frontAt (mg+1) (Pnx P) f y e /\ w<=y<=w+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf).
Lemma zero_read P mg f S0 : lin3xz1_drops.eRead 0 P mg f S0 -> zeroReadX P f S0 mg.
Proof. intros A w s Q Lim H. destruct (A w s Q ltac:(lia) H) as (o & l & e & y & R & M & Y1 & Y2 & D). exists o,l,e,y. split;[exact R|]. split;[exact M|]. split;[lia|exact D]. Qed.
Lemma one_read P mg f S0 : lin3xz1_drops.f1Read 0 P mg f S0 -> oneRead P f S0 mg.
Proof. intros A w s Q Lim H. destruct (A w s Q ltac:(lia) H) as (o & l & e & y & R & M & Y1 & Y2 & D). exists o,l,e,y. split;[exact R|]. split;[exact M|]. split;[lia|exact D]. Qed.
Definition shortBody k j (S0:list run->list run) (b:bool) (T:list run) : list run := lin3e766_roll.afterPasses (rD k j) (rR k j) (S (rU k j)) (rU k j/2) (lim k j b) (S0 T).
Definition shortNx (f f1:lin3f27_link.front) (b:bool) (fr:lin3f27_link.front) : lin3f27_link.front := if b then f else lin3xz1_walk.edgeF f f1 fr.
Definition ShortRead k j : Prop := exists c S0 f f1,
 lin3xz1_state.AnyF k j c (shortBody k j S0) (shortNx f f1) /\ (c=true -> rU k j mod 4=0) /\
 lin3e725_tag.pricesFit (rD k j) (rR k j) (S (rU k j)) (rU k j/2) /\
 forall mg,rOK mg -> rOK (mg+1) -> lin3xz1_drops.eRead 0 (dP (rD k j)) mg f S0 /\ lin3xz1_drops.f1Read 0 (dP (rD k j)) mg f1 S0.
Definition ShortTarget : Prop := forall k j,8<=k -> k mod 4=0 -> 3<=j -> j+5<=k -> S (rU k j)=rM k j -> (price k j<rowToll k j)%Z -> ShortRead k j.
Section Row.
Variables k j : nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation x := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP d).
Hypothesis J1 : 1<=j.
Hypothesis Ed : S x=m.
Lemma half_ok : 2*(x/2)<=x /\ 49<=x /\ 6<=x/2.
Proof. pose proof (Nat.Div0.mul_div_le x 2). pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J5) as U. split;[lia|]. split;[exact U|]. apply Nat.div_le_lower_bound;lia. Qed.
Section Slot.
Variables (S0:list run->list run) (f f1:lin3f27_link.front).
Hypothesis Tg : lin3e725_tag.pricesFit d r (S x) (x/2).
(* No layer: the deadline is its own *)
Theorem short_plain mg fr lo hi : rOK mg -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+lin3xy6_rows.room k j false+4<=limit P ->
 lin3xz3_zero.zeroRead P f S0 mg -> oneRead P f1 S0 mg -> lin3xy6_walk.link mg (mg+1) P (Pnx P) fr (lin3xz1_walk.edgeF f f1 fr) lo hi (lin3xy6_rows.room k j false) (shortBody k j S0 false).
Proof.
 intros R0 L64 Lo Hi Z0 O1 q s Q H. pose proof half_ok as (X2 & X49 & X6). pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. assert (R1:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow in *. rewrite <-Ed in Hi|-*. replace (S x-x) with 1 in * by lia.
 pose proof Tg as (Len & Ga). destruct (lin3f27_link.gaps_front mg P fr _ q s R1 ltac:(lia) Ga ltac:(lia) ltac:(rewrite Len;lia) H) as (e1 & E1 & M1). rewrite Len in M1. pose proof (lin3f27_link.gapAdj_le fr (x/2)) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 assert (Bt:exists o l e y,lin3f79_base.StepOKL e1 o l e /\ frontAt (mg+1) (Pnx P) (lin3xz1_walk.edgeF f f1 fr) y e /\ q+x/2-lin3f27_link.gapAdj fr (x/2)<=y<=q+x/2-lin3f27_link.gapAdj fr (x/2)+(4*P+13) /\ forall T,den (S0 T) 0inf=o (den T 0inf)).
 { destruct (x/2) as [|c];[lia|]. destruct fr;cbn [lin3f27_link.afterGaps lin3f27_link.gapAdj lin3xz1_walk.edgeF] in *.
   all:match type of M1 with frontAt _ _ _ ?w _=>first [exact (O1 w e1 ltac:(clear - L64 Lo Q X6;lia) ltac:(clear - Hi L64 Q X6;lia) M1)|exact (Z0 w e1 ltac:(clear - L64 Lo Q X6;lia) ltac:(clear - Hi L64 Q X6;lia) M1)] end. }
 destruct Bt as (o2 & l2 & e2 & y & Run2 & M2 & Wy & D2). do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[(clear - Adj L64 Q Wy X6;lia)|].
 intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S x-S x) with 0 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2. reflexivity.
Qed.
(* One layer: the deadline raised by one, from FE or F1 *)
Theorem short_raised mg fr lo hi : fr<>lin3f27_link.FV -> rOK mg -> rOK (mg+1) -> 64<=lo -> Z.to_nat (mg-536870912)+(Pnx P+37)<=lo -> hi+lin3xy6_rows.room k j true+4<=limit P -> raisedOK k j ->
 zeroReadX P f S0 mg -> lin3xy6_walk.link mg (mg+1) P (Pnx P) fr f lo hi (lin3xy6_rows.room k j true) (shortBody k j S0 true).
Proof.
 intros Nf R0 R2 L64 Lo Hi Rs Z0 q s Q H0. pose proof half_ok as (X2 & X49 & X6). pose proof (lin3xu0_row.row_wide k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Wd. assert (R1:(1<=mg)%Z) by (unfold lin3f10_guard.rOK in R0;lia).
 destruct (lin3ya4_up1.front_rowAt _ _ _ _ _ Nf H0) as (fb & _ & H).
 pose proof (lin3xu0_row.row_plain k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Pl. pose proof (lin3xu0_row.row_rapid k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Rp. pose proof (lin3xu0_row.row_lined k j (PeanoNat.Nat.lt_le_incl _ _ K) J) as Li.
 pose proof (lin3xz1_rows.clear1 k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Ed) as Cl. pose proof (lin3xz1_rows.digits1 k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Ed) as Dg.
 destruct (lin3f56_lean.lean_triple d r (S x) Pl Rp ltac:(lia) Cl) as (Hp & Hm & He). assert (L:128<=P) by lia.
 unfold lin3xy6_rows.room,lin3xu0_level.cost,lin3f27_link.rowGrow,raisedOK in *. cbv zeta in Rs. rewrite <-Ed in Hi,Rs|-*. replace (S x-x) with 1 in * by lia.
 destruct Rs as [Sv|Sp].
 - destruct (lin3e725_tag.emitted_tags d r (S x) Pl) as (Len & Ga).
   pose proof (lin3xu0_row.row_ready k j (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia)) as (V & Lm & Rq & Du & _ & Mk).
   pose proof (lin3e766_growth.restart_visits d r (S j) x V Lm Rq Du Mk (lin3xz1_rows.over1 k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Ed) 0) as Ke. cbn [lin3e716_iter.savedCount] in Ke. rewrite Nat.add_0_r in Ke.
   set (c:=wideMarker d r (S x)) in *. assert (C0:0<c) by (unfold c;apply (saved_pos k j (S x) (PeanoNat.Nat.lt_le_incl _ _ K) J ltac:(lia) Sv)).
   assert (Cx:c<=x/2) by (pose proof Ke as (_ & Ft & _);unfold lin3e675_zero.fitsRow in Ft;cbv zeta in Ft;fold c in Ft;destruct Ft as [Ft|[Ft _]];(clear - Ft c;lia)).
   destruct (lin3f27_link.gaps_front mg P (lin3ya4_up1.frontB fb) _ q s R1 L Ga ltac:(lia) ltac:(rewrite Len;lia) (lin3ya4_up1.rowAt_front _ _ _ _ _ H)) as (e1 & E1 & M1). rewrite Len in M1.
   assert (M1':rowAt mg P fb (q+c-0) 3 e1) by (destruct c as [|c0];[lia|];destruct fb;exact M1).
   assert (Sc:lin3e716_iter.savedCount d r (S x) (x/2) 1=c) by (cbn [lin3e716_iter.savedCount];unfold c;f_equal;(clear;lia)).
   assert (Ly:lin3w24_tight.layersOK d r (S x) (x/2) 0) by (split;[exact C0|];split;[exact Cx|];split;[exact Ke|];split;[exact Tg|];intros a A;lia).
   destruct (lin3xt0_kvis.rewind_f d r (S x) L Li Hp Hm He mg (S x) (x/2) 0 fb (q+c-0) e1 R1 (le_n _) Ly ltac:(clear - C0 L64 Q c;lia) ltac:(destruct fb;(clear - Cx Hi Q Wd X2 X49 c;lia)) M1') as (o2 & l2 & e2 & w & Run2 & M2 & Sz & _ & D2). rewrite Sc in Sz.
   destruct (Z0 w e2 ltac:(destruct fb;(clear - Lo Q Sz Wd X6 c;lia)) ltac:(destruct fb;(clear - C0 Hi L64 Q Sz X49 c;lia)) M2) as (o3 & l3 & e3 & y & Run3 & M3 & Wy & D3).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E1) (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split;[destruct fb;(clear - C0 L64 Q Sz Wd Wy X49 X6 c;lia)|].
   intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S (S x)-S x) with 1 by lia. rewrite Sc,lin3e20_zone.trailRuns_den,lin3e331_unit.markers,D2,D3. reflexivity.
 - pose proof Sp as (Ov & C64 & _). assert (W0:wideMarker d r (S x)=0) by exact (lin3x92_cap.marker_gone d r (S x) Ov).
   destruct (lin3xf5_read.gone_zeroL d r (S x) mg fb (S x) (x/2) q 3 s R1 L Li Hm He (le_n _) W0 ltac:(clear - X6;lia) Tg Dg ltac:(clear - L64 Q;lia) ltac:(clear - Hi Q Wd X49;lia) Ov
     (fun T0=>lin3x92_scan.zero_fee d r (S x) (S x) (q+P+1) Pl Cl ltac:(clear;lia) ltac:(clear - X49;lia) ltac:(clear - Hi Q Wd X49 X6;lia) W0 T0 ltac:(rewrite lin3e93_sweep.p4_eq;pose proof (lin3xy0_row.toll_pos k j (PeanoNat.Nat.lt_le_incl _ _ K) J);assert (0<4^Z.of_nat P)%Z by (apply Z.pow_pos_nonneg;(clear - L;lia));(clear - C64 H1;lia))) H) as (o1 & l1 & e1 & Run1 & A1 & D1).
   cbn iota in A1. destruct (Z0 (q+P+3+x/2+(if fb then 1 else 0)) e1 ltac:(destruct fb;(clear - Lo Q Wd X6;lia)) ltac:(destruct fb;(clear - Hi Q X49;lia)) (or_introl A1)) as (o2 & l2 & e2 & y & Run2 & M2 & Wy & D2).
   do 3 eexists. exists y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split;[destruct fb;lia|].
   intro T. unfold shortBody,lin3e766_roll.afterPasses. cbn [lim]. rewrite <-Ed. replace (S (S x)-S x) with 1 by lia. cbn [lin3e716_iter.savedCount lin3e716_iter.rearAfter]. rewrite !Nat.add_0_r,W0. change (lin3e594_prefix.passGaps d r (S (S x)) 0) with (@nil N). cbn [lin3e20_zone.trailRuns]. rewrite D1,D2. reflexivity.
Qed.
End Slot.
Theorem short_state : ShortRead k j -> lin3ya4_list0.ShortState k j.
Proof.
 intros (c & S0 & f & f1 & A & M4 & Tg & Rd). exists (lin3xz1_state.Any c (shortBody k j S0) (shortNx f f1)). split;[exact A|].
 split;[|split;[|exact M4]].
 - intros fr mg lo hi M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3f10_guard.rOK;lia).
   destruct (Rd mg R0 R1) as (Z0 & O1). exact (short_plain S0 f f1 Tg mg fr lo hi R0 L64 ltac:(lia) ltac:(lia) (zero_of _ _ _ _ (zero_read _ _ _ _ Z0)) (one_read _ _ _ _ O1)).
 - intros Rs fr Nf mg lo hi M1 L64 Lo Hi. exists (mg+1)%Z. split;[lia|]. assert (R0:rOK mg) by (unfold lin3f10_guard.rOK;lia). assert (R1:rOK (mg+1)) by (unfold lin3f10_guard.rOK;lia).
   exact (short_raised S0 f Tg mg fr lo hi Nf R0 R1 L64 ltac:(lia) ltac:(lia) Rs (zero_read _ _ _ _ (proj1 (Rd mg R0 R1)))).
Qed.
End Row.
End lin3ya4_short0.

Module lin3ze2_short.
(* The child reads every unpaid row one short of its deadline: lin3ya4_short0.ShortTarget.
   The cases are those of lin3xz1_near.near_row, whose slots carry the child's two readings;  the carrying row by lin3xz9_law.carry_one and lin3xz1_near.carry_read.
   Every level k >= 8, k mod 4 = 0. *)
Import List lin3e20_zone lin3xv6_kind.
Theorem short_read k j : 8<=k -> 1<=j -> j+5<=k -> S (lin3xu0_row.rU k j)=lin3xu0_row.rM k j -> (price k j<rowToll k j)%Z -> lin3ya4_short0.ShortRead k j.
Proof.
 intros K8 J1 J5 Jm Un. assert (K:7<=k) by lia. pose proof (lin3xz1_rows.row_prem k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Jm) as H.
 destruct (lin3xz1_near.near_row _ _ _ _ _ _ H Un) as [(S0 & f & f1 & N)|(Cap & M4 & Ch)].
 - exists false,S0,f,f1. split;[exact (lin3xz1_rows.slot_state k j (PeanoNat.Nat.lt_le_incl _ _ K) J5 J1 Jm S0 f f1 Un N)|]. destruct N as (_ & Tg & _ & Rd). split;[discriminate|]. split;[exact Tg|]. intros mg R0 R1. exact (proj2 (Rd mg R0 R1)).
 - pose proof (lin3xy4_law.floor_of k j (PeanoNat.Nat.lt_le_incl _ _ K) J5) as U49. assert (U12:12<=lin3xu0_row.rU k j) by lia. exists true,(fun T=>trailRuns [lin3xz9_law.slotGap k j] T),lin3f27_link.FE,lin3f27_link.F1.
   split;[exact (lin3xz9_law.carry_one k j K8 J5 J1 (conj M4 (conj Jm (conj U12 Ch))) Cap)|]. split;[intros _;exact M4|]. split;[exact (lin3xz1_plain.tags_half _ _ _ _ (lin3xz1_near.low_plain _ _ _ _ _ _ H Un Cap))|].
   intros mg R0 R1. exact (proj2 (lin3xz1_near.carry_read _ _ _ _ _ _ H Un Cap M4 Ch mg R0 R1)).
Qed.
Theorem short_target : lin3ya4_short0.ShortTarget.
Proof. intros k j K9 _ J3 J5 Jm Un. apply (short_read k j K9);[lia|exact J5|exact Jm|exact Un]. Qed.
End lin3ze2_short.
