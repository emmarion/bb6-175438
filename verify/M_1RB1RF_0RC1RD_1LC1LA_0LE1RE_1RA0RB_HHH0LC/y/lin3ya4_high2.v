(* lin3ya4_high2, by hand (stage lin3ya4; after lin3xy6_law.low_law): THE COLLISION CELL OF ANY ROW AS A STATE OF THE ROW.
   A row at a date 0 mod 4, price at most AP, 15 A over 352 tops and at most 472 tops: the visit leaves the rung-0 tape, and both registers read it (lin3ya4_high1.cell_reads), at every margin.
   rowRest : the rest of the row's fee;   cell_law : the law and the child's reading, or the rest is thin (lin3xw8b_num.thin7);   cell_state : lin3xy6_rows.GoodK.   No level cap, no width, no test. *)

From L3 Require lin3ya4_high0 lin3ya4_high1 lin3xy6_law lin3xy6_rows lin3xw8b_num lin3xy4_walk lin3xx7_state lin3e271_full lin3xx7_law lin3ya2_lean lin3xs6_z_f27_link.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx7_strip lin3xw4_visit lin3xw4_row lin3xy0_row lin3e716_iter lin3f56_lean lin3h97_row lin3e766_roll lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3i03_meter lin3ya8_z_xu3_core lin3ya8_z_xv4_link lin3e729_caller lin3w11_rows lin3h78_wide lin3e305_room lin3i12_fee lin3e714_train lin3xu2_row lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw4_res lin3f27_link.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
Local Notation frontAt := lin3xs6_z_f27_link.frontAt.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation slot0 := lin3xy6_law.slot0.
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
 intros Jm' Last'. pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (proj1 Rs0) as Big. pose proof even0 as Ev.
 pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ Big) as Sp. assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 assert (On:lin3xu2_core.onStrip P 0 y).
 { assert (E1:(scale P=4*scale (P-1))%Z) by (rewrite <-lin3e774_residue.scaleS;f_equal;lia).
   unfold lin3xu2_core.onStrip,lin3e775_seed.lowStart in *. unfold chargeAt in *. cbn [lin3xu2_seed.raise]. replace (S (P-1)) with P by lia. rewrite !lin3e774_residue.scaleS. change X with (scale P) in *. lia. }
 destruct (lin3xw4_row.row_scale k j K J) as (H2 & H3).
 pose proof (lin3xu0_row.row_ready k j K J ltac:(lia)) as Rd.
 unfold lin3ya4_high0.cellDate. cbv zeta. change (rowPrice d r u) with y.
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact Rd|]. split;[lia|]. split;[lia|].
 unfold chargeAt in Lo,Hi.
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[lia|]. split;[lia|]. split.
 - split;[exact Ev|]. split;[exact Cap|]. split;[exact (conj On M4)|]. split;[exact H2|]. split;[lia|]. split;[lia|].
   apply (lin3xw4_res.row_windowed k j y K J). destruct Rd as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
 - split;[exact Last'|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|]. exact (lin3ya2_lean.row_clear k j (S u) K J ltac:(lia) ltac:(lia)).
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
 destruct (Rds 1 9%Z ltac:(clear;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)) as [T|_];[left;exact T|].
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
   replace (q+(4*P+13)) with (q+4*P+13) by lia. exact M. }
 split.
 { apply (lin3xy6_law.law_from13 k j K J U13 Jm Last Ev).
 - exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)).
 - intros A R z e Fl Wk St Rt.
   apply (lin3xx7_strip.deep_visit (fun P=>lin3xu2_row.cascadeBack P 0) A d r (S j) u m R z e Fl Wk ltac:(lia) Rdy Q ltac:(lia) Cap Ev ltac:(lia));[|rewrite F;exact Fee|exact St|exact Rt].
   exact (lin3xx7_strip.low_walk d r u V Rp Du Old ltac:(lia) ltac:(lia) Cap H2 0 N1 W On).
 - intros m' Dm Dl mg fr lo hi R0 R1 Q1 Q2. pose proof (date_cell m' Dm Dl) as H'.
   destruct (lin3f56_lean.lean_triple d r (S u) Pl Rp ltac:(lia) (lin3ya2_lean.row_clear k j (S u) K J ltac:(lia) ltac:(lia))) as (Hp & Hm & He).
   assert (Ok:lin3h97_row.rowOK d r (S u)) by (split;[lia|exact (conj Li (conj Hp (conj Hm He)))]).
   exact (lin3xy4_walk.saved_gen d r u m' (proj1 (proj1 RA)) Pl Ok Dm Dl (lin3ya4_high0.layers d r u m' (S j) 0 H') S1 FV mg fr lo hi (Sr mg R0 R1) R0 R1 Q1 Q2).
 - exact (lin3ya4_high0.layers d r u m (S j) 0 H).
 - apply Sr;unfold lin3xs6_z_f10_guard.rOK;lia. }
 intros mg R0 R1. exists (4*P+13). split;[lia|]. intros q s Q1 Q2 M. unfold S1,lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 assert (Q3:q+4*P+13<=limit P) by (clear -Q2;rewrite Nat.add_assoc in Q2;exact Q2).
 destruct (Go 0 mg ltac:(clear;lia) R0 R1 q s Q1 Q3 (or_introl M)) as (o & l & e & St & Me & D). exists o,l,e. split;[exact St|]. split;[|exact D].
 replace (q+(4*P+13)) with (q+4*P+13) by lia. exact Me.
Qed.
Theorem cell_state : lin3xw8b_num.thin7 P (rowRest k j) \/ exists st,lin3xy6_rows.GoodK k j st /\ lin3xx7_state.xCarry st=false.
Proof.
 destruct cell_law as [T|(Sl & Lf & Rd)];[left;exact T|right]. exists (lin3xx7_state.Law Sl FV). split;[|reflexivity].
 split;[|exact (conj (lin3xy6_rows.even_row k j K J U13 Jm Last even0 Cap) Rd)]. split;[exact U13|]. split;[exact Lf|]. intro E3. exfalso. rewrite M4 in E3. discriminate E3.
Qed.
End Row.
