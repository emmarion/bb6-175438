(* lin3yb7_w_xz0_slot (stage lin3xz0): FROM A SLOT TO A ROW KIND ON THE LINE.
   slot_kind : one row given by its rectangle, even or odd date u = thirdDate h + q, price between 4^P and AP, ANY tape writer `back` that the turn leaves behind (lin3xx7_strip.deepWalk), whose slot a register reads
               (lin3xx7_law.slotRead, front f): row end, one visit more, the walk at the deadline, and one date past it with marker 0 saved or spent.   A row like this does not carry.
   So a new tape shape needs a deepWalk and a slotRead only.   No level, no cap, no width. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
Import ListNotations.
Unset Nia Cache.
Unset Lia Cache.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation spentMark := lin3exv_edge.spentMark.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation FV := lin3f27_link.FV.
Local Notation rD := lin3xu0_row.rD.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Notation scale := lin3e774_residue.scale.
Section One.
Variables (n i:nat) (d:ldat) (W:Z) (xs:nat->Z) (h q D0 pm:nat).
Local Notation ka := (level n).
Local Notation r := (xs 0).
Local Notation u := (thirdDate h+q).
Local Notation P := (dP d).
Local Notation y := (rowPrice d (xs 0) (thirdDate h+q)).
Hypothesis K : 9<=ka<=ka.
Hypothesis I : i+4<=ka.
Hypothesis El : dlam d=lamT (S i).
Hypothesis Ek : dkap d=kapT ka (S i).
Hypothesis Ep : dP d=PL ka (S (S i)).
Hypothesis R : lin3x17_row.rowRect d W xs (8+4*h+q) ((8+4*h+q)/2).
Hypothesis Ra : lin3e318_three.rapid d.
Hypothesis Li : lin3e695_drop.linedUp d.
Hypothesis Co : lin3e579_class.compatible d.
Hypothesis Dh : dh d<=4*ka+20.
Hypothesis Mny : (4*dM d<=4^Z.of_nat (dP d))%Z.
Hypothesis Q : q<=3.
Hypothesis Big : lin3yb7_ready.dateOK ka (S i) u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Hypothesis Fh : dh d=dh (rD ka i).
Hypothesis Fc : dc d=dc (rD ka i).
Hypothesis Cap : (y<=AP P)%Z.
Hypothesis Hi : (4^Z.of_nat P<=y)%Z.
Let U13 : 13<=u := lin3yb7_w_xy2_lean.u13 n i h q Big.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Plain := lin3yb7_w_xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Marked := lin3yb7_w_xy2_lean.Mk n i d W xs h q El R Co Dh Big.
Let Dur := lin3yb7_w_xy2_lean.Du n i d W xs h q El R Li Co Dh Big.
Let Szs := lin3yb7_w_xy2_lean.sizes d W xs h q R.
Let Clr := lin3yb7_w_xy2_lean.Cl n i d W xs h q K I El Ek Ep R Ra Big.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (_ & B & _). pose proof Mny as C. pose proof Hi as D. clear - B C D. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof. split;[exact Upm|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money). Qed.
Lemma price_top : (0<y /\ 100*y<=1066*4^Z.of_nat P)%Z.
Proof. destruct Szs as (Ap & Sp & Bg). pose proof Hi as Lo. pose proof Cap as C. clear - Lo C Ap Sp. lia. Qed.
Lemma guards_at m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xz0_layer.layerDate d r u m (S i).
Proof.
 intros Hm Z0. split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3yb7_w_xy2_lean.Kp0 n i d K Ek)|]. split;[exact (lin3yb7_w_xy2_lean.rdy n i d W xs h q El R Ra Li Co Dh Big m)|]. split;[exact Hm|]. split;[clear - U13;lia|].
 split;[exact money|]. split;[exact (proj1 price_top)|]. split;[exact (proj2 price_top)|exact (lin3yb7_w_xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0)].
Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
(* FROM THE SLOT TO THE ROW: the tape left by the word above, written back by the returning register, and read by the next one *)
Variables (back:nat->Z->N->list run->list run) (f:lin3f27_link.front).
Hypothesis Walk : lin3xx7_strip.deepWalk d r u back.
Hypothesis Slot : exists j g b,returnFields d r u=(j,lin3e525_tick.sixGap P,Some g,b) /\ lin3e776_enough.enoughSlot P g.
Definition slotRear : list run->list run := fun T=>lin3xw4_visit.deepSlot back d y (returnFields d r u) T.
Hypothesis Read : forall mg,lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f slotRear.
Lemma slot_turns : turnsTo d r u slotRear.
Proof.
 intros T z j G a b _ EF. unfold slotRear. pose proof (proj2 (proj2 Szs)) as Bg. pose proof (lin3yb7_w_xy2_lean.scales n i d K I Ep Fh) as (H2 & H3).
 pose proof (lin3xz0_layer.old_intact d r u D0 (S i) (guards_at D0 Lt Zero)) as Old.
 destruct Slot as (js & g & b' & F & Fee). rewrite EF in F. injection F as -> -> -> ->. rewrite EF.
 exact (lin3xx7_strip.deep_turn d r u Viab Ra ltac:(clear - U13;lia) ltac:(clear - H2 H3;lia) Cap back js g b' T Walk Fee).
Qed.
Lemma row_okay : lin3h97_row.rowOK d r (S u).
Proof.
 destruct (lin3f56_lean.lean_triple d r (S u) Plain Ra ltac:(clear - U13;lia) Clr) as (Hp & Hm & He). split;[pose proof (proj2 (proj2 Szs)) as B;clear - U13 B;lia|exact (conj Li (conj Hp (conj Hm He)))].
Qed.
Lemma slot_saved m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m+4<=lin3e714_train.limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m) 1 (fun T=>lin3e766_roll.afterPasses d r (S u) (u/2) m (slotRear T)).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (guards_at m Hm Z0) as H.
 exact (lin3xy4_walk.saved_gen d r u m (proj2 (proj2 Szs)) Plain row_okay Hm (lin3yb7_w_xy2_lean.mark_pos d xs m ltac:(clear - Hm U13;lia) Z0) (lin3xz0_layer.layers d r u m (S i) H) slotRear f mg fr lo hi (Read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem slot_kind : lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm slotRear f ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. pose proof (guards_at D0 Lt Zero) as H. pose proof (proj2 (proj2 Szs)) as Bg.
 split;[exact (turn_end d r h q pm v slotRear Q (lin3yb7_w_xy1_one.fund_rect d r W xs h q _ R (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl Q) (keep_u _) slot_turns)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1). exact (slot_saved D0 mg fr lo hi Lt Zero R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (slot_saved (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra Dur Marked money (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     exact (lin3xx7_law.gone_gen d r u D0 Bg Plain Ra Li ltac:(clear - U13;lia) Lt Clr (lin3xz0_layer.layers d r u D0 (S i) H) Sp (lin3yb7_w_xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;clear - X U13;lia) Au Sp) Dg T0
       slotRear _ mg fr lo hi (Read mg R0 R1) R0 R1 (Nf eq_refl) (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
Qed.
End One.
