(* lin3yb7_w_xz7_kind (stage lin3xz7): A MISSED ROW OF THE LINE, FROM ITS SLOT, WITHOUT THE PREMISE 8 k + 400 <= h.
   Section One: a row by its rectangle (as lin3yb7_w_xz0_slot.One), its date by lin3xy9_clock.readyAt and lin3yb7_w_xz5_price.farAt only, 13 <= u, one visit more fits (S u < pm).
   slot_gives : a turn (turnsTo), a reading at every margin (lin3xx7_law.slotRead) and the guards of the layers give lin3yb7_w_xy2_lean.leanGives: row end, keep, the walk at the deadline, and one date past it with marker 0 SAVED OR SPENT.
   high_kind  : 867 X <= 100 price, price < toll, any parity (lin3xz4_row.high_row's readings; the distance to the toll by lin3yb7_w_xz5_price.deck_under).
   No level, no cap, no width. *)
From L3 Require lin3yb7_w_xy1_row lin3yb7_w_xy1_one lin3yb7_w_xy1_orbit lin3yb7_w_xy1_cone lin3yb1_date lin3yb1_four lin3yb1_kind.
From L3 Require lin3xv4_visit lin3xv4_link lin3xw4_visit lin3xw4_link lin3xw4_row lin3xw4_res lin3xw4b_link lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xu0_row lin3xu2_core lin3xu2_row lin3xu2_seed lin3xy0_link lin3ya8_z_xv4_link lin3e776_enough.
From L3 Require lin3e766_growth lin3e766_turn lin3e732_parent lin3e729_caller lin3e729_row lin3e665_align lin3e305_room lin3i43_root lin3i43_lean lin3i43_rows lin3i37_row lin3e735_plain lin3e725_tag lin3e722_price lin3e716_iter lin3e716_turn lin3exv_edge lin3h78_wide lin3xe3_num lin3e653_find.
From L3 Require lin3ex6u_c_i37_row lin3ex6u_c_i41_prices lin3ex6u_y01h_orbit lin3xs6_z_f10_guard lin3e659_bound lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e695_turn lin3e318_three lin3e27_geo lin3e38_lvl lin3e38_sz lin3e42_fast lin3e39_inst lin3e227_upper lin3e9_unit lin3x17_row lin3f27_link lin3f56_lean lin3e714_train lin3e664_prefix lin3e664_solid lin3e565_seed lin3e565_tail lin3e772_index lin3e774_residue.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3ex6u_y01h_orbit lin3b2_rle lin3e570_row lin3xy2_tape lin3yb7_w_xy2_rows.
From L3 Require lin3xz4_row lin3xz4_num lin3yb7_w_xz5_price lin3xy9_clock lin3e695_turn lin3v13_scan lin3e766_view lin3xz0_layer lin3xy4_walk lin3yb7_w_xy2_kind lin3yb7_w_yb1_ckind lin3xx7_law lin3xx7_link lin3xx7_strip lin3xx7_read lin3xw4_read lin3yb7_w_xy2_lean lin3yb7_w_yb1_kindA lin3xy0_row lin3yb1_rect lin3w11_rows lin3e39_inst.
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
Hypothesis I : i+5<=ka.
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
Hypothesis Rdy : lin3xy9_clock.readyAt ka (S i) u.
Hypothesis Far : lin3yb7_w_xz5_price.farAt ka i u.
Hypothesis U13 : 13<=u.
Hypothesis Zero : (valueAt d r (D0-1) 0<=AP (dP d))%Z.
Hypothesis Upm : S u<pm.
Hypothesis Pm : pm<=D0<=S pm.
Let K7 : 7<=ka. Proof. clear - K. lia. Qed.
Let Viab := lin3yb7_w_xy2_lean.Vi d W xs h q R.
Let Rg := lin3yb7_w_xy2_lean.RA d W xs h q R.
Let Plain := lin3yb7_w_xy2_lean.Pl n i d W xs h q K El Ek Ep R.
Let Szs := lin3yb7_w_xy2_lean.sizes d W xs h q R.
Lemma marked : lin3e695_turn.markedFrom d r u.
Proof. exact (lin3i37_row.marked_age d r u (S i) (proj1 Viab) Co El (lin3xy9_clock.ready_age ka (S i) u _ Dh Rdy)). Qed.
Lemma durable : lin3e665_align.durable d r u. Proof. exact (lin3i37_row.durable_marked d r u (proj1 Viab) (proj1 Li) marked). Qed.
Lemma ready m : lin3e729_row.readyRow d r (S i) u m.
Proof. intros _. exact (conj Viab (conj El (conj Ra (conj durable (conj Li marked))))). Qed.
Lemma clear_up : lin3f56_lean.clearOK d r (S u).
Proof. exact (proj1 (lin3xy9_clock.ready_lean d r ka (S i) (S u) K7 ltac:(clear - I;lia) Ep El Ek Plain Ra (lin3xy9_clock.ready_up _ _ _ _ (Nat.le_succ_diag_r u) Rdy))). Qed.
Let Lt : S u<D0. Proof. pose proof Pm as A. pose proof Upm as B. clear - A B. lia. Qed.
Hypothesis Over : (AP P<y)%Z.
Lemma money : (dM d<y)%Z.
Proof. destruct Szs as (A & B & _). pose proof Mny as C. pose proof Over as D. clear - A B C D. lia. Qed.
Lemma keep_u o : keepM d r u pm (Some o).
Proof. split;[exact Upm|]. split;[exact Viab|]. split;[exact Ra|]. split;[exact Li|]. exact (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money). Qed.
Lemma row_okay : lin3h97_row.rowOK d r (S u).
Proof.
 destruct (lin3f56_lean.lean_triple d r (S u) Plain Ra ltac:(pose proof U13 as U;clear - U;lia) clear_up) as (Hp & Hm & He). split;[pose proof (proj2 (proj2 Szs)) as B;pose proof U13 as U;clear - U B;lia|exact (conj Li (conj Hp (conj Hm He)))].
Qed.
Lemma mark_at m : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> 0<wideMarker d r (m-1).
Proof. intros Hm Z0. exact (lin3yb7_w_xy2_lean.mark_pos d xs m ltac:(pose proof U13 as U;clear - Hm U;lia) Z0). Qed.
(* FROM THE SLOT TO THE ROW *)
Section Slot.
Variables (S0:list run->list run) (f:lin3f27_link.front).
Hypothesis Turn : turnsTo d r u S0.
Hypothesis Read : forall mg,lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> lin3xx7_law.slotRead P mg f S0.
Hypothesis Guards : forall m,S u<m -> 0<wideMarker d r (m-1) -> lin3v13_scan.guardsV d r (S u) (u/2) (m-S u).
Lemma saved_at m mg fr lo hi : S u<m -> (valueAt d r (m-1) 0<=AP P)%Z -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+rowGrow d r u m+4<=lin3e714_train.limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (f,3) lo hi (rowGrow d r u m) 1 (fun T=>lin3e766_roll.afterPasses d r (S u) (u/2) m (S0 T)).
Proof.
 intros Hm Z0 R0 R1 L1 L2. pose proof (mark_at m Hm Z0) as Mk.
 exact (lin3xy4_walk.saved_gen d r u m (proj2 (proj2 Szs)) Plain row_okay Hm Mk (Guards m Hm Mk) S0 f mg fr lo hi (Read mg R0 R1) R0 R1 L1 L2).
Qed.
Theorem slot_gives : lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm S0 f ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 intro v. pose proof (proj2 (proj2 Szs)) as Bg.
 split;[exact (turn_end d r h q pm v S0 Q (lin3yb7_w_xy1_one.fund_rect d r W xs h q _ R (lin3yb7_w_xy1_orbit.half2 _ _) eq_refl Q) (keep_u _) Turn)|]. split;[exact (keep_u _)|]. split.
 - intros mg fr lo hi Mg _ _ L1 L2. destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1). exact (saved_at D0 mg fr lo hi Lt Zero R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
 - intros [Z1|Sp] mg fr lo hi Mg Nf _ L1 L2;destruct (lin3yb7_w_xy2_lean.rok1 mg Mg) as (R0 & R1).
   + refine (saved_at (S D0) mg fr lo hi ltac:(pose proof Lt as X;clear - X;lia) _ R0 R1 (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2). replace (S D0-1) with D0 by (clear;lia). exact Z1.
   + assert (Au:(11*4^Z.of_nat P<=2*AP P)%Z) by (rewrite Ep;exact (lin3yb1_four.room_ap ka i K7)).
     assert (T0:(0<=lin3e227_upper.tollL P)%Z) by (pose proof (lin3h78_wide.toll_form _ (proj1 Rg)) as Tf;destruct Szs as (_ & Sp1 & _);clear - Tf Sp1;lia).
     pose proof (lin3e766_growth.restart_visits d r (S i) u Viab El Ra durable marked money (D0-S u)) as (_ & _ & _ & Dg & _). replace (S u+(D0-S u)) with D0 in Dg by (pose proof Lt as X;clear - X;lia).
     exact (lin3xx7_law.gone_gen d r u D0 Bg Plain Ra Li ltac:(pose proof U13 as U;clear - U;lia) Lt clear_up (Guards D0 Lt (mark_at D0 Lt Zero)) Sp (lin3yb7_w_xy2_lean.two_marks d r D0 ltac:(pose proof Lt as X;pose proof U13 as U;clear - X U;lia) Au Sp) Dg T0
       S0 _ mg fr lo hi (Read mg R0 R1) R0 R1 (Nf eq_refl) (lin3yb7_w_xy2_lean.floor_low d mg lo L1) L2).
Qed.
End Slot.
(* FROM 8.67 X TO THE TOLL *)
Section High.
Hypothesis Hi : (867*4^Z.of_nat P<=100*y)%Z.
Hypothesis Un : (y<tollL P)%Z.
Lemma high_date m : S u<m -> 0<wideMarker d r (m-1) -> lin3xz4_row.highDate d r u m (S i) (lin3xz4_num.fr ka i).
Proof.
 intros Hm Mk. unfold lin3xz4_row.highDate. cbv zeta.
 split;[exact Rg|]. split;[exact Plain|]. split;[exact (lin3yb7_w_xy2_lean.Kp0 n i d K Ek)|]. split;[exact (ready m)|]. split;[exact Hm|]. split;[pose proof U13 as U;clear - U;lia|].
 split;[exact money|]. split;[exact Hi|]. split;[exact (lin3yb7_w_xz5_price.deck_under ka i d r u K7 I (proj1 Viab) El Ek Ep Far Un)|]. split;[rewrite Ep;exact (lin3yb7_w_xz5_price.line_floor ka i K7 I)|].
 split;[exact Mk|]. split;[exact (lin3yb7_w_xy2_lean.early n i d W xs h q K El Ek Ep R)|exact clear_up].
Qed.
Definition highSlot : list run->list run := lin3xv4_visit.leanSlot d y (returnFields d r u).
Lemma high_turns : turnsTo d r u highSlot.
Proof.
 pose proof (high_date D0 Lt (mark_at D0 Lt Zero)) as H.
 intros T z j G a b Rt EF. unfold highSlot. rewrite EF. pose proof Rt as (Pres & View & Tail). rewrite EF in View.
 pose proof (lin3e732_parent.clock_keep d r u z T Pres) as Old.
 assert (Room:lin3xv4_visit.lean_room P y G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. split;[|exact (conj (proj2 (proj2 Szs)) (lin3xz4_row.even_over _ _ _ _ _ _ H))].
     destruct (lin3xw4_visit.even_slot d r u ltac:(pose proof U13 as U;clear - U;lia) E) as (js & g & b' & E'). rewrite E' in EF. injection EF as _ <- _ _. reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(clear;lia)) as X;clear - X O;lia).
     destruct (lin3e766_view.odd_base d r u ltac:(pose proof U13 as U;clear - U;lia) O1) as (j1 & G1 & b1 & E1). rewrite E1 in EF. injection EF as _ _ <- _.
     destruct (lin3e766_turn.spare_room _ _ _ _ _ _ _ Viab Pres View) as [Mn Rm]. split;[exact Mn|clear - Rm;lia]. }
 exact (lin3xv4_visit.lean_turn d r u j G a b T Viab Ra durable Li marked (proj1 Old) Room (conj Over Un)).
Qed.
Theorem high_kind : lin3yb7_w_xy2_lean.leanGives d xs h q D0 pm highSlot (lin3xv4_link.leanFront u) ((valueAt d r D0 0<=AP P)%Z \/ spentMark d r D0).
Proof.
 apply slot_gives;[exact high_turns| |].
 - intros mg R0 R1. exact (lin3xz4_row.slot_read _ _ _ _ _ _ (high_date D0 Lt (mark_at D0 Lt Zero)) mg R0 R1).
 - intros m Hm Mk. exact (lin3xz4_row.layers _ _ _ _ _ _ (high_date m Hm Mk)).
Qed.
End High.
End One.
