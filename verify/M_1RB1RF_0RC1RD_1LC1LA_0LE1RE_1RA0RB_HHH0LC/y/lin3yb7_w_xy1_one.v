(* lin3yb7_w_xy1_one (stage lin3xy1), written by work/lin3xy1/gen.py: gate, cut (fit_rect), unpaid row (one_due, due_free), paid row visited once more (gone_paid). The marker bound of the row's rectangle is K0 with 7+4h+q <= 2 K0 (before: 5+2h, one marker more than a row at slot 0 or 1 ever has). Proofs of the source otherwise unchanged. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3yb7_w_xy1_due1 lin3yb7_w_xy1_due2 lin3yb7_w_xy1_row.
From L3 Require lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_fin lin3e227_upper lin3e318_three lin3e570_row lin3e573_order lin3e579_class lin3e659_bound lin3e664_prefix lin3e695_drop lin3e653_find lin3e714_train lin3e716_iter lin3e716_rear lin3e716_turn lin3e725_tag lin3e729_slots lin3e672_lean lin3e93_sweep lin3e257_budget lin3e565_seed lin3f27_fold lin3f27_link lin3f56_lean lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3h68_price lin3h68_root lin3h78_wide lin3h97_row lin3h97_scan lin3i38_kept lin3i38_root lin3i42_link lin3i43_cut lin3i43_rows lin3v09_root lin3v11_tie lin3v13_scan lin3x92_cap lin3x92_scan lin3xb1_again lin3xf3_root lin3xf5_mark lin3xg2_row lin3xi2_link lin3xs6_z_xi2_link lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3xs6_z_x12_guard lin3xs6_z_v13_link lin3xt3_lcut lin3xb7_cut lin3xf4_cut lin3w18_low lin3w09_cut lin3xt8_root lin3e735_plain lin3e579_speed lin3x17_row lin3x12_guard lin3ex6u_c_i37_row lin3ex6u_c_i43_cut lin3ex6u_c_x12_guard lin3i37_row lin3i43_lean lin3ya8_z_xt0_tall lin3exv_edge lin3yb1_date lin3yb1_zero lin3yb1_own lin3yb1_root lin3w13_rootg lin3e669_origin lin3e259_index lin3x12_line.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e41_tow lin3e227_upper lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_head lin3e664_prefix lin3e664_solid lin3e695_drop lin3e695_turn lin3e695_edge lin3e716_rear lin3e716_turn lin3e716_iter lin3e766_roll lin3e318_three lin3e39_inst lin3e9_unit lin3e725_tag lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation linkAt := lin3ya8_z_xt0_tall.linkAt.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation spentMark := lin3exv_edge.spentMark.
From L3 Require lin3xg2_row lin3xt3_lorbit lin3xt3_lrows lin3xt3_lcut lin3xs6_z_x12_guard lin3w09_cut lin3ex6u_c_h50_bridge lin3ex6u_c_i37_row lin3e774_residue lin3e774_land lin3yb1_again.
From L3 Require Import lin3e570_chain lin3e583_block lin3yb1_again.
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
 intros Hq L Ra Li Co Age T Hu. pose proof (fund_rect Hq) as Fu. subst r. pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d (x 0%nat) _ i (proj1 V) Co L Age) as M. destruct (lin3i37_row.turn_atoms d (x 0%nat) _ i V Ra L Li M T) as (F & Fo & Du & _).
 exact (conj (conj Hq Fu) (conj (conj V (conj L (conj Ra (conj Li Du)))) (conj Hu (conj F (conj Fo M))))).
Qed.
End Rect.
Section Due.
Local Notation goodAt d y := (lin3e774_residue.middle (dP d) y -> lin3e774_land.good (dP d) (dh d) (lin3e774_residue.startT (dP d) y)).
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation compatible := lin3e579_class.compatible.
Local Notation freeG := lin3xs6_z_x12_guard.freeG.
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
   exact (lin3yb7_w_xy1_due1.shape_u ka i d W xs h mm jT K0 K7 I El Ek Ep R ltac:(clear - HK0;lia) Ra Li Co Mny Ag Lt2 Edg Gd Lw Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
 - left. rewrite (lin3xt3_lcut.due_odd d _ h q Q).
   exact (lin3yb7_w_xy1_due2.shape_x ka i d W xs h q mm jT K0 K7 I El Ep Q R HK0 Ra Li Co Ag Bg Lt2 Cp Tl (conj J1 T1) [] P0 g h mm [] EP Eg (le_n _) (lin3w09_cut.cl_nil _ _ h h (le_n _))).
Qed.
Lemma due_free ka (i:nat) d W xs h q mm i0 mg fr K0 : 7<=ka -> 7+4*h+q<=2*K0 -> (i<=ka)%nat -> dlam d=lamT i -> dkap d=kapT ka i -> dP d=lin3e38_lvl.PL ka (S i) -> lin3x17_row.rowRect d W xs (8+4*h+q) K0 -> rapid d -> linedUp d -> compatible d ->
 (4*dM d<=4^Z.of_nat (dP d))%Z -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> lin3yb7_ready.dateOK ka i (thirdDate h+q) ->
 S (thirdDate h+q)<mm -> lin3xt3_lrows.dueKind i0 d (xs O) (thirdDate h+q) q -> (tollL (dP d)<=rowPrice d (xs O) (S (thirdDate h+q)))%Z ->
 (exists jT,jT+1<=S (thirdDate h+q)/2 /\ (tollL (dP d)<=lin3e573_order.valueAt d (xs O) (S (thirdDate h+q)) jT)%Z) ->
 (lin3e573_order.valueAt d (xs O) mm 0<=lin3e9_unit.AP (dP d))%Z -> (1<=mg<=mg)%Z ->
 freeG mg d (xs O) (S (thirdDate h+q)) (S mm) (lin3xt3_lcut.dueOf d (xs O) (thirdDate h+q)) (fr,3) (lin3xt3_lcut.dueFront q,3).
Proof.
 intros K7 HK0 I El Ek Ep R Ra Li Co Mny Ag Bg Lt Du Tl (jT & J1 & T1) Ze Mg.
 destruct Du as [(Q & Edg & Cp & Lw & _)|(Q & Cp)].
 - rewrite (lin3xt3_lcut.due_even d _ h q Q). subst q. exact (lin3yb7_w_xy1_due1.spent_free ka i d W xs h mm jT K0 K7 I El Ek Ep R ltac:(clear - HK0;lia) Ra Li Co Mny Ag Bg Lt Cp Lw Tl (conj J1 T1) Ze mg fr Mg).
 - rewrite (lin3xt3_lcut.due_odd d _ h q Q). exact (lin3yb7_w_xy1_due2.cross_free ka i d W xs h q mm jT K0 K7 I El Ek Ep Q R HK0 Ra Li Co Mny Ag Bg Lt Cp Tl (conj J1 T1) Ze mg fr Mg).
Qed.
End Due.
Theorem gone_paid k i (d:ldat) W (x:nat->Z) h q h1 mg fr K0 : 7+4*h+q<=2*K0 -> 7<=k -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) -> lin3x17_row.rowRect d W x (8+4*h+q) K0 ->
 i<=k -> q<=3 -> rapid d -> linedUp d -> lin3e579_class.compatible d -> S (dh d)<=lin3e579_speed.speed i*(thirdDate h+q-(thirdDate h+q)/2) -> (tollL (dP d)<=rowPrice d (x 0%nat) (thirdDate h+q))%Z -> 5<=h1 ->
 keepRow d (x 0%nat) (thirdDate h+q) h1 -> (valueAt d (x 0%nat) (h1-1)%nat 0%nat<=AP (dP d))%Z -> lin3yb7_ready.dateOK k i (thirdDate h+q) -> (11*4^Z.of_nat (dP d)<=2*AP (dP d))%Z -> spentMark d (x 0%nat) h1 ->
 wideMarker d (x 0%nat) (thirdDate h+q)+2<=(thirdDate h+q)/2 -> fr<>FV -> rOK mg -> rOK (mg+1) ->
 linkAt mg (d,x 0%nat,thirdDate h+q,S h1,lin3i38_kept.cutFields d (x 0%nat) h q) (fr,3) (lin3x12_guard.cutFront q,3).
Proof.
 intros HK0 Hk El Ek Ep R HI Q Ra Lu Co Age Tl H5 Kp Pos Ub Au Sp Ma Nf R0 R1. pose proof (proj1 Kp) as UM. set (u:=thirdDate h+q) in *. set (r:=x 0%nat) in *.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,((dlam d*y+dkap d) mod 4=3)%Z) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (HK:(u/2<=S K0)%nat).
 { unfold u,lin3e565_seed.thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V. assert (Pl:plainRow d r) by exact (conj V (conj P4 Rs)).
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) ltac:(unfold u,lin3e565_seed.thirdDate;clear;lia) HK) as Pf.
 destruct (lin3yb7_ready.date_lean d r k i u Hk HI Ep El Ek Pl Ra Ub) as (Cl & HA & HB & HC).
 assert (P128:128<=dP d) by (rewrite Ep;pose proof (proj1 (lin3e38_lvl.regPL k (S i) ltac:(lia))) as F;lia).
 pose proof (lin3yb7_w_xy1_row.front_cut k i d W x h q K0 Hk El Ek Ep R HK0 h1 (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. fold u r in Fr. replace (h1-u)%nat with (S (h1-u-1)) in Fr by lia. cbn [lin3i42_link.midG] in Fr.
 refine (gone_link d r u h1 _ _ mg fr Pl Cl H5 Kp (conj P128 (conj Lu (conj HA (conj HB HC)))) _ _ Au Sp (lin3yb7_w_xy1_row.slot_any k i d W x h q K0 Hk El Ek Ep R HK0 Q) Fr Nf R0 R1).
 - apply scan_plain;[lia| |exact Ma]. exact (lin3ya8_z_xt0_tall.tall_layers d r i u h1 Pl El Ra Lu Mk Tl Pf ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM Pos).
 - exact (lin3ya8_z_xt0_tall.last_tall d r u h1 Pl ltac:(pose proof (proj1 Ub) as U13;clear - U13;lia) UM).
Qed.
