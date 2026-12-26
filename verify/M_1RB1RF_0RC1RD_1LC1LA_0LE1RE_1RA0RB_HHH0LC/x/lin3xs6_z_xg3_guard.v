(* lin3xs6_z_xg3_guard: lin3xg3_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg3_guard. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e735_plain lin3e9_unit lin3ex6u_c_i41_prices lin3ex6u_c_i43_cut lin3xs6_z_ex6u_c_i43_cut lin3ex6u_c_i43_slots lin3ex6u_c_w08_guard lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i27_rect lin3i38_kept lin3i40_toll lin3i41_prices lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3i43_rows lin3xs6_z_i43_rows lin3i43_slots lin3w03_size lin3xs6_z_w03_size lin3w08_guard lin3w10_size lin3xs6_z_w10_size lin3x12_guard lin3xs6_z_x12_guard lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
From L3 Require Import lin3h36_four.
From L3 Require Import lin3i27_rect lin3i40_toll.
From L3 Require Import lin3x12_guard lin3xs6_z_x12_guard.
From L3 Require lin3xe5_cut lin3xs6_z_xe5_cut.
From L3 Require Import lin3ex6u_c_x12_guard lin3xs6_z_ex6u_c_x12_guard.
From L3 Require Import lin3xg3_guard.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3xs6_z_i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Unset Lia Cache.
Unset Nia Cache.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q Kx:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) Kx.
Hypothesis Hx : (8+4*h+q<=2*Kx+1)%nat.
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Lemma slot_any : (q<=3)%nat -> botOKG (dP d) (FE,3%nat) (cutFields d r h q).
Proof.
 intro Q. destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in R,Hx |- *. rewrite lin3i41_prices.fields_none. split;[|exact I].
   exact (lin3ex6u_c_i41_prices.guard_none d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(clear - Hx;lia) ltac:(clear - Hx;lia)). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R,Hx |- *. exact (proj1 (lin3ex6u_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(clear - Hx;lia) ltac:(clear - Hx;lia))). }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E in R,Hx |- *. exact (lin3ex6u_c_i43_slots.slot_word k d W x _ _ i h Hk El Ek Ep R ltac:(clear - Hx;lia) ltac:(clear - Hx;lia)). }
 assert (E:q=3%nat) by lia. rewrite E in R,Hx |- *. exact (lin3ex6u_c_i43_slots.slot_pair k d W x _ _ i h Hk El Ek Ep R ltac:(clear - Hx;lia) ltac:(clear - Hx;lia)).
Qed.
Lemma front_cut m f : (q<=3)%nat -> (u<m)%nat -> rowFrontG d r u m (cutFields d r h q) f=(cutFront q,3%nat).
Proof.
 intros Q H. pose proof (lin3i43_slots.coord_lam d i El) as L.
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in H |- *. exact (lin3w08_guard.front_none _ _ _ _ _ _ H). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R,Hx,H |- *. pose proof (proj2 (lin3ex6u_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(clear - Hx;lia) ltac:(clear - Hx;lia))) as Rn.
   unfold lin3i42_link.rowFrontG. destruct (m-(thirdDate h+1))%nat eqn:M;[exfalso;lia|]. rewrite (lin3i41_prices.fields_fee d r h L).
   unfold lin3i42_link.botG. rewrite Rn. reflexivity. }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E. unfold lin3i42_link.rowFrontG. rewrite (lin3i41_prices.fields_word d r h L). reflexivity. }
 assert (E:q=3%nat) by lia. rewrite E in H |- *. exact (lin3w08_guard.front_pair _ _ _ _ _ _ H L).
Qed.
Theorem cut_guard3 (m jT:nat) (V mg:Z) fr lo hi :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+1<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=20 ->
 (Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo)%nat -> (hi+rowGrow d r u m+3<=limit (dP d))%nat ->
 rowGuardG mg d r u m (cutFields d r h q) (fr,3%nat) lo hi.
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub Mg Lo Hi.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (Tw:tollL (dP d)<=valueAt d r u jT).
 { destruct R as (D & _). apply (lin3i43_cut.toll_at d r u jT V D).
   - rewrite Ep. exact (lin3e38_lvl.regPL k (S i) ltac:(lia)).
   - rewrite El. exact (lin3e40_w4.lamT_ge i).
   - rewrite El,Ek,Ep. exact (lin3i40_toll.kap_const k i ltac:(lia)).
   - clear - J2. pose proof (Nat.Div0.div_le_upper_bound u 2 u ltac:(lia)). lia.
   - rewrite El,Ek. exact EV.
   - rewrite El,Ep. exact G. }
 destruct (lin3xs6_z_i43_rows.rOKn mg Mg) as (R0 & R1).
 assert (HK:(u/2<=S Kx)%nat).
 { unfold thirdDate. apply Nat.lt_succ_r. apply Nat.Div0.div_lt_upper_bound. clear - Hx. lia. }
 exact (proj1 (lin3xs6_z_xe5_cut.rect_guard1 d W x (8+4*h+q) Kx i u m jT k mg _ fr lo hi R Ra El Lu Co Age
   P4 Rs Tl ltac:(clear - Ub;lia) ltac:(unfold thirdDate;clear;lia) HK UM Pos (conj J2 Tw) Hk HI Ep Ek Ub R0 R1 (slot_any Q) Lo Hi)).
Qed.
Theorem cut_free3 (m jT:nat) (V mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+1<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=mg ->
 freeG mg d r u m (cutFields d r h q) (fr,3%nat) (cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub Mg lo hi Lo Hi.
 assert (A:lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 split;[|exact (front_cut m _ Q UM)].
 apply (lin3xs6_z_w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|first [assumption|lia]|].
 exact (cut_guard3 m jT V 1 fr lo hi HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub ltac:(lia) ltac:(clear -Lo;lia) ltac:(clear - Hi;lia)).
Qed.
End Coord.
