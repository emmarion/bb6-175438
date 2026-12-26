(* lin3xt0_line (stage lin3xt0): THE TALL ROW ON THE LINE.  A row of a price rectangle (lin3x17_row.rowRect, any row index i, any level k) whose toll is paid at the half marker
   links from any front to cutFront q, with NO test at a lower marker (lin3xe5_guard.cut_guardA1 asks the toll also at some jT with jT+1<=u/2). *)
From L3 Require lin3x12_guard lin3xt0_tall lin3xe5_cut lin3ex6u_c_x12_guard lin3ex6u_c_i37_row lin3i37_row lin3ex6u_c_i43_cut lin3w35_link lin3e20_zone lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e714_train lin3e735_plain lin3e9_unit lin3ex6u_c_i41_prices lin3ex6u_c_i43_cut lin3ex6u_c_i43_slots lin3ex6u_c_w08_guard lin3f10_guard lin3f27_link lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i27_rect lin3i38_kept lin3i40_toll lin3i41_prices lin3i42_link lin3i43_cut lin3i43_rows lin3i43_slots lin3w03_size lin3w08_guard lin3w10_size lin3x12_guard lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e302_pure lin3e27_geo lin3h17_e546_gate lin3h22_values lin3e227_upper.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_rect lin3i40_toll.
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
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
From L3 Require Import lin3x12_guard.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require lin3xe5_cut.
From L3 Require Import lin3ex6u_c_x12_guard.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Theorem cut_guardA1 (m jT:nat) (V mg:Z) fr lo hi :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+1<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=20 ->
 (Pnx (dP d)+39<=lo)%nat -> (hi+rowGrow d r u m+3<=limit (dP d))%nat ->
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
 destruct (lin3i43_rows.rOKn mg Mg) as (R0 & R1).
 assert (HK:(u/2<=S (5+2*h))%nat).
 { unfold thirdDate. apply (Nat.le_trans _ ((0+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia. }
 exact (proj1 (lin3xe5_cut.rect_guard1 d W x (8+4*h+q) (5+2*h) i u m jT k mg _ fr lo hi R Ra El Lu Co Age
   P4 Rs Tl ltac:(clear - Ub;lia) ltac:(unfold thirdDate;clear;lia) HK UM Pos (conj J2 Tw) Hk HI Ep Ek Ub R0 R1 (slot_any k i d W x h q Hk El Ek Ep R Q) Lo Hi)).
Qed.
Theorem cut_free1 (m jT:nat) (V mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (jT+1<=u/2)%nat -> vL (lamT i) (kapT k i) r=V ->
 16*(lamT i*4^Z.of_nat (PL k (S i)))<=gainAt (lamT i) u jT*V -> (2*(8*k+64+8*i)<=u)%nat -> 1<=mg<=1073000000 ->
 freeG mg d r u m (cutFields d r h q) (fr,3%nat) (cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub Mg lo hi Lo Hi.
 assert (A:lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1)) by (unfold lin3f10_guard.rOK;clear - Mg;lia).
 split;[|exact (front_cut k i d W x h q Hk El Ek Ep R m _ Q UM)].
 apply (lin3w10_size.mg_free 1 mg);[exact (proj1 A)|exact (proj2 A)|].
 exact (cut_guardA1 m jT V 1 fr lo hi HI Q Ra Lu Co Age Tl UM Pos J2 EV G Ub ltac:(lia) Lo ltac:(clear - Hi;lia)).
Qed.
End Coord.
Section Line.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Theorem line_tall (m:nat) (mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> (2*(8*k+64+8*i)<=u)%nat -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 lin3xt0_tall.linkAt mg (d,r,u,m,cutFields d r h q) (fr,3%nat) (lin3x12_guard.cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos Ub R0 R1.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (HK:(u/2<=S (5+2*h))%nat).
 { unfold thirdDate. apply (Nat.le_trans _ ((0+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia. }
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(clear - Ub;lia) ltac:(unfold thirdDate;clear;lia) HK) as Pf.
 pose proof (lin3ex6u_c_x12_guard.front_cut k i d W x h q Hk El Ek Ep R m (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. replace (m-u)%nat with (S (m-u-1)) in Fr by lia. cbn [lin3i42_link.midG] in Fr.
 apply lin3xt0_tall.guard_link;[exact UM|exact Fr|]. intros lo hi Lo Hi.
 exact (lin3xt0_tall.tall_guard d r i u m (conj V (conj P4 Rs)) El Ra Lu Mk Tl Pf ltac:(clear - Ub;lia) UM Pos k mg _ fr lo hi Hk HI Ep Ek Ub R0 R1
   (lin3ex6u_c_x12_guard.slot_any k i d W x h q Hk El Ek Ep R Q) Lo ltac:(clear - Hi;lia)).
Qed.
End Line.
