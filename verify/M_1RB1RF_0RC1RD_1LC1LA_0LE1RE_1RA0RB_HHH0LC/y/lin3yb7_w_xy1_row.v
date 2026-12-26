(* lin3yb7_w_xy1_row (stage lin3xy1), written by work/lin3xy1/gen.py: slots, front, paid row (line_tall), tied row (tie_free3). The marker bound of the row's rectangle is K0 with 7+4h+q <= 2 K0 (before: 5+2h, one marker more than a row at slot 0 or 1 ever has). Proofs of the source otherwise unchanged. *)
From L3 Require lin3yb7_ready.
From L3 Require lin3e38_k2.
From L3 Require lin3x12_guard lin3ya8_z_xt0_tall lin3ex6u_c_x12_guard lin3ex6u_c_i37_row lin3i37_row lin3ex6u_c_i43_cut lin3e227_upper lin3e304_many lin3e305_room lin3e318_three lin3e38_lvl lin3e40_x lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e714_train lin3e735_plain lin3e9_unit lin3ex6u_c_i43_cut lin3xs6_z_f10_guard lin3f27_link lin3h17_e546_gate lin3h30_ladder lin3h32_line lin3h68_price lin3h70_third lin3i38_kept lin3i42_link lin3xs6_z_i42_link lin3i43_rows lin3x12_guard lin3x17_row.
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
From L3 Require Import lin3ex6u_c_x12_guard lin3xs6_z_ex6u_c_x12_guard.
From L3 Require Import lin3xt0_line.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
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
From L3 Require lin3x17_c_i41_prices lin3x17_c_i43_slots lin3x17_c_w08_guard lin3xs6_z_v11_tierows lin3v11_tierows lin3v11_tie lin3xs6_z_x14_guard lin3ex6u_c_i43_slots lin3ex6u_c_i41_prices lin3x20_guard lin3w08_guard lin3i43_slots lin3i41_prices lin3w03_size lin3e716_iter lin3e725_tag.
Local Notation midF := lin3x20_guard.midF.
Local Notation tieFront3 := lin3x20_guard.tieFront3.
Local Notation gaps_mid := lin3x20_guard.gaps_mid.
Local Notation free2G := lin3xs6_z_x14_guard.free2G.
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
   exact (lin3ex6u_c_i41_prices.guard_none d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R |- *. exact (proj1 (lin3ex6u_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))). }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E in R |- *. exact (lin3ex6u_c_i43_slots.slot_word k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)). }
 assert (E:q=3%nat) by lia. rewrite E in R |- *. exact (lin3ex6u_c_i43_slots.slot_pair k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia)).
Qed.
Lemma front_cut m f : (q<=3)%nat -> (u<m)%nat -> rowFrontG d r u m (cutFields d r h q) f=(cutFront q,3%nat).
Proof.
 intros Q H. pose proof (lin3i43_slots.coord_lam d i El) as L.
 destruct (Nat.eq_dec q 0) as [E|N0].
 { rewrite E in H |- *. exact (lin3w08_guard.front_none _ _ _ _ _ _ H). }
 destruct (Nat.eq_dec q 1) as [E|N1].
 { rewrite E in R,H |- *. pose proof (proj2 (lin3ex6u_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(lia) ltac:(lia))) as Rn.
   unfold lin3i42_link.rowFrontG. destruct (m-(thirdDate h+1))%nat eqn:M;[exfalso;lia|]. rewrite (lin3i41_prices.fields_fee d r h L).
   unfold lin3i42_link.botG. rewrite Rn. reflexivity. }
 destruct (Nat.eq_dec q 2) as [E|N2].
 { rewrite E. unfold lin3i42_link.rowFrontG. rewrite (lin3i41_prices.fields_word d r h L). reflexivity. }
 assert (E:q=3%nat) by lia. rewrite E in H |- *. exact (lin3w08_guard.front_pair _ _ _ _ _ _ H L).
Qed.
Theorem line_tall (m:nat) (mg:Z) fr :
 (i<=k)%nat -> (q<=3)%nat -> lin3e318_three.rapid d -> lin3e695_drop.linedUp d -> lin3e579_class.compatible d ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat ->
 tollL (dP d)<=rowPrice d r u -> (u<m)%nat -> valueAt d r (m-1) 0<=APz (dP d) -> lin3yb7_ready.dateOK k i u -> lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) ->
 lin3ya8_z_xt0_tall.linkAt mg (d,r,u,m,cutFields d r h q) (fr,3%nat) (lin3x12_guard.cutFront q,3%nat).
Proof.
 intros HI Q Ra Lu Co Age Tl UM Pos Ub R0 R1.
 assert (P4:(dP d mod 4=0)%nat) by (rewrite Ep;apply lin3i43_rows.pl_mod).
 assert (Rs:forall y,(dlam d*y+dkap d) mod 4=3) by (intro y;rewrite El,Ek;exact (lin3e735_plain.tier_residue k i Hk y)).
 assert (HK:(u/2<=S K0)%nat).
 { unfold thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 pose proof (lin3ex6u_c_i37_row.rect_viable d W x _ _ R) as V.
 pose proof (lin3i37_row.marked_age d r u i (proj1 V) Co El Age) as Mk.
 pose proof (lin3ex6u_c_i43_cut.rect_prices d W x _ _ R Ra u P4 Rs ltac:(pose proof (proj1 Ub);lia) ltac:(unfold thirdDate;clear;lia) HK) as Pf.
 pose proof (front_cut m (fr,3%nat) Q UM) as Fr.
 unfold lin3i42_link.rowFrontG in Fr. replace (m-u)%nat with (S (m-u-1)) in Fr by lia. cbn [lin3i42_link.midG] in Fr.
 apply lin3ya8_z_xt0_tall.guard_link;[exact UM|exact Fr|]. intros lo hi Lo Hi.
 exact (lin3ya8_z_xt0_tall.tall_guard_lean d r i u m (conj V (conj P4 Rs)) El Ra Lu Mk Tl Pf ltac:(pose proof (proj1 Ub);lia) UM Pos k mg _ fr lo hi Hk HI Ep (lin3yb7_ready.date_lean d r k i u Hk HI Ep El Ek (conj V (conj P4 Rs)) Ra Ub) R0 R1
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
 { rewrite E in B,R |- *. pose proof (proj2 (lin3x17_c_i43_slots.slot_fee k d W x _ _ i h Hk El Ek Ep R ltac:(clear;lia) ltac:(clear - HK0;lia))) as Rn.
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
 assert (R0:lin3xs6_z_f10_guard.rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia). assert (R1:lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 assert (Pf:lin3e725_tag.pricesFit d r u (u/2)).
 { apply (lin3x17_c_i41_prices.rect_fit d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u);[unfold thirdDate;clear;lia|].
   unfold thirdDate. pose proof (Nat.Div0.mul_div_le (9+4*h+q) 2) as Hd. revert HK0 Hd. generalize ((9+4*h+q)/2)%nat. clear. intros. lia. }
 split.
 - intros lo hi Lo Hi. pose proof (lin3w03_size.tie_grow d r u) as G.
   apply lin3xs6_z_v11_tierows.guard_tie2;[exact R0|exact R1|exact (lin3x17_c_w08_guard.p128 d W x _ _ R)|exact Pf|exact Og|rewrite Eg;exact Bg|exact Lo|].
   revert Hi G. generalize (rowGrow d r u u) (limit (dP d)). clear. intros. lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2)%nat. cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
End Coord.
