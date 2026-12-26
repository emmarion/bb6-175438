(* lin3xs6_z_ex6_tie: lin3ex6_tie WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6_tie. *)
From L3 Require lin3e227_upper lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i27_rect lin3i38_kept lin3i42_link lin3xs6_z_i42_link lin3i43_slots lin3v11_tierows lin3xs6_z_v11_tierows lin3w03_size lin3xs6_z_w03_size lin3x14_guard lin3xs6_z_x14_guard lin3x17_c_i41_prices lin3x17_c_w08_guard lin3x17_row lin3x20_guard.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
From L3 Require Import lin3h36_four.
From L3 Require Import lin3i27_rect.
From L3 Require Import lin3x14_guard lin3xs6_z_x14_guard lin3x20_guard.
From L3 Require Import lin3ex6_tie.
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
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation cutFields := lin3i38_kept.cutFields.
Unset Lia Cache.
Unset Nia Cache.
Section Coord.
Variables (k i:nat) (d:ldat) (W:Z) (x:nat->Z) (h q:nat).
Hypothesis Hk : (7<=k)%nat.
Hypothesis El : dlam d=lamT i.
Hypothesis Ek : dkap d=kapT k i.
Hypothesis Ep : dP d=PL k (S i).
Hypothesis R : rowRect d W x (8+4*h+q) (5+2*h).
Hypothesis Q3 : (q<=3)%nat.
Local Notation r := (x 0%nat).
Local Notation u := (thirdDate h+q)%nat.
Theorem tie_free3 mg fr : 1<=mg<=mg -> free2G mg d r u u (cutFields d r h q) (fr,3%nat) (tieFront3 q fr,3%nat).
Proof.
 intro Mg. destruct (gaps_mid h q fr) as (Eg & Og). destruct (slot_mid k i d W x h q Hk El Ek Ep R Q3 fr) as (Bg & Fb).
 assert (R0:lin3xs6_z_f10_guard.rOK mg) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia). assert (R1:lin3xs6_z_f10_guard.rOK (mg+1)) by (unfold lin3xs6_z_f10_guard.rOK;clear - Mg;lia).
 assert (Pf:lin3e725_tag.pricesFit d r u (u/2)).
 { apply (lin3x17_c_i41_prices.rect_fit d W x _ _ R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) u);[unfold thirdDate;clear;lia|].
   unfold thirdDate. apply (Nat.le_trans _ ((1+(6+2*h)*2)/2));[apply Nat.Div0.div_le_mono;clear - Q3;lia|]. rewrite Nat.div_add by discriminate. change (1/2)%nat with 0%nat. clear. lia. }
 split.
 - intros lo hi Lo Hi. pose proof (lin3w03_size.tie_grow d r u) as G.
   apply lin3xs6_z_v11_tierows.guard_tie2;[exact R0|exact R1|exact (lin3x17_c_w08_guard.p128 d W x _ _ R)|exact Pf|exact Og|rewrite Eg;exact Bg|exact Lo|].
   revert Hi G. generalize (rowGrow d r u u) (limit (dP d)). clear. intros. lia.
 - unfold lin3v11_tierows.rowFrontG2. rewrite Nat.sub_diag.
   change (lin3e716_iter.savedCount d r u (u/2) 0) with (u/2)%nat. cbn [lin3i42_link.midG]. rewrite Eg. exact Fb.
Qed.
End Coord.
