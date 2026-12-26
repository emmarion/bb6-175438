(* lin3xs6_z_i43_rows: lin3i43_rows WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i43_rows. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e257_budget lin3e27_geo lin3e304_many lin3e305_room lin3e305_transfer lin3e309_factors lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_l3 lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e549_curve lin3e549_gate lin3e555_order lin3e570_row lin3e573_order lin3e579_class lin3e598_upper lin3e695_drop lin3e698_rate lin3e698_scale lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e735_plain lin3e83_law lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h36_four lin3h42_rect lin3h68_price lin3h68_root lin3h70_third lin3h75_stop lin3h87_two lin3i27_rect lin3i31_slack lin3i31_tower lin3i37_inst lin3i40_rows lin3i40_toll lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3z07_third.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e549_gate lin3e40_l3 lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e41_fin lin3e38_lvl.
From L3 Require Import lin3h36_four lin3h42_rect lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
From L3 Require Import lin3i43_rows.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation rowGuardG := lin3xs6_z_i42_link.rowGuardG.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Opaque lin3h22_values.amountAt lin3e573_order.valueAt.
Lemma rOKn (mg:Z) : 1<=mg<=20 -> lin3xs6_z_f10_guard.rOK mg /\ lin3xs6_z_f10_guard.rOK (mg+1).
Proof. unfold lin3xs6_z_f10_guard.rOK. lia. Qed.
