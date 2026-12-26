(* lin3xs6_z_ex6u_c_x14_guard: lin3ex6u_c_x14_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3ex6u_c_x14_guard. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_tow lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3ex6u_c_i41_prices lin3ex6u_c_i43_slots lin3ex6u_c_w08_guard lin3ex6u_c_x12_guard lin3xs6_z_ex6u_c_x12_guard lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h36_four lin3h68_price lin3h70_third lin3i27_rect lin3i38_kept lin3i41_prices lin3i42_link lin3xs6_z_i42_link lin3i43_rows lin3xs6_z_i43_rows lin3i43_slots lin3v11_tierows lin3xs6_z_v11_tierows lin3w01_ties lin3w03_size lin3xs6_z_w03_size lin3x12_guard lin3xs6_z_x12_guard lin3x14_guard lin3xs6_z_x14_guard lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone lin3e302_pure lin3h17_e546_gate lin3h22_values lin3e227_upper.
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
From L3 Require Import lin3h36_four.
From L3 Require Import lin3i27_rect.
From L3 Require Import lin3x14_guard lin3xs6_z_x14_guard.
From L3 Require Import lin3ex6u_c_x14_guard.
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
Lemma all_cons mg P f f' d r u m v ws fs : dP d=P -> free2G mg d r u m v f f' -> lin3xs6_z_w03_size.rowsAll2 (mg+1) (Pnx P) f' ws fs ->
 lin3xs6_z_w03_size.rowsAll2 mg P f ((d,r,u,m,v)::ws) (f'::fs).
Proof. intros <- (A & B) R. cbn [lin3xs6_z_w03_size.rowsAll2]. exact (conj eq_refl (conj A (conj B R))). Qed.
