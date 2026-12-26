(* lin3xs6_z_x12_guard: lin3x12_guard WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x12_guard. *)
From L3 Require lin3e20_zone lin3e227_upper lin3e27_geo lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e41_tow lin3e555_order lin3e565_seed lin3e570_row lin3e573_order lin3e579_class lin3e579_speed lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e735_plain lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3h42_rect lin3i38_kept lin3i40_toll lin3i41_prices lin3i42_link lin3xs6_z_i42_link lin3i43_cut lin3xs6_z_i43_cut lin3i43_rows lin3xs6_z_i43_rows lin3i43_slots lin3w03_size lin3xs6_z_w03_size lin3w08_guard lin3w10_size lin3xs6_z_w10_size.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3xs6_z_f10_guard lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e39_inst lin3e20_zone lin3e27_geo lin3e227_upper lin3e38_lvl.
From L3 Require Import lin3h42_rect lin3i40_toll.
From L3 Require Import lin3x12_guard.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation PL := lin3e38_lvl.PL.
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
Definition freeG mg d r u m v f f' : Prop := forall lo hi,(Z.to_nat (mg-536870912)+(Pnx (dP d)+39)<=lo)%nat -> (hi+rowGrow d r u m+4<=limit (dP d))%nat ->
 rowGuardG mg d r u m v f lo hi /\ rowFrontG d r u m v f=f'.
