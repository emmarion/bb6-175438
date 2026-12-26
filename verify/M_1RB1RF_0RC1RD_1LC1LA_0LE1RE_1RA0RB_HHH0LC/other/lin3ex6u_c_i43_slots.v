From L3 Require lin3e105_skel lin3e221_loop lin3e227_upper lin3e271_full lin3e288_reserve lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e525_tick lin3e555_order lin3e565_seed lin3e566_stream lin3e570_ready lin3e570_row lin3ex6u_c_i41_prices lin3f27_link lin3h101_row lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h68_price lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i38_kept lin3i41_prices lin3i42_link lin3i43_slots lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e271_full lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
From L3 Require Import lin3i27_grow lin3i27_rect lin3i31_tower.
Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation row_scale := lin3e305_room.row_scale.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Notation ka := (level 9).
Local Notation d2 := (d3K (level 9) 21 21 0).
Local Notation ds := (dscG (level 9)).
Local Notation bT := (lin3i27_grow.baseT 9 d2 ds).
Local Notation h5 := (3*4486)%nat.
Local Notation m5 := (4*h5+17)%nat.
Local Notation m4 := (4*m5+102)%nat.
Local Notation m3 := (4*m4+1458)%nat.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 9 d2 ds j)).
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i43_slots.
Theorem slot_fee k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (9+4*h<=U)%nat -> (4+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 1) /\
 lin3e105_skel.rN (hold (dP d) (rowGap d (x 0%nat) h) (rowPrice d (x 0%nat) (thirdDate h)))=3%nat.
Proof.
 intros Hk El Ek Ep R HU HK.
 destruct (lin3ex6u_c_i41_prices.guard_fee d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as (Fr & Rn).
 split;[|exact Rn].
 rewrite (lin3i41_prices.fields_fee d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact Fr].
Qed.
Theorem slot_word k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (10+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 2).
Proof.
 intros Hk El Ek Ep R HU HK.
 pose proof (lin3ex6u_c_i41_prices.guard_word d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as G.
 rewrite (lin3i41_prices.fields_word d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|exact G].
Qed.
Theorem slot_pair k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (11+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 3).
Proof.
 intros Hk El Ek Ep R HU HK.
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d (x 0%nat) h)).
 { exact (lin3ex6u_c_i41_prices.gap_token d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 assert (Hh:(S (S (thirdDate h))/2<=K)%nat).
 { unfold thirdDate. replace (S (S (9+4*h))) with (1+(5+2*h)*2)%nat by lia. rewrite Nat.div_add by lia.
   change (1/2)%nat with 0%nat. lia. }
 destruct (lin3ex6u_c_i41_prices.guard_pair d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) _ (thirdDate h) Tk
   ltac:(unfold thirdDate;lia) ltac:(unfold thirdDate;lia) Hh) as (_ & G).
 rewrite (fields_pair d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[reflexivity|exact G].
Qed.
