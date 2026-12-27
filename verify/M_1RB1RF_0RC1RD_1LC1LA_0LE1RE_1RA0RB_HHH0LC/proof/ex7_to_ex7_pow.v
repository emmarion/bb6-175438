(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 e105_to_e707_train e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e289_to_f80_f31_ten e30_to_e40_chk e343_to_e695_law e39_to_e365_tight e39_to_w08_pow
 e445_to_i49_final e477_to_f03_head e491_to_e706_join e499_to_e512_hit e650_to_xv4_visit e674_to_i47_put e708_to_x04_series e713_to_e722_cap
 e714_to_x04_gap e734_to_x03_tape e735_band_to_full e735_to_xv5_poly e736_to_x05_slot e74_to_e196_spill e84_to_e714_step f02_to_zq_fold
 f17_to_h93_rows i24_to_x05_three v06_to_v06_dates w22_to_xh1_guard.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3x05_word.
Import lin3e38_sz lin3e669_origin lin3e259_index lin3e716_fields lin3e39_sz lin3e722_cap lin3e723_word lin3e723_intro lin3e42_fast lin3b2_rle
 lin3e671_law lin3e223_place lin3f10_guard lin3e714_reserve lin3e707_cost lin3e714_train lin3e38_lvl lin3e93_sweep lin3e20_zone lin3e786_switch
 lin3f40_pay lin3f27_link lin3e131_tgw lin3e735_fee.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter lin3e93_sweep.p4 lin3e111_marg.BQ lin3e653_start.horizonX
 lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker
 lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg
 lin3e653_find.limitAt lin3e653_site.fourthAge.
Lemma word_ok P (g:N) : 128<=P -> P mod 4=0 -> priceB P g -> ChSz P -> residueB P g=3 -> lin3f27_link.wordOK P g.
Proof.
 intros L D4 Pb Ch Rb. set (p:=2*P+3).
 destruct (lin3e735_band.full_cost P g L D4 Pb Rb) as (J & W & Z0). fold p in J,W,Z0.
 split;[exact (bchk_fz _ _ (child_length _ Ch) ltac:(unfold p;lia) J)|]. fold p. split;[|split;[exact (proj2 W)|exact Z0]].
 intros q Q. pose proof (lin3e707_cost.small_cost (2*P+1) q ltac:(lia) Q) as S0.
 assert (p4 (2*P+1)<=p4 p)%Z by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold p;lia). lia.
Qed.
End lin3x05_word.

Module lin3ex7_pow.
Import lin3e27_geo lin3e39_inst.
Local Open Scope Z_scope.
Class Width := mkW { wB : option Z; wS : Z; wS_ok : (wS<=?1073741808)=true }.
End lin3ex7_pow.
