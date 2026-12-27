From L3 Require Import b2_to_e25_far2 e110_to_h08_path e111_to_e612_bound e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie
 e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e27_to_xv8_fall e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core
 e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e678_to_e716_rear e697_to_h22_four e714_to_x04_gap e725_space_to_space e734_to_x03_tape e735_to_xv5_poly e741_to_v11_wordall
 e774_to_xf2_cut e775_to_xu2_fall ex7_to_xu3_back exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read f17_to_h93_rows f56_to_xe5_cut
 h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards x11_to_xv9_layers x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep
 xs7_to_xw4_visit xv4_to_ya4_high0.
From BusyCoq Require BB62 TM.
From L3 Require lin3e9_unit lin3e724_tok.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e41_tow lin3e93_sweep.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
(* The guards of an unpaid row, whatever its slot holds.
   layers : lin3v13_scan.guardsV at every visit up to the deadline;  old_intact : the ledger below the row's own marker. *)
Definition layerDate d r (x m i:nat) : Prop := let P:=dP d in let y:=lin3e570_row.rowPrice d r x in let X:=(4^Z.of_nat P)%Z in
 lin3e42_fast.RegA P /\ lin3e725_tag.plainRow d r /\ (0<=dkap d)%Z /\ lin3e729_row.readyRow d r i x m /\ S x<m /\ 12<=x /\
 (dM d<y)%Z /\ (0<y)%Z /\ (100*y<=1066*X)%Z /\ 0<wideMarker d r (m-1).
Section Low.
Variables (d:ldat) (r:Z) (x m i:nat).
Hypothesis H : layerDate d r x m i.
Lemma row : lin3xw4_even.rowAt True d r x i.
Proof. pose proof H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _). do 3 (split;[assumption|]). split;[intros _;exact (A4 ltac:(lia))|]. split;[exact A6|]. split;[exact A7|]. split;[lia|exact (conj A9 I)]. Qed.
Theorem layers : lin3v13_scan.guardsV d r (S x) (x/2) (m-S x).
Proof. pose proof H as (_ & _ & _ & _ & Jm & _ & _ & _ & _ & Last). exact (lin3xw4_even.layers d r x i row m Jm Last). Qed.
Lemma old_intact : lin3e664_solid.intact d r x (x/2).
Proof. exact (lin3xw4_even.old_intact d r x i row). Qed.
End Low.
