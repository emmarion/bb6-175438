(* lin3xz4_law (stage lin3xz4): THE INSTANCE OF lin3xz4_row FOR THE ROWS rD k j (pinch, fold, child), j + 5 <= k.
     law_high : 867 X <= 100 price, price < toll, date + 1 < deadline  ->  a lin3xx7_law.LawF with the lean slot and lin3xv4_link.leanFront, both parities.  The distance to the toll is lin3xz4_num.row_under.
   The line's rows are another family: they need their own instance of lin3xz4_row.high_row.  Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xz4_num lin3xz4_row lin3xy4_law lin3xx7_law lin3xw3_low lin3xw7_ready lin3xx7_strip lin3xx7_link lin3xw4_visit lin3xw4_link lin3xw4_read lin3xw4_row lin3xw4b_link lin3xw4b_read lin3xw4b_row lin3xv9_deep lin3xu9_cast lin3xy0_read lin3xy0_link lin3xy0_row lin3xv4_link lin3e594_prefix lin3e725_tag lin3v13_scan lin3e716_iter lin3e716_turn lin3x92_cap lin3f56_lean lin3h97_row lin3exv_edge lin3e663_drift lin3e766_roll lin3xs6_z_f10_guard lin3xs6_z_i42_link lin3i03_meter lin3ya8_z_xu3_core lin3ya8_z_xv4_link lin3e666_tail lin3e674_clock lin3e729_caller lin3w11_rows lin3h78_wide lin3e305_room lin3i12_fee lin3e714_train lin3xu2_row lin3xu2_core lin3xu2_seed lin3e772_index lin3e774_residue lin3xw4_res lin3f27_link lin3e20_zone.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e41_tow lin3e20_zone lin3e570_row lin3e227_upper lin3e573_order lin3e659_bound lin3xu0_state lin3xv6_kind lin3xv6_link.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation AP := lin3e9_unit.AP.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Local Notation StepM := lin3i03_meter.StepM.
Local Notation stateG := lin3xs6_z_i42_link.stateG.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation frontX := lin3ya8_z_xu3_core.frontX.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Local Opaque tollL AP valueAt wideMarker rowPrice lin3e671_law.rootDate lin3e729_caller.returnFields.
From L3 Require Import lin3e774_residue lin3xu2_core lin3xu2_seed.
Local Notation slotRead := lin3xx7_law.slotRead.
Local Notation LawF := lin3xx7_law.LawF.
Local Notation lawRow := lin3xx7_law.lawRow.
Local Notation gone_gen := lin3xx7_law.gone_gen.
(* what every date of the row needs; no bound on the date *)
Local Notation rowDate := lin3xy4_law.rowDate.
(* THE INSTANCE: row j of level k (pinch, fold, child: decks rD k j), j + 5 <= k, any parity of the date *)
Theorem high_date k j m' : 7<=k -> j+5<=k -> S (rU k j)<rM k j -> rM k j<=m' -> 0<wideMarker (rD k j) (rR k j) (m'-1) ->
 (867*4^Z.of_nat (dP (rD k j))<=100*price k j)%Z -> (price k j<tollL (dP (rD k j)))%Z -> lin3xz4_row.highDate (rD k j) (rR k j) (rU k j) m' (S j) (lin3xz4_num.fr k j).
Proof.
 intros K J5 Jm Lm L1 Lo Hi. assert (J:j+4<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J5) as Bg.
 pose proof (lin3xu0_row.row_reg k j K J) as RA. pose proof (proj1 RA) as Rs0. pose proof (lin3h78_wide.ap_form _ Rs0) as Ap. pose proof (lin3w11_rows.size_pow _ (proj1 Rs0)) as Sp.
 unfold lin3xz4_row.highDate. cbv zeta. change (rowPrice (rD k j) (rR k j) (rU k j)) with (price k j).
 split;[exact RA|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[rewrite (lin3xu0_row.row_kap k j K J);exact (lin3e305_room.kap_all k (S j) ltac:(lia))|].
 split;[intros _;exact (lin3xu0_row.row_ready k j K J ltac:(lia))|]. split;[lia|]. split;[lia|].
 split;[refine (lin3xu0_row.over_quarter k j _ K J _);lia|]. split;[exact Lo|]. split;[exact (lin3xz4_num.row_under k j K J5 Hi)|]. split;[exact (lin3xz4_num.row_floor k j K J5)|].
 split;[exact L1|]. split;[intros a A;exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A)|exact (lin3xy4_law.clear_of k j K J5 (S (rU k j)) ltac:(lia))].
Qed.
Theorem law_high k j : 7<=k -> j+5<=k -> rowDate k j (rM k j) -> (867*4^Z.of_nat (dP (rD k j))<=100*price k j)%Z -> (price k j<tollL (dP (rD k j)))%Z ->
 LawF k j (lin3xv4_visit.leanSlot (rD k j) (price k j) (lin3e729_caller.returnFields (rD k j) (rR k j) (rU k j))) (lin3xv4_link.leanFront (rU k j)).
Proof.
 intros K J5 (Jm & _ & Last) Lo Hi. assert (J:j+4<=k) by lia. pose proof (lin3xy4_law.floor_of k j K J5) as Bg. destruct (rok j) as (R0 & R1).
 pose proof (high_date k j (rM k j) K J5 Jm (le_n _) Last Lo Hi) as H. pose proof (lin3xz4_row.band _ _ _ _ _ _ H) as Bd. destruct (lin3xz4_row.high_row _ _ _ _ _ _ H) as (Vs & _ & Wk & Gn).
 split;[exact Jm|]. split;[lia|]. split;[exact Hi|]. split;[exact Vs|]. intros b fr lo hi Rs Q1 Q2.
 destruct b;[|exact (Wk _ fr lo hi R0 R1 Q1 Q2)]. destruct (Rs eq_refl) as ([Zr|Sp] & Nf).
 - assert (L1:0<wideMarker (rD k j) (rR k j) (S (rM k j)-1)) by (replace (S (rM k j)-1) with (rM k j) by lia;exact (saved_pos k j (rM k j) K J ltac:(lia) Zr)).
   destruct (lin3xz4_row.high_row _ _ _ _ _ _ (high_date k j (S (rM k j)) K J5 Jm ltac:(lia) L1 Lo Hi)) as (_ & _ & Wk1 & _). exact (Wk1 _ fr lo hi R0 R1 Q1 Q2).
 - exact (Gn Sp (lin3xy0_row.two_before k j K J ltac:(lia) Sp) (lin3xy0_row.digits_at k j K J ltac:(lia) (proj1 Bd)) _ fr lo hi R0 R1 Nf Q1 Q2).
Qed.
