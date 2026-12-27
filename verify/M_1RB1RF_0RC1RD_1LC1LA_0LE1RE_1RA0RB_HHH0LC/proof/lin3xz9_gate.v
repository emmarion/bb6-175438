From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e38_to_e772_index
 e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e491_to_e706_join e522_to_e566_weight e549_to_i12_two
 e565_to_exv_law e570_to_e617_path e601_to_zh2_arm e645_to_x17_dig e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row
 e674_to_i47_put e697_to_h22_four e714_to_x04_gap e725_space_to_space e732_to_v12_mid e734_to_x03_tape e736_to_x05_slot e772_to_xu8_three
 e774_to_xf2_cut e774_to_xu8_good e774_to_xy4_slot2 e786_to_v10_fold exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid f17_to_h93_rows
 i03_to_zf0_contact v18_to_xf4_cut xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xx7_to_xy4_slot4 xx7_to_xy4_state xy4_to_xz4_num xz0_to_ze2_plain.
From BusyCoq Require BB62 TM.
From L3 Require lin3e9_inv lin3e695_turn lin3e93_sweep lin3e9_unit lin3e596_link lin3e572_depth.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3e221_loop lin3e41_tow.
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowPrice lin3e570_slots.feeAt lin3e653_start.horizonX lin3e653_start.horizonY tollL
 lin3e566_law.thirdValue.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation feeAt := lin3e570_slots.feeAt.
Local Notation savedAt := lin3e570_slots.savedAt.
Local Notation rowGap := lin3e566_stream.rowGap.
(* The gates of the rows rD k j, j + 5 <= k, at a date 0 mod 4 one before the deadline, with 15 A <= 352 X: trainPrice, slotReady, the third gap, and
   that what is handed up is the next row's own input (gates); wide_raises : the row above can have its deadline raised. *)
(* unpaid, date 0 mod 4, one before the deadline, 15 A <= 352 X *)
Definition edgeWide k j : Prop := rU k j mod 4=0 /\ S (rU k j)=rM k j /\ 12<=rU k j /\
 (15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=352*4^Z.of_nat (dP (rD k j)))%Z.
Section Gate.
Variables n j:nat.
Local Notation k := (level n).
Hypothesis K : 6<=k.
Hypothesis J : j+5<=k.
Hypothesis W : edgeWide k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation x := (rowPrice (rD k j) (rR k j) (rU k j)).
Lemma phase0 : u=thirdDate (thirdLength u)+3.
Proof. destruct W as (M4 & _ & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma early1 : u<m. Proof. pose proof W as (_ & E & _). lia. Qed.
Lemma over1 : (dM d<x)%Z.
Proof. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[pose proof early1;lia|exact E]. Qed.
Lemma positive1 : (0<=x)%Z.
Proof.
 destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & _). pose proof (Nat.Div0.mul_div_le u 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r u (u/2) V ltac:(lia))).
Qed.
Lemma digit1 : (x mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof.
 pose proof early1. destruct (lin3xu0_row.row_ready k j K ltac:(lia) ltac:(lia)) as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
Qed.
Definition gatesAt : Prop :=
 lin3e774_inside.trainPrice d x /\ lin3e769_ready.slotReady P x (feeAt d r (thirdDate (thirdLength u))) /\
 (0<=lin3e230_cost.thirdGap P (savedAt d r (thirdDate (thirdLength u)) (rowGap d r (thirdLength u))))%Z /\
 lin3e525_tick.further P x (feeAt d r (thirdDate (thirdLength u))) (savedAt d r (thirdDate (thirdLength u)) (rowGap d r (thirdLength u)))=rowIn (rD k (S j)) (rR k (S j)) (rM k (S j)) /\
 dP (rD k (S j))=Pnx P.
Lemma gates_three : j=1 -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & _ & Ch). pose proof phase0 as Ph. pose proof over1 as Ov. pose proof positive1 as Po. pose proof digit1 as Dg. pose proof early1 as Lt. unfold gatesAt. rewrite E in Ch,Ph,Ov,Po,Dg,Lt|-*.
 change (rU k 1) with (horizonY k) in Ph,Ch,Ov,Po,Dg,Lt|-*. change (rM k 1) with (thirdLength (horizonX k)) in Lt. change (rM k 2) with (thirdLength (horizonY k)).
 change (rR k 1) with (lin3e566_law.thirdValue k 0) in Ch,Ov,Po,Dg|-*.
 assert (Tp:lin3e774_inside.trainPrice (rD k 1) (rowPrice (rD k 1) (lin3e566_law.thirdValue k 0) (horizonY k))).
 { change (rD k 1) with (lin3e41_fin.d4K k 0 0 0) in Po,Ch,Dg|-*.
   assert (H1:dh (lin3e41_fin.d4K k 0 0 0)=k+9) by reflexivity. assert (H2:dc (lin3e41_fin.d4K k 0 0 0)=lin3e40_w4.c4h k) by reflexivity. rewrite H1,H2 in Dg.
   exact (conj Po (conj Ch (lin3e774_third.third_good k _ ltac:(clear -K;lia) Dg))). }
 rewrite <-(lin3i49_final.third_base k K) in Tp,Ch,Ov,Po,Dg|-*. change (rD k 1) with (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) in Tp,Ch,Ov,Po,Dg|-*.
 pose proof (lin3e653_start.computed_second k K) as X. pose proof (lin3e653_start.computed_third k K) as Y.
 split;[exact Tp|].
 destruct (lin3e772_gates.margin_gates k _ _ K X Y ltac:(lia) Ph Ov (conj Po Ch)) as (Sl & Rm).
 split;[exact Sl|]. split;[exact Rm|]. split;[exact (lin3e772_clock.last_input k _ _ K X Y ltac:(lia) Ph Po)|].
 exact (proj1 (lin3e771_clock.fourth_relation k _ _ K X Y)).
Qed.
Lemma gates_up i : j=S (S i) -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & _ & Ch). pose proof phase0 as Ph. pose proof positive1 as Po. pose proof digit1 as Dg. unfold gatesAt.
 pose proof (lin3xy4_gate.route_up n i K ltac:(lia)) as Route. pose proof (lin3xw7_ready.floor52_6 k j ltac:(lia) ltac:(lia)) as Fl.
 pose proof (lin3xu0_row.row_fund k j K ltac:(lia)) as Fu. destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & _).
 assert (Sz:dP (rD k (S j))=Pnx P) by exact (lin3xu0_row.row_next_size k j K ltac:(lia)).
 rewrite E in Ch,Ph,Po,Dg,Fl,Fu,V,Sz|-*. set (u0:=rU k (S (S i))) in *. set (h:=thirdLength u0) in *.
 change (rD k (S (S i))) with (profile k i) in *. change (rR k (S (S i))) with (amount k i) in *. change (rD k (S (S (S i)))) with (profile k (S i)) in *. change (rR k (S (S (S i)))) with (amount k (S i)). change (rM k (S (S (S i)))) with h.
 assert (Fd:forall l,thirdDate h<=l<thirdDate h+3 -> rowFund (profile k i) (amount k i) l) by (intros l L;apply Fu;lia).
 split. { split;[exact Po|]. split;[exact Ch|]. intro Mi. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   exact (lin3xu8_good.profile_good k i _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi). }
 assert (Rm:lin3xx7_slot.dateRoom k i (thirdDate h)) by (apply lin3xx7_slot.room_floor;[lia|replace (k-5-S (S i)) with (k-7-i) in Fl by lia;lia]).
 rewrite Ph in Po,Ch|-*. 
 pose proof (lin3xy4_slot4.slot_wide k i (amount k i) (thirdDate h) K ltac:(lia) Fd (proj1 (proj2 (proj2 V))) Rm) as Slot. cbv zeta in Slot.
 split;[exact (Slot Ch)|]. split;[exact (proj2 (lin3xx7_ready.ready_room k i h K ltac:(lia) Route Fd Po))|].
 split;[exact (lin3xx7_ready.sent_up k i h K ltac:(lia) Route Fd Po)|exact Sz].
Qed.
Theorem gates : 1<=j -> gatesAt.
Proof. intro J1. destruct (Nat.eq_dec j 1) as [E|N1];[exact (gates_three E)|]. exact (gates_up (j-2) ltac:(lia)). Qed.
Lemma wide_raises : S j+4<=k -> raisedOK k (S j).
Proof.
 intro Jk. pose proof W as (M4 & _ & X12 & _). pose proof (lin3xw3_low.date_floor6 k j ltac:(lia) ltac:(lia)) as F49. unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K Jk) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - pose proof W as (_ & _ & _ & Ch). unfold lin3e772_index.chargeAt in Ch. rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
End Gate.
