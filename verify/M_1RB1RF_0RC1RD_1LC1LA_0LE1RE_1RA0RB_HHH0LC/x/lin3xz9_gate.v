(* lin3xz9_gate (stage lin3xz9; the gates from lin3xy4_gate by work/lin3xz9/gen1.py): THE ROWS rD k j, j + 5 <= k, AT A DATE ONE BEFORE THE DEADLINE.
     Section Edge, any price up to AP, even date: plain_edge (lin3xz1_plain.plainDate), digit_edge (the digits at the deadline), saved_edge (the walk to the raised deadline with marker 0 saved, over any slot a register reads);
     Section Gate, date 0 mod 4, 15 A <= 352 X: gates (trainPrice, slotReady, the third gap, what is handed up is the next row's own input) and wide_raises.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy4_gate lin3xy4_law lin3xw3_low lin3exv_dates lin3exv_edge lin3e725_tag lin3i12_fee lin3h78_wide lin3w11_rows lin3xy0_row lin3xw4_row lin3xw4_res lin3xz1_plain lin3e659_bound lin3e663_drift lin3e695_turn lin3e716_turn lin3h97_row lin3v13_scan lin3ya8_z_xu0_walk lin3xd7_spent lin3xy4_walk lin3xx7_law lin3xs6_z_f10_guard lin3ya8_z_xv4_link lin3f27_link lin3e714_train lin3e766_roll lin3e93_sweep lin3e9_unit lin3xv6_kind lin3xv6_link lin3xy4_slot2 lin3xy4_slot4 lin3xi2_visit lin3xx7_ready lin3xx7_slot lin3xu8_pass lin3xu8_visit lin3xu8_good lin3xw7_ready lin3e772_gates lin3e772_clock lin3e772_hit lin3e772_test lin3e771_clock lin3e764_base lin3e764_frame lin3e763_chain lin3e765_back lin3e764_clock lin3e645_wide lin3e581_range lin3e774_inside lin3e774_third lin3e774_residue lin3e769_ready lin3e729_caller lin3e674_clock lin3e672_lean lin3e666_tail lin3e669_align lin3e653_start lin3e617_path lin3e650_pair lin3e596_link lin3e584_row lin3e584_plan lin3e573_order lin3e572_step lin3e570_slots lin3e566_stream lin3e564_request lin3e565_seed lin3e565_tail lin3e525_tick lin3e230_cost lin3xu0_walk lin3i49_final lin3e221_loop lin3xe2_rows lin3xi2_spent lin3e786_test lin3e583_block lin3e572_depth lin3e572_real lin3e41_fin lin3e40_w4 lin3e566_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation feeAt := lin3e570_slots.feeAt.
Local Notation savedAt := lin3e570_slots.savedAt.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowPrice lin3e570_slots.feeAt horizonX horizonY tollL.
Local Notation AP := lin3e9_unit.AP.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Section Edge.
Variables k j:nat.
Hypothesis K : 7<=k.
Hypothesis J5 : j+5<=k.
Let J : j+4<=k := ltac:(lia).
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation y := (rowPrice (rD k j) (rR k j) (rU k j)).
Hypothesis Ed : S u=m.
Hypothesis Cap : (y<=AP P)%Z.
Lemma date49 : 49<=u. Proof. exact (lin3xy4_law.floor_of k j K J5). Qed.
Lemma under : (y<tollL P)%Z.
Proof. exact (Z.le_lt_trans _ _ _ Cap (lin3xy0_row.toll_ap k j K J)). Qed.
Lemma ready_edge : lin3e729_row.readyRow d r (S j) u (S u).
Proof. rewrite Ed. exact (lin3xu0_row.row_ready k j K J). Qed.
Lemma clear_edge : lin3f56_lean.clearOK d r (S u). Proof. exact (lin3xy4_law.clear_of k j K J5 (S u) ltac:(lia)). Qed.
Lemma early_edge a : 1<=a<u -> lin3e722_price.earlyPrice P (rowPrice d r a).
Proof. intro A. exact (lin3i12_fee.basic_early _ _ _ _ _ a (lin3xu0_row.row_basic k j K J) A). Qed.
Theorem plain_edge : lin3xz1_plain.plainDate d r u (S j).
Proof.
 pose proof date49 as U. unfold lin3xz1_plain.plainDate. cbv zeta.
 split;[exact (lin3xu0_row.row_reg k j K J)|]. split;[exact (lin3xu0_row.row_plain k j K J)|]. split;[exact ready_edge|]. split;[lia|]. split;[exact Cap|]. split;[exact under|]. split;[exact early_edge|exact clear_edge].
Qed.
Lemma paid_after : (tollL P<=rowPrice d r (S u))%Z /\ wideMarker d r (S u)+2<=S u/2.
Proof. pose proof date49 as U. exact (lin3xv6_kind.next_paid k j d r u K (lin3xu0_row.row_is k j K J) ltac:(lia) (lin3xv6_kind.past_ceiling k j K J ltac:(lia))). Qed.
Hypothesis Ev : u mod 2=0.
Lemma digit_edge : lin3e716_turn.digitOK d r (S u).
Proof.
 pose proof date49 as U. destruct (lin3xu0_row.row_ready k j K J ltac:(lia)) as (V & Li & _ & _ & _ & Mk). destruct paid_after as (Pd & _).
 destruct (lin3e663_drift.reached_bar d r (S u) (S u/2) (le_n _) (Z.lt_le_trans _ _ _ (lin3xy0_row.toll_ap k j K J) Pd)) as (Fo & _).
 assert (Mk1:lin3e695_turn.markedFrom d r (S u)) by (intros a b A B;refine (Mk a b ltac:(lia) _);pose proof (Nat.div_mod_eq u 2);pose proof (Nat.div_mod_eq (S u) 2);pose proof (Nat.mod_upper_bound u 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia));lia).
 exact (lin3e716_turn.digits_from d r (S j) (S u) V Li Mk1 Fo (S u) (le_n _)).
Qed.
Theorem saved_edge S0 f mg fr lo hi : (valueAt d r m 0<=AP P)%Z -> lin3xx7_law.slotRead P mg f S0 -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r u (S (S u))+4<=lin3e714_train.limit P ->
 lin3ya8_z_xv4_link.walkB mg P (fr,3) (f,3) lo hi (lin3f27_link.rowGrow d r u (S (S u))) 1 (fun T=>lin3e766_roll.afterPasses d r (S u) (u/2) (S (S u)) (S0 T)).
Proof.
 intros Sv Rd R0 R1 Lo Hi. pose proof date49 as U. destruct paid_after as (Pd & Ma).
 assert (La:0<wideMarker d r (S (S u)-1)) by (replace (S (S u)-1) with (S u) by lia;rewrite Ed;exact (saved_pos k j m K J ltac:(lia) Sv)).
 assert (Er:lin3xu0_walk.evenRow d r u (S (S u))) by exact (conj Ev (conj (Nat.lt_succ_diag_r _) (conj (Nat.le_trans 12 49 _ ltac:(lia) U) (conj Cap (conj under (conj Pd (conj Ma La))))))).
 destruct (lin3ya8_z_xu0_walk.even_form k j (S (S u)) K J ltac:(lia) Er clear_edge) as (Ok & Gd & _).
 rewrite (lin3xd7_spent.half_evenS u Ev) in Gd.
 exact (lin3xy4_walk.saved_gen d r u (S (S u)) (proj1 (proj1 (lin3xu0_row.row_reg k j K J))) (lin3xu0_row.row_plain k j K J) Ok ltac:(lia) La (lin3v13_scan.guards_V _ _ _ _ _ Gd) S0 f mg fr lo hi Rd R0 R1 Lo Hi).
Qed.
End Edge.
(* unpaid, date 0 mod 4, one before the deadline, 15 A <= 352 X *)
Definition edgeWide k j : Prop := rU k j mod 4=0 /\ S (rU k j)=rM k j /\ 12<=rU k j /\
 (15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=352*4^Z.of_nat (dP (rD k j)))%Z.
Section Gate.
Variables n j:nat.
Local Notation k := (level n).
Hypothesis K : 7<=k.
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
Lemma gates_two : j=0 -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & _ & Ch). pose proof phase0 as Ph. unfold gatesAt. rewrite E in Ch,Ph|-*.
 change (rU k 0) with (horizonX k) in Ph,Ch|-*. change (rD k 0) with (lin3e437_six.secondD k) in Ch|-*. change (rR k 0) with (lin3e554_source.initialUpper k) in Ch|-*.
 split;[exact (proj2 (lin3e786_test.second_train k K) Ch)|].
 split;[exact (lin3xy4_slot2.slot_two_wide k _ K Ph Ch)|].
 split;[exact (proj2 (lin3xi2_visit.ready_room k _ K Ph))|]. split;[|reflexivity].
 rewrite (lin3xi2_visit.sent_three k _ K Ph). change (rR k 1) with (lin3e566_law.thirdValue k 0). rewrite <-(lin3i49_final.third_base k K). reflexivity.
Qed.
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
 pose proof (lin3xy4_gate.route_up n i K ltac:(lia)) as Route. pose proof (lin3xw7_ready.floor52 k (k-7) j ltac:(lia) ltac:(lia)) as Fl.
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
Theorem gates : gatesAt.
Proof. destruct (Nat.eq_dec j 0) as [E|N0];[exact (gates_two E)|]. destruct (Nat.eq_dec j 1) as [E|N1];[exact (gates_three E)|]. exact (gates_up (j-2) ltac:(lia)). Qed.
Lemma wide_raises : S j+4<=k -> raisedOK k (S j).
Proof.
 intro Jk. pose proof W as (M4 & _ & X12 & _). pose proof (lin3xw3_low.date_floor k (k-7) j ltac:(lia) ltac:(lia)) as F49. unfold raisedOK. cbv zeta.
 pose proof (lin3xu0_row.row_is k j K ltac:(lia)) as R. pose proof (lin3xu0_row.row_is k (S j) K Jk) as R'.
 pose proof (lin3exv_dates.extra_row k j _ _ _ _ (rU k j) K R R' M4 X12) as Lk. change (lin3e565_tail.thirdLength (rU k j)) with (rM k (S j)) in Lk.
 refine (lin3exv_edge.extra_total k (S j) _ _ _ _ K R' _ Lk _).
 - cbn [lin3xu0_row.rM]. unfold lin3e565_tail.thirdLength. apply (Nat.div_le_lower_bound (rU k j-9) 4 2);lia.
 - pose proof W as (_ & _ & _ & Ch). unfold lin3e772_index.chargeAt in Ch. rewrite <-(lin3xu0_row.row_size k j K ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia.
Qed.
End Gate.
