(* A row's visit with a price on a strip: it drops markers and starts a shorter child. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue machine_rules mass_growth price_charge_at price_register register_jump register_round register_state root_turn
 row_gaps row_order row_price_bounds row_price_level row_tenth row_turns size_costs size_level strip_head strip_search sweep_tape tape_walk
 token_formula train_left visit_landing word_block.
From L3 Require Import child_enter root_amount row_table row_visit strip_drop token_balance visit_step.
Import ListNotations.

Module mass_gain.
Lemma half_le u : u/2<=u. Proof. apply Nat.div_le_upper_bound;lia. Qed.
End mass_gain.

Module strip_row.
Import row_price_bounds mass_growth size_costs token_formula pair_place price_register root_amount visit_step row_price_level row_table row_turns
 row_order register_state visit_landing machine_rules sweep_tape register_round register_jump train_left word_block row_gaps landing_residue
 size_level price_charge_at strip_head strip_search strip_table row_visit strip_drop.
Local Open Scope Z_scope.
Lemma reg_row k : (4<=k)%nat -> RegSz (upperP k).
Proof. intro K. exact (size_costs.regPL k 1 ltac:(lia)). Qed.
(* Put the price ceiling, AP and the toll in one unit of account.
   The implication is the maximum excess allowed on a full crossing. *)
Record thresholds k : Prop := {
 toll_mass : 3*vL lam2 (kap2K k) (token_balance.tollL (upperP k))<32*lam2*root_power k;
 fee_room : forall x,vL lam2 (kap2K k) x<=256*limitMass k ->
    x-token_balance.tollL (upperP k)<=64*root_power k
}.
Lemma root_bounds k : (4<=k)%nat -> thresholds k.
Proof.
 intro K. pose proof (reg_row k K) as R.
 pose proof (proj1 (root_turn.ceiling_bounds k ltac:(lia))) as N.
 pose proof (row_tenth.ap_form _ R) as A. pose proof (row_tenth.toll_form _ R) as T.
 constructor;unfold limitMass,root_power,vL,lam2,M2K in *;fold (upperP k) in *;intros;lia.
Qed.
Local Opaque valueAt root_amount.startMass base_power limitMass.
(* Marker zero at the date q+1 has the gain lam2^(q+1), and the first
   amount of the turn q has one more factor. *)
Lemma marker_mass b k q m t : (4<=k)%nat -> 0<=m ->
 2^74<=m*(t*lam2) -> t*firstAmount b k q<=2^pK k ->
 capital (root k) (valueAt (root k) (root_amount.before b k) (S q) 0)<=m*limitMass k.
Proof.
 intros K M Check Paid. rewrite mass_mark. change (capital (root k) (root_amount.before b k)) with (root_amount.startMass b k). destruct (root_turn.root_ratio b k ltac:(lia)) as ((L & B & _) & _ & R).
 set (g:=lam2^Z.of_nat (S q)). change (gainAt (dlam (root k)) (S q) 0) with (1*g). assert (G:0<=g) by (apply Z.pow_nonneg;unfold lam2;lia).
 unfold firstAmount in Paid. rewrite date_amount in Paid by lia. replace (lam2^Z.of_nat (S (S q))) with (lam2*g) in Paid by (unfold g;rewrite <-Z.pow_succ_r by lia;f_equal;lia).
 pose proof (proj1 (root_turn.seed_band b k)) as Y. apply (Z.mul_le_mono_pos_r _ _ _ B). change (base_power k) with (2^pK k) in *.
 apply (Z.mul_le_mono_nonneg_l _ _ g G) in R. apply (Z.mul_le_mono_nonneg_l _ _ (g*(root_turn.seedY b k*limitMass k))) in Check;[|apply Z.mul_nonneg_nonneg;[exact G|apply Z.mul_nonneg_nonneg;lia]].
 apply (Z.mul_le_mono_nonneg_l _ _ (m*limitMass k)) in Paid;[|apply Z.mul_nonneg_nonneg;lia]. clear - R Check Paid. lia.
Qed.
Lemma fee_cap b k q : (4<=k)%nat -> 5*1021*256*1021*firstAmount b k q<=2^pK k ->
 valueAt (root k) (root_amount.before b k) (S q) 0-token_balance.tollL (upperP k)<=64*p4 (upperP k).
Proof.
 intros K H. pose proof (marker_mass b k q 256 (5*1021*256*1021) K ltac:(lia) ltac:(vm_compute;discriminate) H) as M.
 exact (fee_room k (root_bounds k K) _ M).
Qed.
Local Transparent valueAt root_amount.startMass base_power limitMass.
(* The last price x of a row in front of the slot marker: it lands at size P, or, when it is past the last landing of that size
   (x > AP P), at size P - 1. *)
Definition contactAt (far:bool) P x := RegSz P /\ 0<=x /\ if far then Lands (P-1) (UKg (P-1)-(UKg P-x)) else Lands P x.
(* Past the last landing the register loses one size, leaves the marker of that size and meets the slot marker with size P - 1. *)
Lemma enter_slot far P x X l t c : contactAt far P x -> brings P x X l (trailR [sixGap P] (trainR (dts P) t)) c ->
 exists C,slotAt far P x C /\ c -[tm]->* C (ls l (btoks (leftOf (seenAt far P)++[X]))) (trainR (dts P) t).
Proof.
 intros (Reg & X0 & Land) C. pose proof (proj1 Reg) as HP. destruct far.
 - set (K:=(P-1)%nat) in *. assert (EP:P=S K) by (unfold K;lia).
   replace x with (UKg P-(UKg P-x)) in C by lia. rewrite EP in C at 1 2.
   destruct (falls_one (K:=K) (d:=UKg P-x) ltac:(lia) ltac:(rewrite <-EP;lia) C) as (c1 & Go & C1).
   destruct (meet (P:=K) (H:=sixGap P) ltac:(lia) Land ltac:(unfold sixGap;rewrite EP,LpN_S;lia) C1) as (D & M & Run). rewrite <-EP in *.
   pose proof (KR_UKg K) as KK. pose proof (KR_R P Reg) as KP.
   pose proof (UK_R P Reg) as UC. change (UKg P=8*Z.of_N (LpN P)-3*Z.of_nat P-4) in UC. pose proof (size_costs.toll_gen K) as UK0.
   pose proof (register_size.L_A P) as LP. pose proof (LpN_S K) as LS. rewrite <-EP in LS.
   exists D. split.
   + unfold slotAt,contactOver in *. cbn [sizeAt]. fold K. replace (startAt true P x) with (4*(AP K+2-(UKg K-(UKg P-x)))+22-Z.of_N (sixGap P)) by (unfold AP;unfold startAt,lowStart,chargeAt,sixGap;rewrite (fourS P);lia).
     replace (KR P-3*x+6) with (KR K+6-3*(UKg K-(UKg P-x))) by lia. exact M.
   + replace (leftOf (seenAt true P)) with [N.of_nat (6*Lp P+2)] by (unfold leftOf,seenAt,sixLabel;rewrite LpN_eq;cbn [app map rev];f_equal;lia).
     rewrite btoks_app,tape_walk.ls_append. exact (evstep_trans _ _ _ _ Go Run).
 - destruct (meet (P:=P) (H:=sixGap P) ltac:(lia) Land (N.le_refl _) C) as (D & M & Run). exists D. split;[|exact Run].
   unfold slotAt,contactOver,sixGap in *. rewrite (contact_charge P x Reg) in M. unfold startAt. rewrite Z.add_0_r. replace (KR P-3*x+6) with (KR P+6-3*x) by ring. exact M.
Qed.
(* The one entrance of a fall: it is a passage. The labels of the fall lie on the left, and what is left of the price goes on at the last size, in
   front of what follows the slot marker. *)
Definition falls P j x ws n T v := let q:=fallSize P j n in
 forall t,passesTo P x (trailR [sixGap P] (trainR (dts P) t)) (gapsOf (ws++[v])) q (priceOf q T) (trainR (dts n) t).
Theorem fall far P h x j :
 contactAt far P x -> x<=9*p4 P -> (far=true -> (1<=j)%nat) -> (h+j<P)%nat -> digits P h (lowStart P x) -> 15*(lowStart P x+raise P j)<8*p4 P ->
 exists ws n T v,fell P h j x ws n T v /\ falls P j x ws n T v.
Proof.
 intros C X9 J1 Lg W Top. destruct (visit far P h x j (proj1 C) X9 Lg J1 W Top) as (ws & n & T & v & Fell & Path). exists ws,n,T,v. split;[exact Fell|].
 destruct Fell as (_ & _ & All). unfold gapsOf in All. rewrite Forall_map,Forall_forall in All.
 intros t X l c B. destruct (enter_slot far P x X l t c C B) as (A & Slot & Cross).
 rewrite btoks_app,tape_walk.ls_append in Cross. destruct (Path A Slot) as (D & End & Go). pose proof (stands_brings (ls (ls l (btoks [X])) (btoks (leftOf ws))) (trainR (dts n) t) End) as Br.
 exists (Z.to_N v),(leftOf ws++[X]),(D (ls (ls l (btoks [X])) (btoks (leftOf ws))) (trainR (dts n) t)). split;[|split;[exact (evstep_trans _ _ _ _ Cross (Go _ t))|]].
 2:{ rewrite btoks_app,tape_walk.ls_append. exact Br. }
 unfold leftOf,gapsOf. rewrite map_map,app_comm_cons,<-(rev_unit (map Z.to_N ws)). change [Z.to_N v] with (map Z.to_N [v]). rewrite <-map_app. cbn [rev]. do 2 f_equal.
 apply map_ext_in. intros m Hm. specialize (All m Hm). unfold margin_range.ranged in All. lia.
Qed.
End strip_row.
