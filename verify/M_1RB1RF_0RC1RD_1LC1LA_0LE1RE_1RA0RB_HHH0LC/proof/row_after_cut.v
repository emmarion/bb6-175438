(* A row past its ceiling keeps turning, and the register that comes back reads the row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require level_number margin_range price_register reading_table register_state root_date_index root_last_turn row_gaps row_order row_prefix
 row_turns size_costs size_level train_step root_free row_toll.
From L3 Require Import row_gaps child_enter frozen_word margin_law row_table row_visit token_balance visit_step.
Import row_table row_turns row_visit pair_place root_date_index row_order row_prefix visit_bill reading_table price_register margin_range margin_law
 root_last_turn train_step register_state size_costs frozen_word level_number size_level visit_step.
Local Open Scope nat_scope.
Local Opaque rowIn thirdLength.
Definition returnFields d r m :=
 let j:=thirdLength m in let h:=localDate (S j) in
 advanceFields d r h (m-h) (rowGap d r j,None,None).
Local Transparent rowIn thirdLength.
Local Opaque upperP.
Local Transparent upperP.
Lemma clock_keep d r u v t R :
 tapeZ (dP d) (rowAt d r u v t) R=trailR (passGaps d r u (u/2)) (slotTape (dP d) v (tapeZ (Pnx (dP d)) t R)).
Proof. apply row_tape. Qed.
Local Opaque tollL valueAt.
Lemma next_toll d r u j : viable d r -> j<=u -> (dM d<valueAt d r u j)%Z -> (token_balance.tollL (dP d)<=valueAt d r (S u) j)%Z.
Proof. intros V J X. pose proof (mark_grows d r u j V J). pose proof (toll_ratio d (proj1 V)). lia. Qed.
(* A row with z saved markers can make its turn at the date v by itself: the price that stands at the next marker is at the toll. *)
Definition canKeep d r v z := z<=v/2 /\ (token_balance.tollL (dP d)<=valueAt d r v z)%Z.
(* Then the first price above AP comes at one of these markers, or it is that price. *)
Lemma kept_marker d r v z : viable d r -> canKeep d r v z -> let h:=wideMarker d r v in
 h<=z<=v /\ (price_register.AP (dP d)<valueAt d r v h)%Z /\ (h<z \/ (token_balance.tollL (dP d)<=valueAt d r v h)%Z).
Proof.
 intros V (Z & T) h. pose proof (Nat.Div0.mul_div_le v 2). pose proof (toll_ratio d (proj1 V)).
 destruct (reached_bar d r v z Z ltac:(lia)) as [F Le]. fold h in F,Le. split;[lia|]. split;[exact F|].
 destruct (Nat.eq_dec h z) as [->|N];[right;exact T|left;lia].
Qed.
(* One date later the price at this marker is at the toll. So a row that can make one turn can make all later ones. *)
Lemma keep_next d r v z : viable d r -> canKeep d r v z -> canKeep d r (S v) (wideMarker d r v).
Proof.
 intros V K. destruct (kept_marker _ _ _ _ V K) as (_ & F & _). pose proof (proj1 (usable d r v)). pose proof (Nat.Div0.mul_div_le v 2).
 pose proof (Nat.Div0.div_le_mono v (S v) 2 ltac:(lia)). pose proof (toll_ratio d (proj1 V)). split;[lia|apply (next_toll d r _ _ V);lia].
Qed.
Local Transparent tollL valueAt.
Local Opaque valueAt wideMarker BQ.
(* The size that a register of width w can take: all its cellsOf but one in 64 and twenty more. *)
Definition roomOf w := w-w/64-20.
Lemma room_pays w q a : 1<=w<=q -> a<=roomOf w -> 1<=a -> (Z.of_nat w*(Z.of_nat w+1)*(256*p4 a)<=p4 q)%Z.
Proof.
 unfold roomOf. intros W A A1. pose proof (Nat.div_mod_eq w 64) as D. pose proof (Nat.mod_upper_bound w 64 ltac:(lia)) as M.
 set (n:=w/64) in *. clearbody n.
 assert (G:((64*Z.of_nat n+64)*(64*Z.of_nat n+64)*256<=p4 (n+20))%Z).
 { clear. induction n as [|n IH];[apply Z.leb_le;reflexivity|]. change (S n+20) with (S (n+20)). rewrite fourS. nia. }
 refine (Z.le_trans _ (p4 (n+20)*p4 a) _ _ _).
 - rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[apply Z.lt_le_incl,four_pos|]. refine (Z.le_trans _ _ _ _ G). apply Z.mul_le_mono_nonneg_r;[lia|]. nia.
 - rewrite <-p4plus. apply compare_p4;lia.
Qed.
(* A register that starts at the size P0 keeps it until its width gives more. The reserve is the width itself. *)
Definition regSize P0 w := Nat.max P0 (roomOf w).
Definition stands P0 x fr w c s := frontAt x (Z.of_nat w) (p4 (regSize P0 w)) fr w c s.
(* An eighth of a size P is room enough. *)
Lemma size_eighth P0 P Q w : N.to_nat 512<=P -> Q<=row_visit.Pnx P -> Q+P/8<=w -> Q<=regSize P0 w.
Proof.
 unfold regSize,roomOf,row_visit.Pnx. intros L Q4 W. pose proof (Nat.div_mod_eq P 8). pose proof (Nat.mod_upper_bound P 8 ltac:(lia)).
 pose proof (Nat.div_mod_eq w 64). pose proof (Nat.mod_upper_bound w 64 ltac:(lia)). lia.
Qed.
(* A register that had a smaller reserve is lifted by its width alone, whatever the size A was before. *)
Lemma lifted P0 A r w k h q b s : P0<=A -> 1<=r<w -> w<=q -> margin (Z.of_nat r) (p4 A) k h q b s -> margin (Z.of_nat w) (p4 (regSize P0 w)) k h q b s.
Proof.
 intros Q R W H. apply (margin_rate.smaller (Z.of_nat r) _ _ _ _ _ _ _ ltac:(lia) (register_size.compare_p4 _ _ Q)) in H. unfold regSize. destruct (Nat.max_spec P0 (roomOf w)) as [[C ->]|[C ->]].
 - apply (margin_rate.weaken (Z.of_nat r+1));[lia|]. refine (margin_rate.lift_paid (Z.of_nat r) _ _ _ _ _ _ _ ltac:(lia) (Z.lt_le_incl _ _ (register_size.four_pos P0)) _ (Z.lt_le_incl _ _ (register_size.four_pos _)) H).
   refine (Z.le_trans _ _ _ _ (room_pays w q (roomOf w) ltac:(lia) (le_n _) ltac:(lia))). apply Z.mul_le_mono_nonneg_r;[pose proof (register_size.four_pos (roomOf w));lia|]. nia.
 - exact (margin_rate.weaken (Z.of_nat r) (Z.of_nat w) _ _ _ _ _ _ ltac:(lia) H).
Qed.
(* So a register that was read at any size and reserve below its width stands again. *)
Lemma stand P0 r A x fr w c s : 1<=r -> r+1<=w -> P0<=A -> frontAt x (Z.of_nat r) (p4 A) fr w c s -> stands P0 x fr w c s.
Proof. intros R W Q. exact (lifted P0 A r w _ _ (lag fr x+w) _ _ Q ltac:(lia) ltac:(lia)). Qed.
Lemma size_up P0 P1 w w' : P0<=P1 -> w<=w' -> regSize P0 w<=regSize P1 w'.
Proof.
 intros A L. unfold regSize,roomOf. pose proof (Nat.div_mod_eq w 64). pose proof (Nat.mod_upper_bound w 64 ltac:(lia)). pose proof (Nat.div_mod_eq w' 64). pose proof (Nat.mod_upper_bound w' 64 ltac:(lia)). lia.
Qed.
(* Marker zero alone controls the fee when the whole row has been
   spent. Until then its price is already below the ceiling. *)
Definition feeBound d r u :=
 (valueAt d r u 0-token_balance.tollL (dP d)<=64*p4 (dP d))%Z.
Local Transparent valueAt wideMarker BQ.
Fixpoint liftP n P := match n with 0=>P | S a=>liftP a (Pnx P) end.
Local Open Scope Z_scope.
Local Opaque valueAt wideMarker.
Lemma old_value d r u j : viable d r -> (j<u)%nat ->
 0<=3*valueAt d r (pred u) j<=valueAt d r u j.
Proof. intros V J. pose proof (mark_grows d r (pred u) j V ltac:(lia)) as E. replace (S (pred u)) with u in E by lia. lia. Qed.
Local Transparent valueAt wideMarker.
Local Open Scope nat_scope.
Definition earlyPrice P x := (0<=x /\ 4*x<=p4 P /\ x mod 4=3)%Z.
Lemma early_call P x : size_costs.RegSz P -> earlyPrice P x -> price_charge_at.callable P x.
Proof. intros R (_ & B & _). pose proof (size_costs.A_big _ R). unfold price_charge_at.callable,price_charge_at.chargeAt. lia. Qed.
Lemma low_cap P x : size_costs.RegSz P -> earlyPrice P x -> (x<=AP P)%Z.
Proof. intros R (_ & B & _). pose proof (row_price_bounds.ceiling P R). pose proof (four_pos P). lia. Qed.
Local Open Scope Z_scope.
Lemma next_square P : p4 (Pnx P)=65536*((p4 P*p4 P)*(p4 P*p4 P)).
Proof. rewrite token_balance.raised_power. ring. Qed.
Local Open Scope nat_scope.
Local Opaque rowPrice.
Lemma paid_early d r U i : rowPrefix d r U -> 1<=i<=U -> earlyPrice (dP d) (rowPrice d r i).
Proof.
 intros R (I & L). destruct (price_cap d r i (shorter d r U i R L)) as (X0 & X1).
 exact (conj X0 (conj X1 (plain_digit d r i (i/2) (proj1 R) (Nat.div_lt i 2 ltac:(lia) ltac:(lia))))).
Qed.
Local Transparent rowPrice.
Lemma original_prices d r x :
 plainRow d r -> 0<x -> (rowPrice d r (x-1)<=AP (dP d))%Z -> pricesFit d r x (x/2).
Proof.
 intros D X T.
 set (v:=x-1) in *.
 pose proof (Nat.div_mod x 2 ltac:(lia)).
 pose proof (Nat.div_mod v 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound v 2 ltac:(lia)).
 replace x with (S v) at 1 by (unfold v;lia).
 apply tags_before;[exact D|].
 intros i I. exact (Z.le_trans _ _ _ (mark_order d r v i v (v/2) (proj1 D) ltac:(lia) (le_n _) ltac:(lia)) T).
Qed.
Local Opaque upperP lastTurnO P0K rootDateO.
(* The turns of the root before its last one are paid, and a paid turn leaves the budget of the next shift. *)
Theorem root_budget o n Q : let k:=level n in Q<lastTurnO o k -> root_shift.budgetO o (S n) Q.
Proof.
 intros k B. assert (K:4<=k) by (unfold k,level;lia). pose proof (turn_room o k K) as Room.
 pose proof (turn_limit o n Q ltac:(fold k;lia)) as C. split;[unfold pairsO in *;lia|].
 exact (full_turn o k Q ltac:(lia) (proj1 (proj2 (turn_date o k K)) Q B)).
Qed.
Local Transparent upperP lastTurnO P0K rootDateO.
Lemma frozen_view P g T : tapeB P (Some g) T=margin_law.Bword P g T.
Proof. cbn [tapeB]. replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite frozen_block.wov_fzB by lia. reflexivity. Qed.
Lemma pow_lin z : 1024*(z+1)<=4^(5+z).
Proof.
 induction z as [|z IH];[apply Nat.eq_le_incl;reflexivity|].
 replace (5+S z) with (S (5+z)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.
