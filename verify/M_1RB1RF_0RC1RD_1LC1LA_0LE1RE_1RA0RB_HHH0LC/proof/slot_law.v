(* The slot of a row: what a visit does to the amounts in it. An amount has a size, measured in the square of the scale A=4^P, and a last digit.
   A visit gains a gap, holds a fee in one, or saves a word in one, and a call returns one. Each of the four keeps size and digit in the range that
   the next visit needs, so a slot stays readable (slot_next), and so does the slot of a row after a call (slot_any). *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_behind_parent frozen_train merge_fee price_charge_at price_register register_residue register_state root_last_turn
 row_after_cut row_ascent row_gaps row_order row_prefix row_turns size_costs train_step.
From L3 Require Import child_enter frozen_word row_table row_visit size_regular size_row token_balance visit_step.
Import child_behind_parent merge_fee price_register register_residue register_state row_after_cut row_ascent row_table row_target row_turns row_visit
 size_costs size_row visit_bill visit_slot visit_step frozen_train frozen_word pair_amount.
Local Open Scope Z_scope.
(* The two word charges differ by 8·4^p. Both reads therefore leave
   the same last digit. *)
Lemma word_charges P :
 let p:=(2*P+3)%nat in let A:=p4 P in
 p4 p=64*(A*A) /\ Z.of_N (usualNeed p p)=Z.of_N (frozenCost P)+8*p4 p /\
 Z.of_N (usualNeed p p)<=1024*(A*A) /\
 ((P mod 4=0)%nat -> Z.of_N (frozenCost P) mod 4=0).
Proof.
 intros p A. unfold frozenCost. fold p.
 rewrite !usual_Z by (unfold p;lia). replace (2*P+2)%nat with (p-1)%nat by (unfold p;lia).
 pose proof (LpN_Z p) as E. pose proof (LpN_Z (p-1)) as F.
 replace (S (p-1)) with p in F by (unfold p;lia).
 rewrite register_size.fourS in E.
 assert (Y:p4 p=64*(A*A)).
 { rewrite p4_eq. replace (Z.of_nat p) with (3+(Z.of_nat P+Z.of_nat P)) by (unfold p;lia).
   rewrite !Z.pow_add_r by lia. reflexivity. }
 split;[exact Y|]. split;[lia|]. split;[lia|].
 intro D. apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D. unfold p. lia.
Qed.
Section Law.
Variables (P:nat) (R:RegA P).
Local Notation A := (p4 P).
Let L := proj1 R.
Let Scale := A_big P L.
(* A gap G that holds a fee at the price a loses at most 64 A and keeps its last digit. *)
Lemma hold_law G a : 64*A+4<=Z.of_N G -> 0<=a<=8*A -> let h:=Z.of_N (hold P G a) in Z.of_N G-64*A-4<=h<=Z.of_N G /\ h mod 4=Z.of_N G mod 4.
Proof.
 intros Lo B. pose proof (L_A P). unfold hold,row_gaps.gz. rewrite (KR_R P L),(UK_R P L),Z2N.id by lia. split;lia.
Qed.
Hypothesis D : (P mod 4=0)%nat.
(* The gap gained at the price x. *)
Lemma gain_law x : 0<=x -> let g:=Z.of_N (middleFee P x) in 65*A+4<=g /\ 270*(A*A)<=g /\ (x<=11*A -> g<=3072*(A*A)) /\ g mod 4=(x+2) mod 4.
Proof.
 intro B. pose proof (proj2 (row_constants.price_limits _ L)) as O. cbv zeta in O. pose proof (og_digit P D). unfold middleFee.
 assert (0<=A*x) by nia. rewrite Z2N.id by lia. repeat split;[lia|lia| |lia].
 intro U. pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) U). lia.
Qed.
(* The fee between two visits at the prices b and c is held in the gap that the first one gained. *)
Lemma fee_law b c : 0<=b<=11*A -> 0<=c<=8*A -> let f:=Z.of_N (train_cost P b c) in 256*(A*A)<=f<=3072*(A*A) /\ f mod 4=(b+2) mod 4.
Proof.
 intros (B & U) C. destruct (gain_law b B) as (Lo & J & H & E). specialize (H U). destruct (hold_law (middleFee P b) c ltac:(lia) C) as (F & M). unfold train_cost. split;lia.
Qed.
(* A word saved in a large gap g at the price x. Two kinds of word can follow. Only the cost and its last digit matter. *)
Lemma word_law g x cost : 0<=x<=11*A -> 4000*(A*A)<=Z.of_N g<=64*p4 (Pnx P) /\ Z.of_N g mod 4=3 -> Z.of_N cost<=1024*(A*A) /\ Z.of_N cost mod 4=0 ->
 900*(A*A)<=Z.of_N (wordGap P g x)-Z.of_N cost<=64*p4 (Pnx P) /\ rN (wordGap P g x-cost)%N=3%nat.
Proof.
 intros (B & H) (Z0 & V) (Cost & Digit).
 pose proof (child_enter.merge_cap P x R H) as M.
 pose proof (pair_amount.merge_floor P x R B) as F. rewrite p4plus in F.
 destruct (costs_positive P L) as (K & T). apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D.
 assert (S:Z.of_N (wordGap P g x)=Z.of_N g-4-MRof P x) by (apply Z2N.id;lia).
 split;[lia|]. apply (rN_of _ 3). rewrite N2Z.inj_sub,S by lia. unfold MRof,mergeValue.
 rewrite (Tthr_R P (proj1 (proj2 R))). pose proof (pe_digit P) as E. clear - E D V Digit. lia.
Qed.
End Law.
(* The outside digits of a contact enter the residue only through
   their sum. *)
Definition richToken P v := 4096*(p4 P*p4 P)<=v<=32*p4 (Pnx P) /\ v mod 4=3.
(* The gap z that a merge at the price x leaves behind the fee of the prices b and c. It falls by 2f for each unit of the value r of the child, f=1024 A^2.
   While the charge can be paid, 30 r stays well below 22 f. Of the last digits only the sum of b and x matters, so the law serves the rows, whose prices
   end in 3, and the blocks, whose prices end in 1. *)
Theorem token_line P b c x : let A:=p4 P in
 RegA P -> (P mod 4=0)%nat -> 0<=b -> 4*b<=A -> 0<=c<=8*A -> 0<=x -> price_charge_at.callable P x -> (b+x) mod 4=2 ->
 richToken P (token P x (train_cost P b c)-2).
Proof.
 intros A R M B U C X Ch D. pose proof (proj1 R) as L. pose proof (A_big P L) as (A1 & A2). fold A in A1,A2. pose proof (proj1 (Nat2Z.inj_le _ _) (proj1 L)) as Min.
 pose proof (og_digit P M) as Od. apply (f_equal Z.of_nat) in M. rewrite Nat2Z.inj_mod in M. pose proof (proj2 (row_constants.price_limits _ L)) as O. cbv zeta in O. fold A in O.
 assert (T:60*x+255<=352*A) by (unfold price_charge_at.callable,price_charge_at.chargeAt in Ch;fold A in Ch;lia).
 pose proof (child_behind_parent.child_price (2*P+3) (hitValue P x (Z.of_N (train_cost P b c)))) as H. cbv zeta in H. unfold token,child_behind_parent.childToken. rewrite (train_price P b c L B (proj1 C)) in *.
 assert (F:FF (2*P+3)=1024*(A*A)) by exact (third_ff P). pose proof (child_behind_parent.FF_LpN (2*P+3)) as Ff. rewrite F in *. unfold richToken. rewrite next_square. fold A. rewrite (hit_closed P b c x L) in *. set (f:=child_behind_parent.childPrice _ _) in *. clearbody f.
 fold A in H |- *. set (r:=A*(32+128*(x-b))-15*Z.of_nat P-26-b-4*c) in *. assert (E:r=32*A+128*(A*x)-128*(A*b)-15*Z.of_nat P-26-b-4*c) by (unfold r;ring). clearbody r.
 replace ((128*A+1)*x) with (128*(A*x)+x) by ring.
 assert (Ab:0<=4*(A*b)<=A*A) by (clear - B U A1;nia). assert (Ax:0<=A*x) by (clear - X A1;nia).
 assert (Cx:60*(A*x)+255*A<=352*(A*A)) by (clear - T A1;nia).
 set (q:=A*A) in *. set (v:=A*x) in *. set (w:=A*b) in *. clearbody q v w A.
 replace (22*(1024*q)*(1024*q)-30*(1024*q)*r-142) with (1024*(q*(22528*q-30*r))-142) in H by ring.
 assert (Up:q*(22528*q-30*r)<=q*(23518*q)) by (apply Z.mul_le_mono_nonneg_l;lia). assert (Lo:q*1024<=q*(22528*q-30*r)) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (Q:q*1<=q*q) by (apply Z.mul_le_mono_nonneg_l;lia). rewrite (Z.mul_assoc q),(Z.mul_comm q 23518),<-Z.mul_assoc in Up. set (y:=q*(22528*q-30*r)) in *. clearbody y.
 split;[lia|]. assert (Rr:(r+b) mod 4=2) by (clear - E M;lia). clear - H Rr Ff Od D. lia.
Qed.
Local Open Scope nat_scope.
(* The last digit 1 or 3 of a fee tells whether a word b follows it. *)
Definition wordAt (P r:nat) (b:option N) : Prop := match b with
 | None => r=3
 | Some sv => r=1 /\ priceB P sv /\ ChSz P /\ residueB P sv=3 end.
(* The slot of a paid row, and what it means to read a slot from every front. *)
(* A slot ends in one unit: its gap, or a fee behind the marker of a
   six-gap. The unit has the size of a fee, and its residue tells whether
   an older word b follows. *)
(* A unit that has no word yet will be merged into one, and so it is large.
   A bare gap has another 64 X to pay for the crossing. A visit keeps
   these bounds (slot_next): they need no fact about the row. *)
Definition unitFloor P (b:option N) := match b with None=>(4000*(p4 P*p4 P))%Z | Some _=>p4 P end.
Definition unitOK P (g:N) b := (unitFloor P b<=Z.of_N g<=64*p4 (Pnx P))%Z /\ wordAt P (rN g) b.
Definition slotOK P (v:visit_slot.slot) :=
 let '(G,a,b):=v in match a with
 | None=>(unitFloor P b+64*p4 P+4<=Z.of_N G)%Z /\ unitOK P G b
 | Some y=>G=sixGap P /\ unitOK P y b end.
Lemma unit_low P b : (p4 P<=unitFloor P b)%Z.
Proof.
 destruct b;[exact (Z.le_refl _)|]. pose proof (four_pos P). cbn [unitFloor]. nia.
Qed.
(* A visit without a call keeps a slot readable. The price need not be paid:
   a last digit 3 and the bound AP suffice. *)
Theorem slot_next P x v : RegA P -> P mod 4=0 -> (0<=x<=AP P)%Z -> (x mod 4=3)%Z ->
 phaseR v<>3 -> slotOK P v -> slotOK P (nextSlot P x v).
Proof.
 intros R D X M N. pose proof (A_big _ (proj1 R)) as Big. pose proof (L_A P) as La. rewrite (AP_R P (proj1 R)) in X.
 pose proof (next_square P) as Sq. pose proof (p4_eq P) as E4.
 destruct v as [[G [g|]] b];cbn [slotOK nextSlot].
 - destruct b as [w|];[destruct (N eq_refl)|]. intros (_ & F & Dig). apply (rN_of _ 3) in Dig. cbn [unitFloor] in F. rewrite E4 in F.
   destruct (word_charges P) as (S3 & H & E & W). destruct (word_law P R D g x (frozenCost P) ltac:(lia) (conj F Dig) ltac:(split;[clear - S3 H E Big;lia|exact (W D)])) as (U & V).
   destruct (gain_law P R D x (proj1 X)) as (J & _ & C & Gd). specialize (C ltac:(lia)).
   split;[cbn [unitFloor];lia|]. split;[cbn [unitFloor];lia|]. split;[apply (rN_of _ 1);lia|].
   split;[unfold priceB;rewrite E4;exact U|exact (conj (proj1 (proj2 R)) V)].
 - intros (Wide & F & Dig). pose proof (unit_low P b). destruct (hold_law P R G x ltac:(lia) ltac:(lia)) as (H1 & H2).
   split;[reflexivity|]. split;[lia|]. replace (rN (hold P G x)) with (rN G);[exact Dig|]. symmetry. apply rN_of. rewrite H2. apply rN_of. reflexivity.
Qed.
Section Call.
Variables (d:ldat) (r:Z) (h:nat).
Local Notation P := (dP d).
Local Notation price i := (rowPrice d r i).
Hypotheses (Paid:row_prefix.rowPrefix d r (h+2)) (Call:price_charge_at.callable P (price (h+3))).
Local Opaque rowPrice.
(* The gap that comes back from a call after three paid visits is large, and its last digit is three. The price of the call itself need not be paid. *)
Lemma row_gap : (4096*(p4 P*p4 P)<=Z.of_N (keptAt d r h)<=32*p4 (Pnx P))%Z /\ rN (keptAt d r h)=3.
Proof.
 pose proof (proj1 Paid) as Pl. pose proof (root_last_turn.plain_size _ _ Pl) as R. unfold keptAt,feeAt,returnGap.
 assert (F:forall v,1<=v<h+3 -> earlyPrice P (price v)) by (intros v V;exact (paid_early d r (h+2) v Paid ltac:(lia))).
 destruct (F (S h) ltac:(lia)) as (B & U & Db). destruct (F (S (S h)) ltac:(lia)) as (C & Uc & _). assert (Dx:(price (h+3) mod 4=3)%Z) by exact (root_last_turn.plain_digit d r (h+3) ((h+3)/2) Pl (Nat.div_lt (h+3) 2 ltac:(lia) ltac:(lia))).
 destruct (token_line P _ (price (S (S h))) (price (h+3)) R (proj1 (proj2 Pl)) B U ltac:(lia) (row_order.price_nonneg d r (h+3) (proj1 Pl)) Call ltac:(lia)) as (V & M).
 pose proof (Z.square_nonneg (p4 P)). pose proof (train_step.big_price P ltac:(pose proof (proj1 (proj1 R));lia)).
 split;[lia|]. apply (rN_of _ 3). lia.
Qed.
(* The slot s visits after the call. *)
Theorem slot_any s : s<=3 -> (forall i,h+3<i<s+(h+4) -> (price i<=price_register.AP P)%Z) -> slotOK P (advanceFields d r (h+4) s (keptAt d r h,None,None)).
Proof.
 pose proof (proj1 Paid) as Pl. pose proof (root_last_turn.plain_size _ _ Pl) as R. pose proof (A_big _ (proj1 R)). pose proof (L_A P). pose proof (p4_eq P) as E4.
 intros S3 Pay. induction s as [|s IH].
 - destruct row_gap as (B & C). cbn [advanceFields slotOK]. unfold unitOK. cbn [unitFloor wordAt]. rewrite E4 in *. repeat split;[lia|lia|lia|exact C].
 - pose proof (root_last_turn.plain_digit d r (s+(h+4)) ((s+(h+4))/2) Pl (Nat.div_lt (s+(h+4)) 2 ltac:(lia) ltac:(lia))) as D.
   apply (slot_next P (price (s+(h+4))) _ R (proj1 (proj2 Pl)) (conj (row_order.price_nonneg d r _ (proj1 Pl)) (Pay (s+(h+4)) ltac:(lia))) D);[rewrite phase_inc by (cbn [phaseR];lia);cbn [phaseR];lia|].
   exact (IH ltac:(lia) (fun i I=>Pay i ltac:(lia))).
Qed.
End Call.
