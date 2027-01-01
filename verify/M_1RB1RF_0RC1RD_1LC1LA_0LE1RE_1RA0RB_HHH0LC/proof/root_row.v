(* The root is an ordinary row: its balances, the visits that its prefix pays, and the requests that it passes on. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require child_height merge_fee register_state root_date_index root_free root_turn row_order row_prefix row_turns size_costs size_level
 slot_edge visit_leave.
From L3 Require Import child_enter root_amount row_table row_visit token_balance visit_step.
Import ListNotations.
Import row_turns row_order register_state row_table visit_step row_prefix merge_fee row_ascent visit_leave root_free pair_place root_date_index
 root_amount row_visit size_level child_height.
Local Open Scope Z_scope.
Section Bridge.
Variables (e:ldat) (r:Z) (U:nat).
Hypothesis R : rowPrefix e r U.
Local Notation P := (dP e).
Theorem rect_pair i : (S (S i)<=U)%nat ->
 let x:=rowPrice e r (S (S i)) in let g:=train_cost P (rowPrice e r i) (rowPrice e r (S i)) in
 3<=hitValue P x (Z.of_N g) /\ 4*hitValue P x (Z.of_N g)<=p4 (2*S P+2).
Proof.
 intros Bound x g. destruct (slot_edge.row_value e r i 1 1 (shorter _ _ _ (S i) R ltac:(lia)) ltac:(lia)) as (L & H).
 - pose proof (row_table.row_cap e). pose proof (proj2 (proj2 (shorter _ _ _ _ R Bound))). unfold price_charge_at.chargeAt. lia.
 - split;[exact L|unfold g,x;lia].
Qed.
(* The bounds at the call of a paid row, for the fee that the two visits before it leave. *)
Lemma paid_value h : (h+3<=U)%nat ->
 3<=hitValue P (rowPrice e r (h+3)) (Z.of_N (feeAt e r h)) /\ 4*hitValue P (rowPrice e r (h+3)) (Z.of_N (feeAt e r h))<=p4 (2*S P+2).
Proof. intro H. replace (h+3)%nat with (S (S (S h))) by lia. exact (rect_pair (S h) ltac:(lia)). Qed.
Local Open Scope nat_scope.
(* From every amount from 4^(C+4) on the next row gets a seed. *)
Lemma sent_seed h v : let C:=Pnx P in
 h+3<=U -> (64*p4 (S C)<=Z.of_nat (v+2))%Z -> seeds C v (sentAt e r h (N.of_nat v)).
Proof.
 intros C HU V. destruct (paid_value h HU) as (V0 & V1).
 exact (seed_law P (rowPrice e r (h+3)) (feeAt e r h) _ _ v (root_last_turn.plain_size _ _ (proj1 R)) (price_cap e r h (shorter _ _ _ h R ltac:(lia)))
  (price_cap e r (S h) (shorter _ _ _ (S h) R ltac:(lia))) ltac:(lia) V).
Qed.
(* The row has made its call over the end at the even date h, and the amount v returns. Four more visits start
   the next row, whatever the amount came from. *)
Theorem birth h v : let C:=Pnx P in h mod 2=0 -> S h+3<=U -> (64*p4 (S C)<=Z.of_nat (v+2))%Z ->
 exists u,seeds C v u /\ climbs P (rowIn e r) (S h) 4 (rowAt e r (S h) (N.of_nat v,None,None) []) (rowAt e r (S h+4) (keptAt e r (S h),None,None) (singleton C u)).
Proof.
 intros C Even HU V. pose proof (root_last_turn.plain_size _ _ (proj1 R)) as Reg. pose proof (sent_seed (S h) v HU V) as Seed. exists (sentAt e r (S h) (N.of_nat v)). split;[exact Seed|].
 assert (Odd:S h mod 2=1) by (pose proof (Nat.div_mod h 2 ltac:(lia));symmetry;apply (Nat.mod_unique _ _ (h/2));lia).
 pose proof (four_pos C) as Pos. pose proof (register_size.compare_p4 (2*P+7) (S C) ltac:(unfold C,Pnx;lia)). pose proof (four_pos (S C)).
 apply (slot_edge.route_four e r (S h) _ [] _ Odd (slot_edge.paid_call _ _ _ _ R HU) (wide_roomy P v Reg ltac:(lia))).
 exact (rise_top C _ ltac:(unfold C,Pnx;lia) (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Pos) (proj1 (proj1 Seed)))).
Qed.
End Bridge.
Lemma sent_floor e r : rowPrefix e r 11 -> 0<dkap e -> 9*Z.of_nat (row_visit.Pnx (dP e))+111<=rowSend e r 0.
Proof.
 intros R C. rewrite (slot_edge.send_exact e r 0 R). pose proof (proj1 (proj1 R)) as V.
 apply visit_threshold.link_floor;[exact (root_last_turn.plain_size _ _ (proj1 R))|pose proof (proj1 (proj2 (proj1 V)));lia|exact C|exact (price_nonneg e r _ V)].
Qed.
Local Open Scope nat_scope.
(* The balances of the root are the values of an ordinary row, from the
   opening on. *)
Section R.
Variables (o:bool) (k:nat).
Hypothesis K : 3<=k.
Local Notation d := (root k).
Local Notation r := (before o k).
Local Notation now := (atDateO o k).
Lemma clock q : rowIn d r q=now q.
Proof.
 induction q as [|q IH].
 - unfold atDateO,indexO,countO. rewrite !Nat.add_0_r. reflexivity.
 - rewrite (date_step o k q K),<-IH. reflexivity.
Qed.
End R.
(* The machine as the root sees it, as long as its budget lasts: it takes every turn, and it passes on every request
   that the word behind the rows can answer. *)
Theorem root_serves o m u : let k:=S m+2 in (forall j,j<u -> root_shift.budgetO o m j) ->
 serves (upperP k) (rowIn (root k) (before o k)) u (freeAtO o m).
Proof.
 intros k Budget. assert (K:3<=k) by (unfold k;lia). split.
 - intros j X c Y J Start Up. rewrite clock in Up by exact K.
   destruct (root_turn.shift_first o m X j c Y Start Up) as (mid & Out & Site).
   destruct (root_turn.shift_on o m j Y mid (Budget j J) Site) as (dst & Move & Next). exists dst. exact (conj (progress_trans _ _ _ _ Out Move) Next).
 - intros R D Ans j z J next c Ask Free. rewrite clock in Ask by exact K.
   exact (root_turn.visit_exit o m j z R c _ next _ (Budget j J) (Ask R) Free Ans).
Qed.
Local Notation z3 := child_height.z3.
Local Notation finalSize := visit_leave.finalSize.
(* Row 0 is the first row above the root, so row j has size PL k (2+j).
   A walk from height e above it exits at farX. *)
Local Notation rowP k j := (size_costs.PL k (2+j)).
Definition exitOf (k J E:nat) : nat := 3+z3 (S (rowP k J)) (E-2).
Definition touchOf (k J E:nat) : nat := finalSize (PEof (rowP k J)) (E-1).
Fixpoint farE (k e J:nat) : nat :=
 match J with 0 => e | S i => touchOf k i (exitOf k i (farE k e i)) end.
Definition farX (k e J:nat) : nat := exitOf k J (farE k e J).
Lemma row_floor k J : Pnx (upperP k)<=rowP k J.
Proof.
 induction J as [|J IH];[apply le_n|].
 change (rowP k (S J)) with (Pnx (rowP k J)). unfold Pnx in *. lia.
Qed.
(* Heights alternate between entry and exit. A whole row adds
   one more to the height than to the price. *)
Lemma farE_balance k e J : 2<=e ->
 e<=farE k e J /\ farE k e J+Pnx (upperP k)=e+rowP k J+J /\
 farX k e J=farE k e J+rowP k J+4 /\ farE k e (S J)=farE k e J+3*rowP k J+9.
Proof.
 intro H. induction J as [|J IH].
 - unfold farX. cbn [farE]. unfold touchOf,exitOf,finalSize,z3,PEof.
   change (rowP k 0) with (Pnx (upperP k)). lia.
 - change (farE k e (S (S J))) with (touchOf k (S J) (exitOf k (S J) (farE k e (S J)))).
   unfold farX,touchOf,exitOf,finalSize,z3,PEof.
   change (rowP k (S J)) with (Pnx (rowP k J)). unfold Pnx in *. lia.
Qed.
