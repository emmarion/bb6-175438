(* The reading of one unit of a slot, and of the markers that a descent leaves. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require frozen_contact_table level_kind margin_range reading_table register_jump register_residue register_state row_after_cut
 row_ascent_walk rung_need size_costs strip_search train_step word_top word_older.
From L3 Require Import frozen_word margin_law row_visit strip_drop strip_visit token_balance visit_step.
Import ListNotations.

Local Open Scope nat_scope.

Module slot_unit.
Import reading_table margin_range visit_step.
Local Open Scope nat_scope.
Local Notation LpN := register_jump.LpN.
Local Opaque BQ.
Lemma six_val j : Z.of_N (sixGap j)=(6*Z.of_N (LpN j))%Z.
Proof. unfold sixGap. lia. Qed.
(* The gap after the last drop is followed by the six-gap marker
   at K. The size and final residue are independent of the price. *)
Local Notation endRes := margin_law.endRes.
(* The markers of a whole train whose first gap is t: n+2 of them, and the last one leaves the digit 2. *)
Lemma lean_shape K n t : length (row_ascent_walk.leanGs K n t)=n+2 /\ forall b,endRes b (row_ascent_walk.leanGs K n t)=2.
Proof.
 unfold row_ascent_walk.leanGs. split;[rewrite length_app,length_map,length_rev,length_seq;reflexivity|].
 intro b. rewrite (app_assoc _ [_] [_]:_ ++ [(t-2)%N;(6*register_jump.LpN K)%N]=_),margin_law.endRes_snoc. exact (margin_range.six_res K).
Qed.
Lemma lean_all (Q:N->Prop) K n t : (forall j,K<=j<=K+n -> Q (6*register_jump.LpN j)%N) -> Q (t-2)%N -> Forall Q (row_ascent_walk.leanGs K n t).
Proof.
 intros A T. unfold row_ascent_walk.leanGs. apply Forall_app. split;[|constructor;[exact T|constructor;[apply A;lia|constructor]]].
 rewrite Forall_map. apply Forall_rev,Forall_forall. intros i I. apply in_seq in I. apply A;lia.
Qed.
Section Read.
Variables (P K:nat) (x:Z).
Hypothesis KP : 1<=K<P.
Local Notation t := (Z.to_N (3*(token_balance.tollL P-x)+14)).
Definition tailGs : list N := row_ascent_walk.leanGs K (P-K-1) t.
Lemma tail_shape : length tailGs=P-K+1 /\ (forall b,endRes b tailGs=2).
Proof. destruct (lean_shape K (P-K-1) t) as (A & B). split;[unfold tailGs;lia|exact B]. Qed.
(* A register reads the markers that a descent leaves, if it has room for what the last one misses. *)
Lemma tail_ranged Q : P<=Q -> (x<=token_balance.tollL P)%Z -> (3*(token_balance.tollL P-x)+12<=64*register_size.p4 Q)%Z -> Forall (ranged Q) tailGs.
Proof. intros L X U. apply lean_all;[intros j J;exact (trail_broad.six_bound j Q ltac:(lia))|unfold ranged;lia]. Qed.
End Read.
End slot_unit.

Module slot_fit.
Import row_after_cut register_residue level_kind row_visit margin_range frozen_word register_state frozen_contact_table strip_search strip_gap.
Local Open Scope nat_scope.
Local Opaque BQ.
(* A direct fit differs between the fronts only in the top level used to
   compute the available space, and FE takes one cell more. *)
Local Notation topB := rung_need.topB.
Local Notation needB := rung_need.needB.
Local Notation room_side := strip_visit.room_side.
Local Notation F1 := train_step.F1.
Local Notation FE := train_step.FE.
Lemma direct_word (b:bool) P0 x P p g r w s :
  x<=1 -> 1<=w -> 128<=P -> Pnx P<=regSize P0 w -> 6<=p -> p+1<=Pnx P -> room_side b P p g r ->
  stands P0 x (if b then F1 else FE) w 0 s ->
  exists a, StepM s (fun t=>fzB p ([S0]^^(N.to_nat g) *> t)) (frozen_word.fzcl p+N.to_nat g+6) a /\
    stands P0 x F1 (w+p+if b then 2 else 3) r a.
Proof.
  intros X W1 L PQ Pf Pp (Gp & Gr) H. assert (Gb:(needB b p<=g)%N) by (clear - Gp;unfold ranged in Gp;lia). set (A:=regSize P0 w) in *. pose proof (register_size.compare_p4 _ _ PQ) as Top.
  set (t:=if b then FromEven else FromE). set (u:=train_size t p). assert (Uf:6<=S u<=A /\ (u=p-1 \/ u=p)) by (unfold u,t;destruct b;cbn [train_size];lia).
  pose proof (register_size.LpN_Z u) as E. pose proof (register_size.compare_p4 _ _ (proj1 (proj1 Uf)):(4096<=p4 (S u))%Z). pose proof (register_size.compare_p4 _ _ (proj2 (proj1 Uf))).
  assert (Cg:frozen_word.charge p u g) by (split;[lia|split;[lia|unfold u,t;destruct b;exact Gb]]).
  assert (En:needB b p=frozen_word.wakeNeed u p) by (unfold u,t;destruct b;reflexivity). rewrite En in Gp,Gr.
  destruct (word_older.word_front t P0 x w 0 p g s X W1 ltac:(fold A;unfold Pnx in PQ;lia) ltac:(lia) ltac:(fold u A;lia)
    ltac:(fold u A;lia) Cg (ranged_up _ _ _ (Nat.le_trans _ _ _ PQ (size_up P0 P0 w (w+p) (le_n _) (Nat.le_add_r _ _))) Gp)
    ltac:(clear;unfold bokP,t;destruct b;cbn [accepts];lia) ltac:(unfold t;destruct b;exact H)) as (a & E1 & M).
  exists a. split;[exact E1|]. fold u in M. rewrite Gr in M. unfold t in M. destruct b;exact M.
Qed.

(* What a fee g keeps behind a short word and its blanks: both heads leave g-12-E less 8 L at the top of the word, where E is what the child brings.
   So a fee that pays at the longest word pays every word of this stop, and the gap behind it keeps the last digit of the fee. *)
Local Open Scope Z_scope.
Lemma paid_side b P q n T g : let p:=(q+n+2)%nat in (p<=2*P+2)%nat -> 0<=shortE n T -> Z.of_N g<=64*p4 (Pnx P) ->
 18+shortE n T+8*Z.of_N (register_jump.LpN (2*P+2))<=Z.of_N g -> room_side b P p (Z.to_N (Z.of_N g-4-shortCost q n T)) (rN g).
Proof.
 intros p Top E0 U Pay. pose proof (cost_sum b q n T) as Sum. cbv zeta in Sum. fold p in Sum.
 pose proof (word_top.LpN_mono (topB b p) (2*P+2) ltac:(unfold topB;destruct b;lia)) as Le. pose proof (strip_merge.even_mod n T) as Ev.
 pose proof (N2Z.is_nonneg (needB b p)) as B0. clear - Sum Le Ev E0 U Pay B0. unfold strip_visit.room_side,ranged.
 assert (Rest:Z.of_N (Z.to_N (Z.of_N g-4-shortCost q n T)-needB b p)=Z.of_N g-12-shortE n T-8*Z.of_N (register_jump.LpN (topB b p))) by lia.
 split;[lia|]. unfold rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Rest. change (Z.of_N 4) with 4. lia.
Qed.
End slot_fit.
