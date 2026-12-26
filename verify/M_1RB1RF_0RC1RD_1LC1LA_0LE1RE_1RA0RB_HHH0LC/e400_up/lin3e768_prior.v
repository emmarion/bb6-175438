From L3 Require lin3e230_cost lin3e288_class lin3e288_reserve lin3e41_tow lin3e42_fast lin3e525_tick lin3e549_fee lin3e565_seed lin3e565_tail lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e577_block lin3e630_odd lin3e729_caller.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e42_fast lin3e570_row lin3e570_slots lin3e525_tick lin3e630_odd lin3e288_reserve lin3e230_cost lin3e288_class lin3e565_seed lin3e570_block lin3e565_tail lin3e566_core lin3e729_caller lin3e549_fee lin3e566_stream lin3e577_block.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e634_seed.next_input.
From L3 Require Import lin3e577_block lin3e549_fee lin3e566_stream lin3e566_core lin3e570_slots lin3e630_odd.
Local Open Scope nat_scope.
Local Opaque rowPrice rowGap sentAt feeAt.
Definition threePaid d r h :=
 forall u,localDate (S h)<=u<localDate (S h)+3 -> rowFund d r u.
Lemma extend_ready d r h :
 let u:=localDate (S h) in
 RegA (dP d) -> widePaid d r h -> threePaid d r h ->
 (0<=rowPrice d r (u+3))%Z ->
 rowReady d r h /\ (0<=thirdGap (dP d) (savedAt d r u (rowGap d r h)))%Z.
Proof.
 intros u R A F X. pose proof (wide_lv _ _ _ A) as D.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (wide_rich _ _ _ R A) as G.
 unfold threePaid in F. fold u in F.
 pose proof (proj1 (price_bounds _ _ _ (F u ltac:(lia)))) as P0.
 pose proof (price_bounds _ _ _ (F (S u) ltac:(lia))) as P1.
 pose proof (proj1 (price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (wide_prices _ _ _ A)|].
   rewrite <-step_core by exact L. split;[|exact G].
   destruct (row_diagonal d r (S h) L) as (B & C & E & H).
   unfold payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H.
   exact (conj P0 (conj P1 (conj P2 X))).
 - unfold savedAt. apply rich_gap;[exact R|exact G|exact P0|].
   pose proof (max_width _ D). lia.
Qed.
Lemma date_three h : thirdDate h=localDate (S h).
Proof. unfold thirdDate,localDate. lia. Qed.
Lemma phase_three d r y :
 let h:=thirdLength y in let u:=thirdDate h in
 y=u+3 ->
 returnFields d r y=((u+3)/2,sixGap (dP d),Some (feeAt d r u),Some (savedAt d r u (rowGap d r h))).
Proof.
 intros h u H. unfold returnFields. cbv zeta. fold h u.
 replace (y-u) with 3 by lia. apply odd_slots.
 unfold u,thirdDate. rewrite Nat.add_mod by lia.
 replace (4*h) with (2*h*2) by lia. rewrite Nat.mod_mul by lia. reflexivity.
Qed.
