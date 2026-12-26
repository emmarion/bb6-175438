From L3 Require lin3e20_zone lin3e213_train lin3e214_end lin3e216_room lin3e230_cost lin3e288_reserve lin3e41_tow lin3e42_fast lin3e570_lift lin3e626_kind lin3e630_loss lin3e631_shape lin3e93_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e626_kind lin3e20_zone lin3e41_tow lin3e42_fast lin3e631_shape lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_lift lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque evenReady.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e570_row.rowIn emptySlots.
From L3 Require Import lin3e630_loss lin3e213_train lin3e214_end lin3e216_room lin3e288_reserve lin3e230_cost lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque thirdGap save.
Definition earlyCredit P y :=
 (4096*p4 (P+P)<=Z.of_nat y /\ 2*Z.of_nat y<=p4 (S (Pnx P)))%Z.
Lemma short_credit P y a b :
 RegA P -> earlyCredit P y ->
 (0<=a /\ 4*a<=4^Z.of_nat P)%Z -> (0<=b /\ 4*b<=4^Z.of_nat P)%Z ->
 let G:=thirdGap P (save P (N.of_nat y) a b) in
 (0<=G /\ 2*G<p4 (S (Pnx P)))%Z.
Proof.
 intros R [L U] [A B] [C D] G.
 pose proof (four_pos (P+P)).
 pose proof (strict_loss P (N.of_nat y) a b R ltac:(lia) A B C D). unfold G. lia.
Qed.
Lemma early_return P s p y :
 let q:=PEof P in
 2<=p -> evenWidth s p q+6<=S (Pnx P) -> payBand p q y -> earlyCredit P y.
Proof.
 intros q H M [L U].
 assert (B:p+q+7<=S (Pnx P)) by (unfold evenWidth in M;destruct s;lia).
 pose proof (compare_p4 (6+(P+P)) (p+q) ltac:(unfold q,PEof;lia)) as A.
 pose proof (compare_p4 (7+(p+q)) (S (Pnx P)) ltac:(lia)) as D.
 rewrite p4plus in A,D. change (p4 6) with 4096%Z in A. change (p4 7) with 16384%Z in D.
 unfold earlyCredit. lia.
Qed.
Definition readyChild d r s p b z :=
 widthBudget s p (S (Pnx (dP d))) b /\
 exists y,earlyCredit (dP d) y /\ emptySlots d r 1 (N.of_nat y) z [].
