From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e82_word lin3e98_frz0 lin3e107_cfold.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_train lin3e213_contact lin3e240_guard lin3e240_finish lin3e240_pass lin3e136_d1 lin3e197_span lin3e242_limit lin3e82_tok lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition credit4 q p D B :=
 let e:=finalSize q p in
 (Z.of_nat (B+length (fzBL p (Nfz p)))+ending4 q p (value q D)
   +p4 (S e)-4*Z.of_nat e-4)%Z.
Definition rest4 q p D g :=
 gdead (finalSize q p) (ending4 q p (value q D)-Z.of_nat (g-Nfz p)).
Definition exit4 e l y b r :=
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r).
Lemma finish4 q p D B g l tail c :
 let e:=finalSize q p in let I:=value q D in
 scales4 q p -> within4 q I -> (32*p4 e<=Z.of_nat g)%Z ->
 left4 q p D B (Nfz p) l ([S0]^^(g-Nfz p) *> tail) c ->
 exists y b, (Z.of_nat y=credit4 q p D B /\ p4 e<=Z.of_nat y)%Z /\
 (Z.of_nat b=rest4 q p D g /\ 16*p4 e<=Z.of_nat b)%Z /\
 c -[tm]->+ exit4 e l y b tail.
Proof.
 intros e I H M G (W & V & m & R & A & ->).
 destruct (far4 _ _ _ _ H M G) as ((_ & Gap) & Paid).
 pose proof (proj1 (ending_bounds _ _ _ H M)) as F.
 fold e in Gap,Paid,F.
 set (x:=N.to_nat V+(g-Nfz p)).
 set (J:=(ending4 q p I-Z.of_nat (g-Nfz p))%Z).
 assert (Q:5<=e) by (unfold e,finalSize;destruct H;lia).
 assert (T:Rep (K1,[0],e,J) W (N.of_nat x)).
 { destruct R as (X & L & B0 & U).
   split;[exact X|]. split;[exact L|]. split;[reflexivity|].
   change (Eh [0%nat] W=(16*trainValue4 q p I+16-Z.of_nat (Nfz p-Nfz p)+Z.of_N V)%Z) in U.
   unfold J,x,ending4. lia. }
 pose proof (p4_lin e Q) as P. rewrite <-p4_eq in P.
 fold J in Paid.
 destruct (death_1 0 e J W (N.of_nat x) ltac:(lia) T
   ltac:(unfold J,x;lia) ltac:(unfold x;lia) ltac:(lia) l m tail) as (y & Run & Y).
 exists y,(Z.to_nat (gdead e J)).
 split.
 - change (m+cl K1 [0] W+N.to_nat V=B+length (fzBL p (Nfz p))) in A.
   unfold credit4. fold e I. unfold J,x in Y. rewrite fourS in Y |- *. lia.
 - split.
   + unfold rest4. fold e I J. lia.
   + rewrite Nat2N.id in Run. unfold x in Run. rewrite zsplit in Run.
     replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in Run by lia. exact Run.
Qed.
