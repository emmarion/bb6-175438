From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e262_seed.
Import ListNotations.
From L3 Require Import lin3e277_rows lin3e273_local lin3e393_column lin3e392_tune.
Local Open Scope nat_scope.
Lemma end_payment cl P h c a b l M t u x i j k r v :
 let d:=mkLd cl P h c a b l M t u x 0 0 0 in
 let d':=mkLd cl P h c a b l M t u x i j k in
 last_test d r v -> payable d' r v -> end_run d r v.
Proof.
 intros d d' S0 B rs G g f s <- D H F.
 exact (last_stop d' r rs G g f D H F B S0).
Qed.
Theorem tuned_stop ka w r v :
 last_test (highD ka) r v -> payable (tuned ka w) r v -> end_run (highD ka) r v.
Proof. apply end_payment. Qed.
