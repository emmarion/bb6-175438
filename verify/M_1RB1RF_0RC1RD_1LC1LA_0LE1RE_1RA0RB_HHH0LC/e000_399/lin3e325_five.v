From L3 Require lin3e221_start lin3e308_five lin3e324_schedule lin3e325_depth.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e308_five lin3e325_depth lin3e324_schedule lin3e221_start.
Local Open Scope Z_scope.
From Coq Require Import String.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e323_base.RootInv lin3e137_cnt.cntA.
Lemma split5 : PartialReady 1 count5 3 8 prefix5 201.
Proof.
 destruct (schedule 201 ltac:(lia)) as [P B].
 destruct (space5 201 (le_n 201)) as [U F].
 destruct five_first_miss as (A & T & _ & M).
 exact (conj P (conj U (conj F (conj (conj (proj1 A) (conj T M)) B)))).
Qed.
