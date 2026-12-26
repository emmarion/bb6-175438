From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_up lin3e257_budget lin3e257_forget.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma marker_brief s : markers (brief s)=length (rsOf s).
Proof. destruct s as [[[rs G] a] b]. reflexivity. Qed.
Local Opaque betweenD.
