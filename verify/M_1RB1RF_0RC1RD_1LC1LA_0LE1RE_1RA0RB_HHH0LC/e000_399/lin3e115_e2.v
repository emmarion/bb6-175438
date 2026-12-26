From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e36_resK lin3e83_law lin3e89_climb.
From Coq Require Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section E2.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P := (PK ka).
Let HP : (1 <= P)%nat. Proof. unfold PK. lia. Qed.
Lemma tok1_ge a : (a + 2 <= nn)%nat -> (6 <= Z.to_N (tok1 ka (i0K ka + a)))%N.
Proof. intro Ha. destruct (arr_vals ka nn a Hk Hfit Ha) as (sf & nf & _ & _ & _ & _ & Et). lia. Qed.
End E2.
