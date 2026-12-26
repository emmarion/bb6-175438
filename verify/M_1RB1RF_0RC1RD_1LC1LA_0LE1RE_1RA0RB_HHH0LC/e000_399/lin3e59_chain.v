From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e25_body lin3e51_wakef lin3e54_endl.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma Fin_fzB p r : Fin r -> Fin (fzB p r).
Proof. intro H. rewrite <- fzcellsW_eq. apply Fin_app. exact H. Qed.
