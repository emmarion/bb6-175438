From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e35_cst.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e108_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma UKg_lo K : (1 <= K)%nat -> 8 * Z.of_N (LpN K) - 5 * Z.of_nat K - 2 <= UKg K.
Proof. intro HK. rewrite (UKg_gen K HK). pose proof (kap_kapG K) as E. pose proof (kapG_le 3 K) as H. lia. Qed.
