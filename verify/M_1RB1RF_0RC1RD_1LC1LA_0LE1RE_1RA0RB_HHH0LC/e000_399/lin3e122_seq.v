From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e84_seq lin3e72_join lin3e96_ind lin3e101_hand lin3e112_cls lin3e122_dig lin3e122_lev.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem eb4_seq m Fb1 : Nat.even m = false ->
  let q := qE m in let D := 4 * 4 ^ Z.of_nat q in let T := LamL m Fb1 - D - 3 * Z.of_nat q - 3 in
  LandOK q (LamL m Fb1) /\ LandDig q true (LamL m Fb1) /\ TL q true (LamL m Fb1) = T /\
  26 * D <= 100 * T /\ 100 * T <= 31 * D /\ T mod 4 = 0 /\
  Z.divide (4 ^ Z.of_nat (S m + 6)) (15 * (T / 4) + 940 * 4 ^ Z.of_nat (S (S m)) + 74) /\ DigOK q (T / 4).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  pose proof (land_even (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em)) as H.
  cbv zeta in H. destruct H as (_ & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  cbv zeta. split; [exact H9|]. split; [exact H8|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5|]. split; [exact H6|exact H7].
Qed.
Corollary eb4 m Fb1 : Nat.even m = false -> LandOK (qE m) (LamL m Fb1).
Proof. intro Em. exact (proj1 (eb4_seq m Fb1 Em)). Qed.
