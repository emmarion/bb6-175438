From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e257_measured lin3e283_test lin3e374_dates.
Import ListNotations.
From L3 Require Import lin3e390_span lin3e27_geo lin3e38_k2 lin3e313_peel lin3e434_base lin3e420_clock lin3e436_bill lin3e435_exact lin3e440_price.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma due_input796 :
 vL (dlam (lowD 6 3)) (dkap (lowD 6 3)) (remB 6 false 24 796) = input_weight 6 6740 1683.
Proof. unfold input_weight,remB. reflexivity. Qed.
Local Opaque input_weight remB.
Lemma due799 :
 due_here (lowD 6 3) fourMode 799 (remB 6 false 24 799).
Proof.
 pose proof (paid_root 6 false 24 796 fourMode 3 23 3 ltac:(lia) ltac:(lia) space796) as F.
 unfold feedB in F.
 rewrite due_input796 in F. exact (F (proj2 prices796)).
Qed.
Lemma no_append799 d e r top :
 ~canPay [d] e fourMode 799 r top.
Proof.
 intros [_ H]. destruct H as [X _]. discriminate X.
Qed.
Local Transparent remB input_weight.
Lemma input796 :
 vL lam2 (kap2K 6) (remB 6 false 24 796) = input_weight 6 6740 1683.
Proof. unfold input_weight,remB. reflexivity. Qed.
Local Opaque remB input_weight.
Lemma test796 : exact_prices 6 false 24 796 0 fourMode 3.
Proof.
 unfold exact_prices. rewrite input796. exact (proj1 prices796).
Qed.
