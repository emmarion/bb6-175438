From L3 Require lin3e257_gate lin3e34_tr lin3e39_inst lin3e41_fin lin3e41_tow lin3e514_deficit lin3e525_tick lin3e530_ledger lin3e550_gain lin3e552_max lin3e554_guard lin3e554_source lin3e555_age.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow lin3e525_tick lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e41_fin lin3e514_deficit lin3e552_max.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source lin3e554_guard.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e34_tr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
From L3 Require Import lin3e552_max lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e554_guard.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque upperValue ageBase.
Local Transparent upperValue ageBase lastPaid.
Lemma upper_paid k u i j l :
 lastPaid (upstairs k) (ageBase k u) (upperList k u)=upperValue k u (u/2) /\
 outR (d3K k i j l) (ageBase k u) (length (upperList k u))=upperValue k u (u/2).
Proof.
 unfold ageBase,upperList,upperValue.
 split.
 - apply (last_ledger lam3 (kap3K k) (initialUpper k) (proj1 high_scale)).
   pose proof (Nat.Div0.mul_div_le u 2);lia.
 - rewrite (out_eq k (d3K k i j l) (initialUpper k) u _ (eq_sym lam3_T)
      (eq_sym (kap3K_T k))).
   unfold ledger. rewrite map_length,seq_length. reflexivity.
Qed.
Definition paidLedger d r z :=
 z<>[] /\ forall rs G a b t,
 z=lvOf (dP d) (rs,G,a,b)::t ->
 lastPaid (dP d) r rs=outR d r (length rs).
