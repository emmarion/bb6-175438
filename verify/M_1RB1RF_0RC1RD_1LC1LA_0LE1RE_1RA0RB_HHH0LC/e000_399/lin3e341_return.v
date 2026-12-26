From L3 Require lin3e257_measured lin3e288_profile lin3e313_peel lin3e317_one lin3e317_prefix lin3e319_cut.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e257_measured lin3e313_peel lin3e317_one lin3e317_prefix lin3e288_profile.
From Coq Require Import String.
From L3 Require Import lin3e319_cut.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma one_cash D z Q r : cash 1 D z Q r=next_cash (D 0) z Q r.
Proof. reflexivity. Qed.
Lemma one_reset D z Q r : last_reset 0 D z Q r=carry_top (D 0) z Q r.
Proof. reflexivity. Qed.
Lemma std_low : standard 5 3 3 0 0=lowD 5 3.
Proof. reflexivity. Qed.
Lemma std_mid : standard 5 3 3 0 1=row5.
Proof. reflexivity. Qed.
Local Opaque lin3e283_scheme.rows_at lin3e137_cnt.cntA lin3e316_turn.changed lin3e316_place.place_guard lin3e283_live.DatedInv.
