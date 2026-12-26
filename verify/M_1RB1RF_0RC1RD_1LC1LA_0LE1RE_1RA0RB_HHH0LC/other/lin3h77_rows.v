From L3 Require lin3e39_inst lin3e41_tow lin3h36_four.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_four.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Open Scope Z_scope.
Lemma el4 ka w : dlam (e4 ka w)=lamT 2.
Proof. reflexivity. Qed.
Lemma ek4 ka w : dkap (e4 ka w)=kapT ka 2.
Proof. reflexivity. Qed.
