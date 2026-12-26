From L3 Require lin3e20_zone lin3e257_measured lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation PL := lin3e38_lvl.PL.
Lemma root_size k w : dP (lin3e257_measured.lowD k w)=Pnx (PK k).
Proof. reflexivity. Qed.
Lemma root_sizeL k w : dP (lin3e257_measured.lowD k w)=PL k 1.
Proof. reflexivity. Qed.
Lemma root_lam k w : dlam (lin3e257_measured.lowD k w)=lamT 0.
Proof. reflexivity. Qed.
Lemma root_kap k w : dkap (lin3e257_measured.lowD k w)=kapT k 0.
Proof. reflexivity. Qed.
