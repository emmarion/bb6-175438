From L3 Require lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Lemma rect_ext e W x x' U K : rowRect e W x U K -> (forall u, u<=U -> x u=x' u) -> rowRect e W x' U K.
Proof.
 intros (A & B & C & D & E & F & G) H. refine (conj A (conj B (conj C (conj D (conj E (conj _ G)))))).
 intros u Hu. rewrite <-(H u Hu). exact (F u Hu).
Qed.
