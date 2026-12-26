From L3 Require lin3e41_tow lin3e525_tick lin3e526_scan lin3e558_action lin3e577_action lin3e577_tick.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e526_scan lin3e558_action lin3e525_tick.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition fullGate (d:ldat) (r:Z) (rs:list Z) (g gf:N) : Prop :=
 scanned d r rs /\ (4100<=g)%N /\ lin3e577_tick.carries d (lastPaid (dP d) r rs) g gf.
Lemma full_wide d r rs g gf : fullRow d r rs g gf -> fullGate d r rs g gf.
Proof. intros (S0 & H & E). exact (conj S0 (conj H (lin3e577_action.widen _ _ _ _ E))). Qed.
