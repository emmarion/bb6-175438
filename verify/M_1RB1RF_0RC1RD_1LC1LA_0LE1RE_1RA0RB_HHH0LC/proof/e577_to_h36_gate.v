(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e224_to_e483_uniform e232_to_e493_land e239_to_e506_start e272_to_e501_sheet e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk
 e39_to_w08_pow.
From L3 Require lin3e558_action.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e577_tick.
Import lin3e30_carry lin3e34_tr lin3e41_tow lin3e257_div lin3e230_cost lin3e273_local.
Local Open Scope Z_scope.
Definition carries d u g gf :=
 let P:=dP d in
 lin3e273_local.landing d u g /\ 0<=thirdGap P gf /\
 2<=token P u g /\ B0of P (dM d)<=token P u g-2.
Definition goesUp P r z w := forall X, AscV P X r z (Z.to_N X) w.
End lin3e577_tick.

Module lin3e577_action.
Import lin3e257_gate lin3e558_action lin3e577_tick.
Local Open Scope nat_scope.
Definition wideAt P r a p z b e w :=
 actionAt P r a p z b e w \/ (a=b /\ p=e /\ goesUp P r z w).
Lemma widen d x g gf : enough d x g gf -> carries d x g gf.
Proof.
 intros ((B & A & W) & C). split;[|exact C].
 split;[exact B|]. split;[exact A|]. unfold lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
End lin3e577_action.

Module lin3h36_gate.
Import Znumtheory Zpow_facts lin3e41_tow lin3e526_scan lin3e558_action lin3e525_tick.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition fullGate (d:ldat) (r:Z) (rs:list Z) (g gf:N) : Prop :=
 scanned d r rs /\ (4100<=g)%N /\ lin3e577_tick.carries d (lastPaid (dP d) r rs) g gf.
Lemma full_wide d r rs g gf : fullRow d r rs g gf -> fullGate d r rs g gf.
Proof. intros (S0 & H & E). exact (conj S0 (conj H (lin3e577_action.widen _ _ _ _ E))). Qed.
End lin3h36_gate.
