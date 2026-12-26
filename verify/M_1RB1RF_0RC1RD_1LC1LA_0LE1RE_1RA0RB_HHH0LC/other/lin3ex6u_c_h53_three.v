From L3 Require lin3e221_loop lin3e41_fin lin3e41_tow lin3h12_route lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3h12_route lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation amF ka := (fun u:nat=>@lin3h22_values.amountAt true ka u).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation ka9 := (level 5).
Local Notation am0 := (@lin3h22_values.amountAt true ka9 0).
Local Notation up9 := (dP (e2 ka9)).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Lemma rect_ext e W x x' U K : rowRect e W x U K -> (forall u, u<=U -> x u=x' u) -> rowRect e W x' U K.
Proof.
 intros (A & B & C & D & E & F & G) H. refine (conj A (conj B (conj C (conj D (conj E (conj _ G)))))).
 intros u Hu. rewrite <-(H u Hu). exact (F u Hu).
Qed.
