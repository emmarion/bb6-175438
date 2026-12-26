From L3 Require lin3e255_tick lin3e257_measured lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e255_tick.
Import ListNotations.
From L3 Require Import lin3e257_measured.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition middle ka w := d3K ka (ka+7) (ka+8) w.
Definition highD ka := d4K ka 0 0 0.
Definition twoD ka w w' := [lowD ka w;middle ka w'].
Lemma sizes_ok ka w w' : (3<=ka)%nat ->
 TowD (twoD ka w w'++[highD ka]).
Proof.
 intro K. split;[exact (root_ok _ _ _ _ K)|].
 split;[exact (ch23_K ka _ _ _ _ _ _ K)|exact (tow34_K ka _ _ _ _ _ _ K)].
Qed.
Local Opaque lin3e9_unit.KR lin3e27_law.CD lin3e16_child.FF lin3e27_merge.OGc lin3e27_merge.PEc lin3r13_psi.psi lin3e39_link.kapN lin3e27_geo.lamNext lin3e39_link.phiG lin3e39_link.EXG lin3e27_geo.vL lin3e34_tr.MRof.
