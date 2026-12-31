(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e270_to_e615_leaf e39_to_w48_pow e415_to_e415_join
 e595_to_e595_mass.
Unset Lia Cache. Unset Nia Cache.

Module lin3h42_mass.
(* At the first two blocks the prefix gives exactly the two payments
   needed for the ordinary row law. These fix the child's opening mass. *)
Import lin3e41_tow lin3e566_stream lin3e566_weight.
Local Open Scope Z_scope.
Lemma clock_mass e W r U :
 lin3x17_row.rowPrefix e W r U -> (12<=U)%nat ->
 lin3e27_geo.vL (lin3e27_geo.lamNext (dlam e)) (lin3e39_inst.kapLv (dlam e) (dkap e) (dP e)) (rowSend e r 0)=
 childWeight (dP e) (dlam e) W.
Proof.
 intros HR HU. assert (Ready:rowReady e r 0).
 { apply lin3e583_block.route_ready;[exact (proj1 (proj2 HR))| |];
   apply (lin3ex6u_c_h50_bridge.rect_paid e W r U HR);lia. }
 rewrite <-(lin3ex6u_c_h50_bridge.base_mass e W r U HR). exact (start_mass _ _ Ready).
Qed.
End lin3h42_mass.
