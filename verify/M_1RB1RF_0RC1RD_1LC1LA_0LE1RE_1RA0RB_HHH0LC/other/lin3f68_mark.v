From L3 Require lin3e41_tow lin3e573_order lin3e653_find lin3e659_bound lin3e9_unit.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e653_find.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT lin3e566_law.thirdBase lin3e227_upper.tollL.
From L3 Require Import lin3e659_bound lin3e573_order lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K.
Lemma marker_pos d r u : (0<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> (0<wideMarker d r u)%nat.
Proof.
 intros U V. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|w];[exfalso|lia].
 destruct E as [E|E];[lia|]. apply Z.leb_gt in E. lia.
Qed.
