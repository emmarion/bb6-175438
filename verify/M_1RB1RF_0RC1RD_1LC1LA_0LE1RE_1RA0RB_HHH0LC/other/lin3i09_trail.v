From L3 Require lin3e20_zone lin3e257_measured lin3e35_kap lin3e38_lvl lin3e39_inst lin3e41_tow lin3e504_hist lin3e669_origin lin3e695_base lin3e725_tag lin3e735_plain lin3h95_scale lin3h97_row.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e257_measured lin3e504_hist lin3e669_origin.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e695_base lin3e39_inst.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e35_kap lin3e38_lvl lin3e39_inst lin3e669_origin lin3e725_tag lin3e695_base.
Local Open Scope nat_scope.
Local Transparent lin3e659_bound.wideMarker.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e699_guard.lastTurn lin3e137_cnt.cntA P0K.
Theorem root_row_ok k u0 :
 7<=k -> 2*(8*k+64)<=u0 -> lin3h97_row.rowOK (lowD k 3) (lin3e504_hist.due k 0) u0.
Proof.
 intros K U. destruct (bottom_ready k K) as [V A].
 assert (Pl:plainRow (lowD k 3) (lin3e504_hist.due k 0)).
 { split;[exact V|]. split.
   - change (dP (lowD k 3)) with (Pnx (PK k)). apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold Pnx. lia.
   - intro x. change (dlam (lowD k 3)) with (lamT 0). change (dkap (lowD k 3)) with (kapT k 0).
     exact (lin3e735_plain.tier_residue k 0 K x). }
 destruct (lin3h95_scale.root_lean (lowD k 3) (lin3e504_hist.due k 0) k u0 K eq_refl eq_refl eq_refl Pl A U)
   as (_ & Pa & Mi & Le).
 split;[|split;[exact (root_lined k K)|exact (conj Pa (conj Mi Le))]].
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F. change (976<=dP (lowD k 3)) in F. lia.
Qed.
