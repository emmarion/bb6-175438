From L3 Require lin3e221_loop lin3e257_measured lin3e41_tow lin3e502_date lin3e504_hist lin3e525_plan lin3e570_row lin3e669_entry lin3e669_origin lin3e674_clock lin3e676_root lin3e696_room lin3e699_bound lin3e699_guard lin3e699_space lin3e699_walk lin3e91_chain.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e257_measured lin3e504_hist lin3e669_origin lin3e676_root.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv.
From L3 Require Import lin3e570_row lin3e669_entry.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.capital rowPrice lin3e573_order.valueAt.
From L3 Require Import lin3e91_chain lin3e525_plan lin3e674_clock lin3e696_room lin3e699_guard lin3e699_bound lin3e699_space lin3e699_walk lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lastRoom lastTurn.
Lemma root_walker n :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> walkingVisits (dP d) (rowIn d r) (lastTurn k) (onRoot n).
Proof.
 intros k d r K R j t c w T B H Act.
 destruct (lt_dec j (lastRoom k)) as [D|D].
 - exact (root_walk n (S j) K (proj2 (room_exact n (S j) K) ltac:(fold k;lia)) R j t c w T (le_n _) H Act).
 - pose proof (mature_room k K).
   assert (Y:first_date k<=j) by lia.
   unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
   exact (walk_exact n (Fb1R (S n)) R j t c T w Y
    (proj2 (exact_budget n j K Y) (proj2 (proj2 (turn_spec k K)) j B)) H Act).
Qed.
