From L3 Require lin3e626_clock lin3e636_base lin3e637_depth.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e636_base lin3e626_clock lin3e637_depth.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e584_row.profile lin3e41_tow.dP lin3e617_path.clockAt lin3e570_slots.keptAt.
Theorem early_stamp D z a j :
 length D=3+z -> 1<=j ->
 deepDate a (fun i=>visitDate D (i-1)) j+5+4^(4+z)=4^(4+z+a)*(j+4).
Proof.
 intros L J. rewrite deep_date.
 set (i:=4^a*(j+4)-4).
 assert (E:4^a*(j+4)=i+4 /\ 1<=i) by
   (unfold i;pose proof (Nat.pow_nonzero 4 a ltac:(lia));nia).
 pose proof (proj2 (family_clock D (i-1))) as T.
 rewrite L in T. change (S (3+z)) with (4+z) in T.
 unfold afterDate in T. unfold visitDate.
 rewrite (Nat.pow_add_r 4 (4+z) a),<-Nat.mul_assoc,(proj1 E).
 replace (i+4) with (S (i-1+4)) by lia.
 rewrite Nat.mul_succ_r. lia.
Qed.
