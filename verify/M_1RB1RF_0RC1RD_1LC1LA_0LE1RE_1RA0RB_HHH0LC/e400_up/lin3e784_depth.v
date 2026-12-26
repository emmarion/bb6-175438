From BusyCoq Require TM.
From L3 Require lin3e221_loop lin3e257_forget lin3e551_read lin3e570_row lin3e584_row lin3e636_ports lin3e637_depth lin3e783_test lin3e784_clock lin3e784_keep lin3e784_last lin3e784_pass lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e570_row lin3e584_row lin3e636_ports lin3e637_depth lin3e783_test.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e584_plan.amount lin3e653_start.horizonX lin3e653_start.horizonY lin3e653_find.limitAt rowFund lin3e583_block.routePaid lin3e39_inst.lamT lin3e632_row.exactRow present.
From L3 Require Import lin3e784_clock lin3e257_forget lin3e551_read lin3e784_keep.
Local Open Scope nat_scope.
Local Opaque profile deepState finalPrice lin3e630_seed.fourFund lin3e634_seed.next_input rowPrice.
Local Open Scope nat_scope.
Local Opaque lin3e653_site.update.
From L3 Require Import lin3e784_last lin3e784_pass.
Local Open Scope nat_scope.
Theorem select_deep start n k b i r B m A D Q s :
 k=level n -> S start<=i -> k=i+b+6 -> S D=3+i -> timedE start (S D) Q ->
 rowTerms k i r b B -> trackedE start n s D Q (profile k i) r m A ->
 horizon b 10<=m<=horizon b 11 ->
 forall R w c,deepState (profile k) i r b A R 10 w c ->
 present (profile k (i+b)) (finalPrice (profile k) i r b) 10 w ->
 phaseR (visible w)=1 ->
 exists dst,c -[tm]->+ dst /\ pinnedE start n (locateE k i b r m s) R dst.
Proof.
 induction b as [|b IH] in i,r,B,m,A,D,Q,s |- *;intros E L K I0 T F V M.
 - rewrite Nat.add_0_r. exact (last_early start n k i r B m A D Q s E L K I0 T F V M).
 - destruct (pass_early start n k b i r B m A D Q s E L K I0 T F V M)
     as (C & J & G & W).
   replace (i+S b) with (S i+b) by lia.
   exact (IH (S i) _ C _ _ (S D) (shiftedDate Q 5) _ E ltac:(lia) ltac:(lia) ltac:(lia)
      (next_time _ _ _ T) G W J).
Qed.
