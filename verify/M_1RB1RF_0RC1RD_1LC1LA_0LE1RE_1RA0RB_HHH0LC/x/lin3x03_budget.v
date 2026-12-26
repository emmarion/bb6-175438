From L3 Require lin3h05_origin lin3h92_meter lin3h92_shift lin3i38_budget.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e137_cnt lin3e221_loop lin3e368_origin lin3e548_count lin3e653_find.
Local Open Scope Z_scope.
Local Opaque P0K cntA.
Local Transparent pK.
Local Notation turnsOKL := lin3h92_meter.turnsOKL.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Theorem budget_lineU n Q :
 (7<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> turnsOKL (level n) Q=true -> lin3h92_shift.budgetO true n Q.
Proof.
 intros K FD T. pose proof (lin3i38_budget.charge_lateL _ _ T) as B.
 pose proof (stack_size n) as C. pose proof (psize (level n) ltac:(lia)) as D. unfold pK in C,D.
 split;[|split].
 - unfold lin3h05_origin.pairsO. Local Transparent cntA. unfold cntA in *. Local Opaque cntA.
   cbn [origin]. set (kl:=kL (S n)) in *. clearbody kl. set (p:=P0K (level n)) in *. clearbody p.
   set (k:=level n) in *. clearbody k. destruct (Nat.even (S n));lia.
 - unfold fitsK,PbK,pairBase,firstIndex,lin3h05_origin.pairsO,i0K. cbn [origin].
   pose proof (Nat.Div0.mul_div_le (level n) 2).
   set (p:=P0K (level n)) in *. clearbody p. set (k:=level n) in *. clearbody k. clear C. lia.
 - assert (E1:(lin3h05_origin.indexO true Q+8*2=17+8*(Q+2))%nat) by (unfold lin3h05_origin.indexO;cbn [origin];lia).
   assert (E2:(lin3h05_origin.countO true Q+2*2=2+2*(Q+2))%nat) by (unfold lin3h05_origin.countO;cbn [origin];lia).
   rewrite E1,E2.
   assert (F:(lin3h05_origin.first_dateO true (level n)<=Q+2)%nat).
   { exact FD. }
   apply (lin3h92_meter.gates_exactL (level n) Q ltac:(clear - K;lia) F). exact T.
Qed.
Local Opaque pK.
Theorem budget_beforeU n Q :
 (7<=level n)%nat -> (lin3h05_origin.first_dateO true (level n)<=Q+2)%nat -> (Q<lastTurnL (level n))%nat -> lin3h92_shift.budgetO true n Q.
Proof.
 intros K FD L. apply (budget_lineU n Q K FD).
 exact (proj2 (proj2 (lin3e653_find.boundary_spec (turnsOKL (level n)) (P0K (level n)))) Q L).
Qed.
