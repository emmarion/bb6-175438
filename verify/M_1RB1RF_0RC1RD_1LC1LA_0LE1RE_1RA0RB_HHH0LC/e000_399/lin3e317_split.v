From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e228_loop lin3e221_loop lin3e259_block lin3e283_live lin3e263_age lin3e257_measured lin3e283_age lin3e313_peel lin3e287_test lin3e287_orbit lin3e310_payment lin3e310_span lin3e283_request lin3e137_cnt lin3e257_jump.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tail_count h D : length (row_tail h D)=h.
Proof. revert D. induction h;intros D;[reflexivity|exact (f_equal S (IHh _))]. Qed.
Lemma tail_parts m h D : S h<=m ->
 exists es, row_tail m D=row_tail h D++D (S h)::es.
Proof.
 revert m D. induction h;intros [|m] D H;try (exfalso;lia).
 - eexists. reflexivity.
 - destruct (IHh m (fun i=>D (S i)) ltac:(lia)) as [es E].
   exists es. exact (f_equal (cons (D 1)) E).
Qed.
Lemma state_parts h (ss:list lst) : h<length ss ->
 exists a s t, length a=h /\ ss=a++s::t.
Proof.
 revert ss. induction h;intros [|x ss] H;try (exfalso;cbn in H;lia).
 - exists (@nil lst),x,ss. split;reflexivity.
 - destruct (IHh ss (proj2 (Nat.succ_lt_mono _ _) H)) as (a & s & t & E & ->).
   exists (x::a),s,t. split;[exact (f_equal S E)|reflexivity].
Qed.
Local Opaque currentR DatedInv.
Theorem paid_window n irr l Rt tail v A b m s Q top c :
 let z:=delayed A b m s in let ka:=level n in let d:=lowD ka v in
 let N:=cntA (S n) irr in
 5<=ka -> 2<=A -> LvD d -> due_here d z Q (currentR ka A Q) ->
 DatedInv n N l Rt (d::tail) A z Q top c ->
 window ka (indexAt A Q) (waitingAt A Q) 2 /\ 2*pairsAt A (Q+1)<=N.
Proof.
 intros z ka d N K B L R T.
 destruct (dated_start _ _ _ _ _ _ _ _ _ _ T) as [E H].
 refine (root_block n irr A Q 1 v 1 b B E H (le_n _) (or_intror K) _).
 intros _. change (outR d (affineAt d (currentR ka A Q) 0)
       (countAt (source z) (Q+0))<=dM d)%Z.
 rewrite Nat.add_0_r,affine_zero by exact L. exact R.
Qed.
