From L3 Require lin3e17_val lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six lin3e737_ramp lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e51_sweepv lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e525_tick lin3e93_sweep lin3e737_ramp.
Local Open Scope nat_scope.
Lemma staged_A r P q s g :
 stagedRoom r P q -> smallFee P g -> funding r false P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\ margin (r+1) (p4 (halfP P)) KV 1 (q+P+4) 1 d.
Proof.
 intros Room ([G B] & M) H.
 destruct Room as ([Pos V] & L & Q & U).
 pose proof (raise_bound r P (halfP P) (q+P+1) ltac:(lia) L ltac:(unfold halfP;lia) ltac:(lia)) as A.
 assert (W:64<=q) by (unfold halfP in Q;lia).
 destruct (whole_train r false P q s Pos L W U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 pose proof (lift_reserve r (p4 P) (p4 (halfP P)) KE 1 (q+P+1) 2 a Pos
   ltac:(lia) ltac:(lia) A D) as E.
 destruct (bank_end (r+1) (p4 (halfP P)) KE 1 (q+P+1) a g KV 1 (3+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 rewrite M in F. exists d. replace (q+P+4) with (3+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
