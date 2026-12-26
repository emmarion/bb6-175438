From L3 Require lin3e105_skel lin3e17_val lin3e20_zone lin3e51_sweepv lin3e525_tick lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e727_six lin3e737_ramp lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e20_zone lin3e51_sweepv lin3e105_skel lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e93_sweep.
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
Definition looseRoom r P q :=
 (1<=r<=128)%Z /\ 128<=P /\ P+132<=q /\ q+P+1<=limit P.
Definition looseBand P g := (p4 P<=Z.of_N g<=p4 (PEof P))%Z.
Lemma pay_last r P q s g :
 looseRoom r P q -> looseBand P g -> funding r true P q 3 s ->
 exists d,vobj s (OA (sixGap P::dtsN P) g)=Some d /\
 funding (r+1) false (PEof P) (q+P+3) (rN g) d.
Proof.
 intros ([Pos V] & L & Q & U) [G B] H.
 pose proof (raise_bound r 128 (PEof P) (q+P+1) ltac:(lia) (le_n _) ltac:(unfold PEof;lia) ltac:(unfold PEof;lia)) as A.
 destruct (whole_train r true P q s Pos L ltac:(lia) U H) as (a & T & D).
 pose proof (small_cost P _ L U) as S0.
 pose proof (big_price P L) as Y.
 pose proof (lift_reserve r (p4 P) (p4 (PEof P)) K1 0 (q+P+1) 2 a Pos
   ltac:(lia) ltac:(lia) A D) as E.
 destruct (bank_end (r+1) (p4 (PEof P)) K1 0 (q+P+1) a g KE 1 (2+(q+P+1))
   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(discriminate) E ltac:(lia) ltac:(lia) eq_refl)
    as (d & O & F).
 exists d. replace (q+P+3) with (2+(q+P+1)) by lia.
 split;[cbn [vobj];rewrite T;exact O|exact F].
Qed.
