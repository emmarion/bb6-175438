From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e257_peak lin3e257_forget lin3e257_jump lin3e258_scale lin3e289_part lin3e288_reserve lin3e288_class lin3e287_limit lin3e288_group lin3e288_lifts lin3e301_visits lin3e273_local lin3e391_top lin3e214_end lin3e412_range lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma rich_marked d e idx y :
 2*dP d+7<=e -> (p4 (S e)<=Z.of_nat y)%Z -> loaded d (cleared idx y).
Proof.
 intros B H. set (P:=dP d) in *.
 change (rich P (N.of_nat (y-2))). unfold rich. rewrite <-p4plus.
 pose proof (compare_p4 (6+(P+P)) e ltac:(lia)) as W.
 rewrite p4plus in W. change (p4 6) with 4096%Z in W.
 pose proof (compare_p4 0 e (Nat.le_0_l e)) as L. change (p4 0) with 1%Z in L.
 change (S e) with (1+e) in H. rewrite p4plus in H. change (p4 1) with 4%Z in H. lia.
Qed.
Local Opaque sizeTest moveR valid_exit collision.
Theorem paid_marked d e r idx y :
 let z:=jumpR d r (cleared idx y) 3 in
 LvD d -> fixedClass d -> regular d -> lin3e288_lifts.gates d ->
 2*dP d+7<=e -> (p4 (S e)<=Z.of_nat y)%Z -> top_budget d r (cleared idx y) 4 ->
 payable d (fst z) (snd z).
Proof.
 intros z D K R G B Y (N & M & s & E & H & F).
 pose proof (rich_marked d e idx y B Y) as W.
 assert (Z0:phaseR (brief s)=0) by (rewrite E;reflexivity).
 unfold z. rewrite <-E in N,M,W |- *.
 pose proof (proj1 (proj2 D)) as L.
 pose proof (earlier _ _ _ _ D N M) as U.
 assert (V:forall i,i<=3 -> valid_exit d (sizeTest d (atR d i (r,brief s)))).
 { intros i I0.
   destruct (free_orbit d s r i D K H F Z0 (fun j J=>U j ltac:(lia)) I0)
     as (t & a & T & J & Eq).
   specialize (U i ltac:(lia)). rewrite Eq in U |- *. exact (valid_size _ _ _ D T J U). }
 rewrite jump_exact by exact L. apply pay_split. split;[apply U;lia|].
 exact (paid_group d (r,brief s) D R G Z0 W (V 0 ltac:(lia)) (V 1 ltac:(lia))
    (V 2 ltac:(lia)) (V 3 ltac:(lia)) (peak d _ 1 3 L N ltac:(lia))).
Qed.
