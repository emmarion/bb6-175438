From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d0_closure.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e138_life1 lin3m1_shed lin3e12_place lin3d27_death lin3d26_debris lin3d25_comp lin3d40_hp lin3d26_walk.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wake_stack p D l m G g r : 2<=p -> D<>[] ->
 Z.of_nat G=(Uout (p-1)+Kd (p-1)+Z.of_nat g)%Z ->
 cfgR (ls (ls (base l m) (stk D)) [2;6*Lp p-1]) 2
  (enc (phiO (p-1) (2*Lp (p-1)-2))) (tc t1 *> [S0]^^G *> r) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp N E. pose proof (Lp_pos p) as L.
 pose proof (death_walk (p-1) (base l m) (stk D) [] [6*Lp p-4] 2 G r
    ltac:(lia) (stk_ge2 D) ltac:(lia)) as T.
 rewrite app_nil_r in T. change (lin3d26_debris.dstk [6*Lp p-4]) with [2;3+(6*Lp p-4)] in T.
 replace (3+(6*Lp p-4)) with (6*Lp p-1) in T by lia.
 replace (Z.to_nat (Z.of_nat G-Uout (p-1)-Kd (p-1))) with g in T by lia.
 unfold wlist in T. cbn [app List.hd List.tl] in T.
 change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T. rewrite rs_rep in T.
 assert (M:List.map S (Mdeath (p-1) 2)=dtr p).
 { unfold dtr. destruct p as [|[|p]];try lia.
   replace (S (S p)-1) with (S p) by lia. reflexivity. }
 rewrite M in T. unfold fw in T.
 rewrite (lin3d0_closure.fw_walk _ _ _ (walk_stk D (repeat Tp (S (6*Lp p-4))) N eq_refl)) in T.
 rewrite rs_app in T. change (tl0 (repeat Tp (S (6*Lp p-4)))) with (repeat Tp (6*Lp p-4)) in T.
 rewrite rs_rep,zeros_r in T. replace (S (6*Lp p-4)) with (6*Lp p-3) in T by lia.
 apply progress_evstep. exact T.
Qed.
