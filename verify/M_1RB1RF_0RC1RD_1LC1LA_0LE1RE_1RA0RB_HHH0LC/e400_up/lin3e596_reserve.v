From Coq Require Import Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e223_place lin3e233_train lin3e366_train lin3e371_end lin3e472_room lin3e473_tower lin3e474_join lin3e476_step lin3e514_deficit lin3e521_scale lin3e564_request lin3e565_seed lin3e573_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma successive_height P p :
 dvHeight P p=p+6*P+17.
Proof. unfold dvHeight,dbHeight,endHeight,sizeD,z3,Pnx,PEof. lia. Qed.
Lemma reserve_prices k :
 riseHeight k=jump_at k+6*upstairs k+17 /\
 nextHeight k=riseHeight k+6*thirdSize k+17.
Proof. split;apply successive_height. Qed.
Lemma actual_room :
 jump_at 7+4<=height7 /\ riseHeight 7+3<=height7 /\ nextHeight 7+3<=height7.
Proof.
 pose proof seven_level as P. pose proof jump_seven as J. fold (jump_at 7) in J.
 destruct (reserve_prices 7) as [A B].
 unfold thirdSize,upstairs,upperP,Pnx,PK in A,B.
 unfold height7,finalQ. lia.
Qed.
