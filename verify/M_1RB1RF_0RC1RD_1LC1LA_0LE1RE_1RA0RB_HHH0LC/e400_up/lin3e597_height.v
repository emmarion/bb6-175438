From Coq Require Import Arith List ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e573_guard lin3e584_plan lin3e473_tower lin3e596_reserve lin3e20_zone lin3e35_kap lin3e472_room lin3e474_join lin3e223_place lin3e514_deficit lin3e565_seed lin3e521_scale lin3e371_end lin3e476_step lin3e597_edge.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition contactHeight k := dbHeight (Pnx (thirdSize k)) (nextHeight k).
Definition shortReserve k I :=
 contactHeight k+3<=I /\ I<altitude k 1+3.
Lemma first_cost k :
 contactHeight k=nextHeight k+2*Pnx (thirdSize k)+5 /\
 altitude k 1=contactHeight k+4*Pnx (thirdSize k)+12.
Proof. rewrite first_height. unfold contactHeight,dbHeight,endHeight,PEof. lia. Qed.
Lemma reserve_seven :
 (Z.of_nat (nextHeight 7)=128247132 /\
  Z.of_nat (contactHeight 7+3)=256871092 /\
  Z.of_nat height7=262914473 /\
  Z.of_nat (altitude 7 1+3)=514119008)%Z.
Proof.
 pose proof seven_level as P. pose proof jump_seven as J. fold (jump_at 7) in J.
 destruct (reserve_prices 7) as [A B].
 destruct (first_cost 7) as [C D].
 unfold thirdSize,upstairs,upperP,Pnx,PK in A,B,C,D.
 unfold height7,finalQ. lia.
Qed.
Lemma actual_short : shortReserve 7 height7.
Proof. pose proof reserve_seven. unfold shortReserve. lia. Qed.
