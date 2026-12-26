From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e209_supply lin3e216_room lin3e359_return lin3e359_end lin3e92_inv lin3e480_early lin3e360_open lin3e358_entry lin3e366_join lin3e371_drain lin3e221_loop lin3e91_chain lin3e222_guard lin3e20_zone lin3e222_child lin3e223_place lin3e203_ret lin3e473_tower lin3e370_initial lin3e224_class lin3e494_front lin3e223_cycle lin3e223_return lin3e224_rear lin3e498_band lin3e224_cross lin3e366_train lin3e233_train lin3e225_gap lin3e225_short lin3e225_contact lin3e493_land lin3e371_end lin3e371_tower lin3e227_above lin3e498_join lin3e499_contact lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma saved_train ka W s x f d :
 6<=ka -> towerBudget ka d ->
 (d-power (next_size (P0K ka))-power (depthD ka)<=Z.of_nat f)%Z ->
 (Z.of_nat W<=120*p4 (depthD ka))%Z -> carryData ka 12 1 s x ->
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (p4 (depthD ka)<=3*Z.of_nat y)%Z -> smallTrain ka (depthD ka) y f.
Proof.
 intros H Budget Far Cap C y L. assert (K:3<=ka) by lia.
 pose proof (shrink_upper ka s (cycleRear ka 12 1 W) K (proj1 C)) as B.
 destruct (early_data ka 14 4 H ltac:(lia) ltac:(lia)) as (_ & [A _] & _).
 pose proof (shrink_merge ka 14 4 W K ltac:(lia)) as M.
 change (cycleRear ka 12 1 W<=W) in M. fold y in B.
 pose proof (wideD ka) as (Z0 & _). unfold smallTrain. split.
 - unfold upperP,Pnx,PK in Z0. lia.
 - split;[unfold qHigh,depthD,sizeD,z3,above,spanD,next_size,end_size,tsize,upperP,Pnx,childWidth,PK;lia|].
   split;[exact L|]. split;[clear - B M Cap;lia|]. unfold towerBudget in Budget. clear - Budget Far. lia.
Qed.
Definition returned28 n Fb R d src :=
 let ka:=level n in let z:=depthD ka in let e:=throughD ka z in
 let b:=balanced ka (remT ka 12 3) in
 exists f W s x u v j h,
 let y:=upperRemainder ka s (cycleRear ka 12 1 W) in
 (d-power (next_size (P0K ka))-power z<=Z.of_nat f /\
  2*p4 z<=Z.of_nat W<=120*p4 z)%Z /\
 carryData ka 12 1 s x /\ carryData ka 20 3 u v /\
 smallTrain ka z y f /\ highBand ka b /\
 (p4 (S e)<=Z.of_nat j /\ Z.of_nat f-power e<=Z.of_nat h /\
 Z.of_nat j=endToken (qHigh ka) z (upperDebt ka b y) (upperMass ka b y) /\
 Z.of_nat h=Z.of_nat f-debtR e (endValue (qHigh ka) z (upperDebt ka b y)))%Z /\
 src -[tm]->+ underToken (from_index (S n) Fb 28) (stripe ka 26 5) (bigToken u v) j (trainE e h R).
Theorem high_return n Fb R d src : 6<=level n -> towerBudget (level n) d ->
 joined28 n Fb R d src -> returned28 n Fb R d src.
Proof.
 intros K Budget (f & W & s & x & u & v & Far & C & V & Y & _ & B & rho & a & Paid & Path).
 set (ka:=level n) in *. set (z:=depthD ka) in *.
 set (y:=upperRemainder ka s (cycleRear ka 12 1 W)) in *.
 set (l:=from_index (S n) Fb 28) in *. set (xs:=stripe ka 26 5) in *.
 set (b:=balanced ka (remT ka 12 3)) in *.
 pose proof (saved_train ka W s x f d K Budget (proj1 Far) (proj2 (proj2 Far)) C (proj1 Y)) as S0'.
 fold y z in S0'. pose proof S0' as (Z0 & (L & H) & Low & Cap & Fund).
 assert (J:4100<=y).
 { pose proof (compare_p4 8 z ltac:(lia)) as Q. change (65536<=p4 z)%Z in Q. clear - Low Q. lia. }
 destruct (contact_band ka z b y rho a l xs (bigToken u v) (mk6 *> end_train z f R)
    ltac:(lia) L B Paid ltac:(lia) Cap) as (Debt & Ready & Contact).
 destruct (train_stop (qHigh ka) z _ _ (highLeft l xs (bigToken u v)) f R Z0
   ltac:(lia) Debt Ready Fund) as (j & h & (A & Eq & T & F) & Last).
 exists f,W,s,x. exists u,v,j,h. split;[exact Far|]. split;[exact C|]. split;[exact V|].
 split;[exact S0'|]. split;[exact B|]. split;[exact (conj A (conj T (conj Eq F)))|].
 eapply progress_evstep_trans;[exact Path|]. eapply evstep_trans;[exact Contact|exact Last].
Qed.
Theorem regular_return28 n gd R e :
 let ka:=level n in
 6<=ka -> throughD ka (depthD ka)+3<=e -> room_after n gd (3*p4 e)%Z ->
 returned28 n (Fb1R (S n)) R (3*p4 e)%Z (start_regular n gd R).
Proof.
 intros ka K D G. exact (high_return n _ _ _ _ K (proj2 (enough_depth ka e D)) (regular_high n gd R e K D G)).
Qed.
